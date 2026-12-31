#!/usr/bin/env python3
"""Committee-failure bounds when recovery-pool reuse makes some stake predictable.

The bounds (events A.1-A.6 and B.1-B.2) are ported from proba.ipynb, the notebook
for "Analyzing the Real-World Security of the Algorand Blockchain" (CCS 2023,
https://eprint.iacr.org/2023/1344), branch multi_configs of
https://github.com/joe-p/analyzing-algorand. The predictable-stake model is ours.
See README.md. Standard library only.
"""
import argparse
import csv
import math
import random
from collections import namedtuple
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import exp, expm1, lgamma, log

Step = namedtuple("Step", "E t")  # expected committee size, threshold
# go-algorand config/consensus.go, unchanged since v10.
TODAY = {
    "soft": Step(2990, 2267), "cert": Step(1500, 1112), "next": Step(5000, 3838),
    "late": Step(500, 320), "redo": Step(2400, 1768), "down": Step(6000, 4560),
    "prop": Step(20, 1),
}
PERIODS, NEXTS = 60, 16  # c and c_ + 1 in the notebook


# --- Poisson helpers, in log space ---

def log_pmf(lam, k):
    return k * log(lam) - lam - lgamma(k + 1)


def log_sum(terms):
    top = max(terms)
    return top + log(math.fsum(exp(x - top) for x in terms))


def log_cdf(lam, k):
    """log P(Poisson(lam) <= k)"""
    return min(0.0, log_sum([log_pmf(lam, i) for i in range(k + 1)]))


def log_sf_table(lam, kmax):
    """[log P(Poisson(lam) >= k) for k = 0..kmax]"""
    top = int(max(kmax, lam) + 60 * math.sqrt(lam) + 200)
    out, acc = [0.0] * (top + 1), None
    for k in range(top, -1, -1):
        x = log_pmf(lam, k)
        acc = x if acc is None else max(acc, x) + math.log1p(exp(-abs(acc - x)))
        out[k] = min(acc, 0.0)
    return out


# --- Bounds from the notebook. All return natural logs or probabilities. ---

def log_double_soft(step, alpha):
    """A.1: X malicious and Y honest soft voters with 2X + Y >= 2t."""
    lam_y, lam_z, need = alpha * step.E, (1 - alpha) * step.E, 2 * step.t
    sf = log_sf_table(lam_z, need)
    top = int(lam_y + 60 * math.sqrt(lam_y) + step.t)
    return min(0.0, log_sum([log_pmf(lam_y, i) + sf[max(need - 2 * i, 0)] for i in range(top)]))


def log_adversary_alone(step, alpha):
    """A.2-A.6: the adversary reaches the threshold alone (Chernoff)."""
    a = alpha * step.E
    return -((a - step.t) ** 2) / (a + step.t) if a < step.t else 0.0


def miss_prob(step, honest):
    """Lemma A.22: honest voters do not reach the threshold."""
    return exp(log_cdf(step.E * honest, step.t - 1)) if honest > 0 else 1.0


def period_failure(alpha, prop, soft, cert):
    """Per-period term of B.1. The notebook raises it to the power PERIODS."""
    return min(1.0, 1 - (1 - alpha) * (1 - prop) + soft + cert)


def next_failure(misses):
    """B.2: at most 2 of the next-steps reach quorum, over PERIODS periods.
    The notebook has equal miss probabilities; here each step has its own."""
    dist = [1.0, 0.0, 0.0]  # P(0, 1, 2 successes so far)
    for m in misses:
        dist = [dist[0] * m, dist[1] * m + dist[0] * (1 - m), dist[2] * m + dist[1] * (1 - m)]
    return PERIODS * sum(dist)


# --- Predictable stake ---

GRID = 0.001  # resolution of the predictable-stake distribution; coarser is more pessimistic


def predictable_distribution(stakes, step, used, slots=1):
    """P(predictable stake = k * GRID) in one pool period, for pool use n/M = used.

    Account j reveals this step with probability q_j per pool period, so it is
    predictable with probability 1 - (1 - q_j/M)^n ~ 1 - exp(-used * q_j),
    independently between accounts (HSpl hashes the account's root). If a vote needs
    secrets from several pool slots, each period reveals that many slots and a vote
    is predictable only if all of its slots were revealed before. A stake that falls
    between grid points is split so that the mean is exact.
    """
    dist = [0.0] * (int(sum(stakes) / GRID) + len(stakes) // 50 + 3)
    dist[0], hi = 1.0, 0
    for w in stakes:
        p = (-expm1(slots * used * expm1(-step.E * w))) ** slots
        k, frac = divmod(w / GRID, 1)
        k = int(k)
        stay, low, high = 1 - p, p * (1 - frac), p * frac
        hi = min(hi + k + 1, len(dist) - 1)
        for i in range(hi, -1, -1):
            v = dist[i] * stay
            if i >= k:
                v += dist[i - k] * low
            if i > k:
                v += dist[i - k - 1] * high
            dist[i] = v
        while hi and dist[hi] < 1e-60:
            dist[hi] = 0.0
            hi -= 1
    return dist[:hi + 1]


@lru_cache(None)
def miss_at(step, alpha, k):
    return miss_prob(step, 1 - alpha - k * GRID)


@lru_cache(None)
def double_soft_at(step, alpha, k):
    a = alpha + k * GRID
    return exp(log_double_soft(step, a)) if a < 1 else 1.0


def next_miss(args):
    """Average chance that next votes miss quorum in a pool period."""
    stakes, alpha, used, slots, step = args
    dist = predictable_distribution(stakes, step, used, slots)
    return math.fsum(p * miss_at(step, alpha, k) for k, p in enumerate(dist))


ALWAYS = 0.99  # selection probability above which size alone gives an account away


def unpredictable_by_size(stakes, step):
    return tuple(w for w in stakes if -expm1(-step.E * w) < ALWAYS)


def evaluate(args):
    """Averages over the predictable-stake distribution, so rare bad periods count.
    With a trailing True, only accounts that size does not already give away can
    become predictable. The rest still count as honest stake."""
    *args, extra_only = args if len(args) == 8 else (*args, False)
    stakes, alpha, used, slots, soft, cert, next_ = args
    steps = {"soft": soft, "cert": cert, "next": next_}
    pick = unpredictable_by_size if extra_only else (lambda w, step: w)
    d = {s: predictable_distribution(pick(stakes, steps[s]), steps[s], used, slots) for s in ("soft", "cert", "next")}
    avg = lambda s, f: math.fsum(p * f(k) for k, p in enumerate(d[s]))
    miss = {s: avg(s, lambda k: miss_at(steps[s], alpha, k)) for s in d}
    base = miss_at(next_, alpha, 0)
    log2 = lambda x: log(x) / log(2) if x > 0 else -math.inf
    return {
        "used": used,
        "F": avg("next", lambda k: k * GRID),
        "miss": miss["next"],
        "A1": min(0, log2(avg("soft", lambda k: double_soft_at(soft, alpha, k)))),
        "B1": PERIODS * log2(period_failure(alpha, miss_at(TODAY["prop"], alpha, 0), miss["soft"], miss["cert"])),
        "B2_all": min(0, log2(avg("next", lambda k: next_failure([miss_at(next_, alpha, k)] * NEXTS)))),
        "B2_first": min(0, log2(avg("next", lambda k: next_failure([miss_at(next_, alpha, k)] + [base] * (NEXTS - 1))))),
    }


# --- Attacks: how fast the pool is used ---

DAY, ROUNDS = 86400, 3_000_000
DESIGNS = [("P=3, depth 24", 3, 2**24 - 3 * ROUNDS), ("P=2, depth 23", 2, 2**23 - 2 * ROUNDS),
           ("P=1, depth 23", 1, 2**23 - ROUNDS), ("P=1, depth 22", 1, 2**22 - ROUNDS)]


def attacks(alpha, p, rounds=ROUNDS):
    """(name, pool periods per day, pool periods before the key expires)"""
    out = [("one round kept stuck", DAY / 17, math.inf)]
    if p == 1:
        out.append(("one failed period per round", DAY / (4 + 2.8), rounds))
    per_round = alpha**p / (1 - alpha)
    round_time = 2.8 + 4 * alpha + 17 * alpha**2 / (1 - alpha)
    return out + [("withheld blocks (stake only)", per_round * DAY / round_time, per_round * rounds)]


class Lever(namedtuple("Lever", "name p depth rounds slots size ratio rotate")):
    """A design to compare. size multiplies committee sizes, ratio replaces the
    threshold/size ratio of soft, cert and next, and rotate is the pool use at
    which node software registers a fresh key."""

    @property
    def pool(self):
        return 2**self.depth - self.p * self.rounds

    def step(self, name):
        s = TODAY[name]
        return Step(s.E * self.size, round(s.E * self.size * self.ratio) if self.ratio else s.t * self.size)

    def vote_bytes(self, in_depth, slots=1):
        return slots * (1 + in_depth + self.depth) * 32

    def bundle_mib(self):
        """Down bundle where every vote is a weight-1 equivocation. 896 bytes is the
        size of such a vote without its credential, from SPEC.md section 6."""
        return TODAY["down"].t * self.size * (896 + self.vote_bytes(5, self.slots)) / 2**20


def lever(name, p=2, depth=23, rounds=ROUNDS, slots=1, size=1, ratio=None, rotate=math.inf):
    return Lever(name, p, depth, rounds, slots, size, ratio, rotate)


HALF = ROUNDS // 2
# P=2, depth 23, 3M-round keys unless the name says otherwise.
LEVERS = [
    lever("P=2, depth 23, 3M rounds"),
    lever("Rotate at 1% pool use", rotate=.01),
    lever("1.5M-round keys", rounds=HALF),
    lever("P=3, 1.5M-round keys", p=3, rounds=HALF),
    lever("Depth 24", depth=24),
    lever("Depth 24, rotate at 1%", depth=24, rotate=.01),
    lever("P=3, depth 24 (recommended)", p=3, depth=24),
    lever("Depth 25", depth=25),
    lever("P=3, depth 25", p=3, depth=25),
    lever("Two pool slots per vote", slots=2),
    lever("P=3, depth 24, two pool slots", p=3, depth=24, slots=2),
    lever("2x committees", size=2),
    lever("2x committees, thresholds 0.72", size=2, ratio=.72),
    lever("3x committees, thresholds 0.72", size=3, ratio=.72),
    lever("P=3, depth 24, 2x committees, thresholds 0.72", p=3, depth=24, size=2, ratio=.72),
]


def compare(stakes, alpha, pool):
    """Compare LEVERS at key expiry under withheld blocks, and in a stuck round."""
    def job(v, used):
        return stakes, alpha, used, v.slots, v.step("soft"), v.step("cert"), v.step("next")

    withheld = {v: attacks(alpha, v.p, v.rounds)[-1] for v in LEVERS}
    used = {v: min(withheld[v][2] / v.pool, v.rotate) for v in LEVERS}
    full = sorted({job(v, u) for v in LEVERS for u in (0, used[v])}, key=repr)
    result = dict(zip(full, pool.map(evaluate, full)))
    # Days to a given miss chance depend on the design only through these three.
    models = sorted({(v.slots, v.step("next")) for v in LEVERS})
    points = [u for u in USED if u <= .3]
    curve = list(pool.map(next_miss, [(stakes, alpha, u, *m) for m in models for u in points]))
    rows = {m: [{"used": u, "miss": x} for u, x in zip(points, curve[i * len(points):])] for i, m in enumerate(models)}

    print("| Design | Pool used | Next misses | B.1, if silenced | A.1, if compromised | A.1, nothing predictable | Stuck round: days to 10% / 50% misses |")
    print("|---|---|---|---|---|---|---|")
    for v in LEVERS:
        x, fresh = result[job(v, used[v])], result[job(v, 0)]
        days = []
        for level in (.1, .5):
            u = crossing(rows[v.slots, v.step("next")], "miss", level)
            days.append("-" if u is None else f"{u * v.pool * 17 / DAY:.0f}")
        print(f"| {v.name} | {used[v]:.2%} | {x['miss']:.2%} | {x['B1']:.0f} | {x['A1']:.0f} | {fresh['A1']:.0f} | {' / '.join(days)} |")
    print("\nCosts:\n")
    print("| Design | Normal credential | Next_0 credential in the pool | Largest bundle at this depth | Key generation | Days per key, normal | Days per key, under withheld blocks |")
    print("|---|---|---|---|---|---|---|")
    for v in LEVERS:
        _, rate, limit = withheld[v]
        print(f"| {v.name} | {v.vote_bytes(2)} B | {v.vote_bytes(6, v.slots):,} B | {v.bundle_mib():.1f} MiB | {2 ** (v.depth - 23)}x | {v.rounds * 2.8 / DAY:.0f} | {min(limit, v.rotate * v.pool) / rate:.0f} |")


def poisson(rng, lam):
    """Poisson sample: Knuth's method in chunks for small means, else by gamma splitting."""
    n = 0
    while lam > 30:
        m = int(lam * 7 / 8)
        g = rng.gammavariate(m, 1)
        if g > lam:
            return n + sum(rng.random() < lam / g for _ in range(m - 1))
        n, lam = n + m, lam - g
    limit, prod = exp(-lam), rng.random()
    while prod > limit:
        n, prod = n + 1, prod * rng.random()
    return n


BUDGET_EVENTS = (("soft", True), ("next", False), ("soft", False), ("cert", False))  # (step, safety): two quorums, or a miss


def poisson_cdf(lam, k):
    """P(Poisson(lam) <= k), summing down from k until the terms stop mattering."""
    if k < 0:
        return 0.0
    term = total = exp(log_pmf(lam, k)) if lam > 0 else 1.0
    while k > 0 and lam > 0 and (k > lam or term > total * 1e-12):
        term *= k / lam
        total += term
        k -= 1
    return min(1.0, total)


def budget(args):
    """An attacker that can take over or silence `k` accounts in a period, chosen
    just before they vote. Returns the probabilities of BUDGET_EVENTS.

    It ranks an account by its expected votes, or by its exact votes if a repeated
    pool slot reveals them. used = 0 is today's VRF. Safety is a rare event, so it is
    estimated by importance sampling: every vote count is drawn from a Poisson with a
    raised mean, and each sample is weighted by the likelihood ratio. For a miss, only
    the revealed votes are sampled; the rest are summed exactly.
    """
    stakes, alpha, used, k, samples, seed = args
    rng = random.Random(seed)
    out = []
    for name, safety in BUDGET_EVENTS:
        step = TODAY[name]
        lam = [step.E * w for w in stakes]  # sorted, largest first
        show = [-expm1(used * expm1(-x)) for x in lam]
        top, rest = sum(lam[:k]), sum(lam[k:])
        double, single = alpha * step.E + top, rest
        tilt = 0.0
        if safety:  # tilt so that the mean of 2X + Y is the threshold 2t
            lo, hi = 0.0, 2.0
            for _ in range(60):
                tilt = (lo + hi) / 2
                if 2 * double * exp(2 * tilt) + single * exp(tilt) < 2 * step.t:
                    lo = tilt
                else:
                    hi = tilt
        log_norm = double * expm1(2 * tilt) + single * expm1(tilt)
        acc, runs = 0.0, samples if safety or used else 1  # nothing to sample for a VRF miss
        for _ in range(runs):
            # Exact votes of accounts whose slot repeated; the rest stay in bulk.
            known = {j: poisson(rng, lam[j] * exp(tilt * (2 if j < k else 1)))
                     for j, s in enumerate(show) if rng.random() < s}
            # Take the k best scores: known counts against the largest hidden means.
            hidden, j = [], 0
            while len(hidden) < k and j < len(lam):
                if j not in known:
                    hidden.append(j)
                j += 1
            scores = sorted([(c, i) for i, c in known.items()] + [(lam[i], i) for i in hidden], reverse=True)
            chosen = {i for _, i in scores[:k]}
            if not safety:
                left = top + rest - sum(lam[i] for i in chosen | set(known))
                acc += poisson_cdf(left, step.t - 1 - sum(c for i, c in known.items() if i not in chosen))
                continue
            drawn = {i: poisson(rng, lam[i] * exp(tilt * (2 if i < k else 1)))
                     for i in chosen | set(range(k)) if i not in known}
            votes = {**known, **drawn}
            bulk = poisson(rng, max(0.0, rest - sum(lam[i] for i in votes if i >= k)) * exp(tilt))
            taken = sum(votes[i] for i in chosen)
            honest = bulk + sum(votes.values()) - taken
            own = poisson(rng, alpha * step.E * exp(2 * tilt))
            if 2 * (own + taken) + honest >= 2 * step.t:
                score = 2 * own + bulk + sum(c * (2 if i < k else 1) for i, c in votes.items())
                acc += exp(log_norm - tilt * score)
        out.append(acc / runs)
    return tuple(out)


def targeted(raw, pool):
    """Compare with a VRF attacker that also targets accounts by size."""
    v = next(x for x in LEVERS if x.p == 3 and x.depth == 24)
    total, steps = sum(raw), (TODAY["soft"], TODAY["cert"], TODAY["next"])
    stakes = {a: tuple(sorted((x / total * (1 - a) for x in raw), reverse=True)) for a in SWEEP}
    used = {a: attacks(a, v.p, v.rounds)[-1][2] / v.pool for a in SWEEP}
    print(f"Accounts selected at least {ALWAYS:.0%} of the time, at 20% attacker stake:\n")
    for name in ("next", "soft", "cert"):
        big = len(stakes[.20]) - len(unpredictable_by_size(stakes[.20], TODAY[name]))
        print(f"- {name}: {big} accounts with {sum(stakes[.20][:big]) / .80:.0%} of honest stake")
    print("\nOnly accounts that size does not give away can become predictable:\n")
    print("| Attacker stake | Next misses, VRF | Next misses | B.1, VRF | B.1, if silenced | A.1, VRF | A.1, if compromised |")
    print("|---|---|---|---|---|---|---|")
    rows = list(pool.map(evaluate, [(stakes[a], a, u, 1, *steps, True) for a in SWEEP for u in (0, used[a])]))
    for i, a in enumerate(SWEEP):
        y, x = rows[2 * i:2 * i + 2]
        print(f"| {a:.0%} | {y['miss']:.2g} | {x['miss']:.2g} | {min(0, y['B1']):.0f} | {min(0, x['B1']):.0f} | {y['A1']:.0f} | {x['A1']:.0f} |")
    for a in (.05, .10, .15, .20):
        budget_table(stakes[a], a, used[a], pool)


def budget_table(stakes, a, u, pool):
    print(f"\nThe attacker picks K accounts per period, by size or by revealed votes ({a:.0%} attacker stake):\n")
    print("| K | Stake of the K largest | A.1, VRF | A.1 | Next misses, VRF | Next misses | B.1, VRF | B.1 |\n|---|---|---|---|---|---|---|---|")
    prop = miss_prob(TODAY["prop"], 1 - a)
    ks, parts = (0, 1, 2, 3, 5, 10), 8
    jobs = [(stakes, a, x, k, 2500, f"{k}/{x}/{i}") for k in ks for x in (0, u) for i in range(parts)]
    got = list(pool.map(budget, jobs))
    for n, k in enumerate(ks):
        cell = []
        for m in range(2):
            part = got[(2 * n + m) * parts:(2 * n + m + 1) * parts]
            cell.append([sum(x[i] for x in part) / parts for i in range(len(BUDGET_EVENTS))])
        b1 = [PERIODS * log(period_failure(a, prop, c[2], c[3])) / log(2) for c in cell]
        print(f"| {k} | {sum(stakes[:k]):.1%} | {log(cell[0][0]) / log(2):.1f} | {log(cell[1][0]) / log(2):.1f} | {cell[0][1]:.2%} | {cell[1][1]:.2%} | {b1[0]:.0f} | {b1[1]:.0f} |")


SWEEP = (.05, .10, .15, .17, .19, .20, .21, .22, .23, .25)


def sweep(raw, pool):
    """The recommended design under different attacker stakes."""
    v = next(x for x in LEVERS if x.p == 3 and x.depth == 24)
    total, steps = sum(raw), (TODAY["soft"], TODAY["cert"], TODAY["next"])
    stakes = {a: tuple(sorted((x / total * (1 - a) for x in raw), reverse=True)) for a in SWEEP}
    used = {a: attacks(a, v.p, v.rounds)[-1][2] / v.pool for a in SWEEP}
    full = list(pool.map(evaluate, [(stakes[a], a, u, 1, *steps) for a in SWEEP for u in (0, used[a])]))
    curve = list(pool.map(next_miss, [(stakes[a], a, u, 1, TODAY["next"]) for a in SWEEP for u in USED]))
    print("| Attacker stake | Pool used | Next misses, nothing predictable | Next misses | B.1, nothing predictable | B.1, if silenced | A.1, nothing predictable | A.1, if compromised | Stuck round: days to 10% misses |")
    print("|---|---|---|---|---|---|---|---|---|")
    for i, a in enumerate(SWEEP):
        fresh, x = full[2 * i:2 * i + 2]
        rows = [{"used": u, "miss": m} for u, m in zip(USED, curve[i * len(USED):])]
        u = crossing(rows, "miss", .1)
        days = "-" if u is None else f"{u * v.pool * 17 / DAY:.0f}"
        print(f"| {a:.0%} | {used[a]:.3%} | {fresh['miss']:.2g} | {x['miss']:.2g} | {min(0, fresh['B1']):.0f} | {min(0, x['B1']):.0f} | {fresh['A1']:.0f} | {x['A1']:.0f} | {days} |")


def crossing(rows, key, level):
    """Pool use at which rows[key] first reaches level, by interpolation."""
    for a, b in zip(rows, rows[1:]):
        if a[key] < level <= b[key]:
            return a["used"] + (b["used"] - a["used"]) * (level - a[key]) / (b[key] - a[key])
    return 0.0 if rows[0][key] >= level else None


def synthetic():
    return {"zipf: 1,000 accounts, stake ~ 1/rank": [1 / i for i in range(1, 1001)],
            "flat: 1,000 equal accounts": [1.0] * 1000,
            "concentrated: 100 accounts, stake ~ 1/rank": [1 / i for i in range(1, 101)]}


def read_stakes(path):
    """Honest stakes from a CSV. With a header naming a `stake` column, uses that
    column and skips rows whose `status` is not Online. Without one, uses the last
    field of each line."""
    with open(path, newline="") as f:
        rows = [(n, r) for n, r in enumerate(csv.reader(f), 1) if r and not r[0].startswith("#")]
    col, status = -1, None
    if rows and "stake" in rows[0][1]:
        head = rows.pop(0)[1]
        col = head.index("stake")
        status = head.index("status") if "status" in head else None
    out = []
    for n, r in rows:
        if status is not None and r[status] != "Online":
            continue
        try:
            x = float(r[col])
        except (ValueError, IndexError):
            x = -1.0
        if not 0 <= x < math.inf:
            raise SystemExit(f"{path}:{n}: bad stake")
        if x:
            out.append(x)
    if not out:
        raise SystemExit(f"{path}: no stakes")
    return out


USED = [0, .0005, .001, .002, .004, .007, .012, .02, .03, .045, .06, .08, .12, .18, .27, .4, .6, 1.0]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("-a", "--attacker", type=float, default=0.20, help="attacker share of online stake")
    ap.add_argument("-s", "--stake", help="CSV of honest stakes; see read_stakes")
    ap.add_argument("-l", "--levers", action="store_true", help="compare design changes instead")
    ap.add_argument("-w", "--sweep", action="store_true", help="vary the attacker stake for the recommended design instead")
    ap.add_argument("-t", "--targeted", action="store_true", help="compare with a VRF attacker that targets accounts by size")
    o = ap.parse_args()
    if not 0 < o.attacker < 0.5:
        ap.error("attacker must be between 0 and 0.5")
    alpha = o.attacker
    groups = {o.stake: read_stakes(o.stake)} if o.stake else synthetic()
    print(f"{'P=3, depth 24, 3M-round keys' if o.sweep or o.targeted else f'Attacker {alpha:.1%}'}. Bounds are log2 of a failure probability; 0 means no useful bound.")
    with ProcessPoolExecutor() as pool:
        for name, raw in groups.items():
            if o.sweep or o.targeted:
                print(f"\n## {name}\n")
                (sweep if o.sweep else targeted)(raw, pool)
                continue
            total = sum(raw)
            stakes = tuple(sorted((x / total * (1 - alpha) for x in raw), reverse=True))
            if o.levers:
                print(f"\n## {name}\n")
                compare(stakes, alpha, pool)
                continue
            expiry = [attacks(alpha, p)[-1][2] / m for _, p, m in DESIGNS]
            result = list(pool.map(evaluate, [(stakes, alpha, u, 1, TODAY["soft"], TODAY["cert"], TODAY["next"]) for u in USED + expiry]))
            rows, at_expiry = result[:len(USED)], result[len(USED):]
            print(f"\n## {name}\n")
            print("| Pool used (n/M) | Avg predictable stake (next) | Next misses quorum | A.1 double soft quorum, if compromised | B.1, if silenced | B.2, only next_0 exposed | B.2, all next-steps exposed |")
            print("|---|---|---|---|---|---|---|")
            labels = [f"{u:g}" for u in USED] + [f"{u:.3f}: {d[0]}, key expiry under withheld blocks" for u, d in zip(expiry, DESIGNS)]
            for label, r in zip(labels, rows + at_expiry):
                print(f"| {label} | {r['F']:.2%} | {r['miss']:.2%} | {r['A1']:.0f} | {r['B1']:.0f} | {r['B2_first']:.0f} | {r['B2_all']:.0f} |")
            print("\nDays until next votes miss quorum in 10% / 50% of pool periods:\n")
            print("| Design | Attack | Pool periods/day | 10% | 50% |\n|---|---|---|---|---|")
            for design, p, m in DESIGNS:
                for attack, rate, limit in attacks(alpha, p):
                    cells = []
                    for level in (.1, .5):
                        u = crossing(rows, "miss", level)
                        cells.append("key expires first" if u is None or u * m > limit else f"{u * m / rate:.1f}")
                    print(f"| {design} | {attack} | {rate:,.0f} | {cells[0]} | {cells[1]} |")


if __name__ == "__main__":
    main()
