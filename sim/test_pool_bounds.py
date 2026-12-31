import random
import tempfile
import unittest
from math import exp, log

from pool_bounds import *

log2 = lambda x: x / log(2)
# The notebook's "today" row applies t = int(0.76 E) to every step except propose.
NB = {k: Step(s.E, 1 if k == "prop" else int(s.E * 0.76)) for k, s in TODAY.items()}


class Notebook(unittest.TestCase):
    """Values printed in the saved output of proba.ipynb."""

    def test_safety(self):
        self.assertAlmostEqual(log2(log_double_soft(NB["soft"], .20)), -130.7, delta=.06)
        self.assertAlmostEqual(log2(log_double_soft(NB["soft"], .25)), -87.9, delta=.06)
        for step, want in dict(cert=-706.921, next=-2356.402, late=-235.640, redo=-1131.073, down=-2827.682).items():
            self.assertAlmostEqual(log2(log_adversary_alone(NB[step], .20)), want, delta=.001)

    def test_liveness(self):
        m = {k: miss_prob(s, .80) for k, s in NB.items()}
        for step, want in dict(soft=.00654, cert=.03949, next=.00070, late=.15255, redo=.01330, down=.00023).items():
            self.assertAlmostEqual(m[step], want, delta=6e-6)
        self.assertAlmostEqual(PERIODS * log2(log(period_failure(.2, m["prop"], m["soft"], m["cert"]))), -121.385, delta=.01)
        self.assertAlmostEqual(log2(log(next_failure([m["next"]] * NEXTS))), -133.908, delta=.01)


class PredictableStake(unittest.TestCase):
    def test_against_direct_simulation(self):
        """Replay slot picks and reveals for a small pool, and compare."""
        rng = random.Random(1)
        raw = [1 / i for i in range(1, 61)]
        stakes = [x / sum(raw) * .81 for x in raw]
        step, pool, n, trials = TODAY["cert"], 200, 40, 3000
        q = [1 - exp(-step.E * w) for w in stakes]
        got = []
        for _ in range(trials):
            f = 0.0
            for w, qj in zip(stakes, q):
                revealed = {rng.randrange(pool) for _ in range(n) if rng.random() < qj}
                f += w * (rng.randrange(pool) in revealed)
            got.append(f)
        dist = predictable_distribution(stakes, step, n / pool)
        self.assertAlmostEqual(sum(dist), 1, delta=1e-9)
        mean = sum(p * k * GRID for k, p in enumerate(dist))
        self.assertAlmostEqual(sum(got) / trials, mean, delta=.004)
        tail = sum(p for k, p in enumerate(dist) if k * GRID >= .25)
        self.assertAlmostEqual(sum(f >= .25 for f in got) / trials, tail, delta=.03)

    def test_two_slots_against_direct_simulation(self):
        rng = random.Random(2)
        step, pool, n, trials = TODAY["next"], 200, 30, 20000
        hits = 0
        for _ in range(trials):  # one account that is always selected
            revealed = {rng.randrange(pool) for _ in range(2 * n)}
            hits += rng.randrange(pool) in revealed and rng.randrange(pool) in revealed
        dist = predictable_distribution([.5], step, n / pool, slots=2)
        self.assertAlmostEqual(hits / trials, 1 - dist[0], delta=.01)

    def test_spec_bundle_sizes(self):
        for depth, mib in ((19, 7.37), (23, 7.93), (26, 8.35)):
            self.assertAlmostEqual(lever("", depth=depth).bundle_mib(), mib, delta=.01)

    def test_no_reuse_means_nothing_predictable(self):
        self.assertEqual(predictable_distribution([.4, .41], TODAY["next"], 0), [1.0])


class StakeFile(unittest.TestCase):
    def read(self, text):
        with tempfile.NamedTemporaryFile("w", suffix=".csv") as f:
            f.write(text)
            f.flush()
            return read_stakes(f.name)

    def test_formats(self):
        self.assertEqual(self.read("# note\na,1\nb,2.5\nc,0\n"), [1, 2.5])
        self.assertEqual(self.read('address,name,stake,status,x\na,"n,m",5,Online,9\nb,,7,Offline,9\n'), [5])
        with self.assertRaises(SystemExit):
            self.read("a,oops\n")


if __name__ == "__main__":
    unittest.main()
