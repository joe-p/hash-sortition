# Recovery-pool predictability bounds

Estimates what recovery-pool reuse ([SPEC.md](../SPEC.md) section 5) does to Algorand's committee-failure bounds. This is input for open question 2 of SPEC.md section 8, not a security proof.

```
mise run poolbounds                          # tests, then the calculation (a few seconds)
python3 sim/pool_bounds.py --attacker 0.19   # synthetic stake distributions
python3 sim/pool_bounds.py --stake file.csv  # uses the `stake` column of Online rows, or the last field if there is no header
mise run poollevers                          # compare design changes on the mainnet snapshot (about 30 seconds)
mise run poolsweep                           # vary the attacker stake for P = 3, depth 24 (about 30 seconds)
mise run pooltargeted                        # compare with a VRF attacker that targets accounts by size (about 10 seconds)
python3 sim/pool_bounds.py --levers --stake file.csv   # the same for another stake file
```

Needs only Python 3. `results.md` is the default output (synthetic stake). `results-mainnet.md` is the output of `mise run poollevers`, and the source of the table in SPEC.md section 5.2. `results-attacker.md` is the output of `mise run poolsweep`. `results-targeted.md` is the output of `mise run pooltargeted`, and the source of the table in the slides.

`mainnet-stake-2026-12-30.csv` is a snapshot of mainnet accounts with online stake (1,451 Online rows), sourced from <https://algotables.github.io/data/stake.csv>. The script uses its `stake` and `status` columns and treats every online account as honest.

## What it computes

1. **Predictable stake.** After `n` pool periods with pool size `M`, account `j` is predictable for a step with probability `1 - exp(-(n/M) q_j)`, where `q_j` is its chance of being selected for that step. Accounts are independent, because `HSpl` hashes each account's root. The script computes the full distribution, so rare periods where large accounts repeat are included.
2. **Failure bounds.** Events A.1 to A.6 and B.1 to B.2, ported from the Sage notebook for *Analyzing the Real-World Security of the Algorand Blockchain* ([ePrint 2023/1344](https://eprint.iacr.org/2023/1344)), branch `multi_configs` of [joe-p/analyzing-algorand](https://github.com/joe-p/analyzing-algorand) (MIT, Copyright (c) 2023 Fabrice Benhamouda). Tests compare against the notebook's saved output.

With attacker stake `a` and predictable stake `F`, silencing predictable accounts leaves honest stake `1 - a - F` (liveness). Compromising them also raises the attacker to `a + F` (safety).

Changes from the notebook:

- Uses go-algorand's actual thresholds. The notebook's "today" row applies `0.76` to every step.
- B.2 accepts a separate miss probability for each next-step, because each has its own secret. The table shows both extremes: only `next_0` exposed, and all 16 exposed at once.
- Results are averaged over the distribution of `F`.

## Attacks timed

| Attack | What it needs | Pool periods per day |
|---|---|---|
| One round kept stuck | Control over message delivery | 5,082 |
| One failed period per round (`P = 1` only) | Control over message delivery | 12,706 |
| Withheld blocks | 19% of stake | 169 (`P = 3`), 892 (`P = 2`), 4,694 (`P = 1`) |

Withheld blocks: the attacker holds the lowest proposal in 19% of periods. It sends the proposal vote but not the block, so nodes soft-vote it (`issueSoftVote` in `agreement/player.go`) but cannot cert-vote it, and the period fails.

## Comparing design changes

`--levers` evaluates each design at key expiry under withheld blocks, or at its rotation point if that comes first, and times a stuck round starting from an unused pool. The bundle column is for the depth shown, not the maximum depth that message limits must allow. Not modelled: a pool counter in the block header, and soft-voting only after receiving the block.

## Comparing fairly with ECVRF

Large accounts are on almost every committee, so an attacker can target them under ECVRF too. `--targeted` accounts for that in two ways:

1. Only accounts selected less than 99% of the time can become predictable. Moving the cutoff between 90% and 99.9999% changes A.1 at 19% attacker stake only between 2^-138 and 2^-137.
2. The attacker takes over or silences `K` accounts per period. Under ECVRF it picks the largest. With slot reuse it also knows the exact votes of accounts whose slot repeated. This is a simulation, with importance sampling for the rare safety event.

## Limits

- Stake is rounded to a 0.1% grid in a way that keeps the average but widens the spread. This makes the bounds somewhat pessimistic when all accounts are small.
- Results depend heavily on the largest accounts. The snapshot does not show which accounts share an operator, so one compromise could expose more stake than modelled.
- Pessimistic: every predictable account is silenced or compromised instantly, and every step is voted in every pool period.
- Optimistic: no message loss, all other honest stake is online, and next-votes do not split between values.
- Probabilities are per pool period (B.1 and B.2 cover 60). An attacker who searches many future periods for a bad one does better than these averages.
- The paper's proof does not cover selections that are known in advance. These numbers assume its events still capture every failure.
