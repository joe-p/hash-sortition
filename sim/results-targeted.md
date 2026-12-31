P=3, depth 24, 3M-round keys. Bounds are log2 of a failure probability; 0 means no useful bound.

## mainnet-stake-2026-12-30.csv

Accounts selected at least 99% of the time, at 19% attacker stake:

- next: 67 accounts with 83% of honest stake
- soft: 51 accounts with 81% of honest stake
- cert: 48 accounts with 80% of honest stake

Only accounts that size does not give away can become predictable:

| Attacker stake | Next misses, VRF | Next misses | B.1, VRF | B.1, if silenced | A.1, VRF | A.1, if compromised |
|---|---|---|---|---|---|---|
| 5% | 5.1e-43 | 5.2e-43 | -259 | -259 | -360 | -360 |
| 10% | 2e-24 | 2.1e-24 | -199 | -199 | -259 | -259 |
| 15% | 6.3e-11 | 6.9e-11 | -164 | -164 | -184 | -184 |
| 17% | 4.5e-07 | 5e-07 | -153 | -153 | -160 | -160 |
| 19% | 0.00038 | 0.00042 | -143 | -143 | -138 | -138 |
| 20% | 0.0049 | 0.0053 | -135 | -135 | -128 | -128 |
| 21% | 0.036 | 0.039 | -120 | -119 | -119 | -118 |
| 22% | 0.16 | 0.17 | -91 | -90 | -110 | -109 |
| 23% | 0.42 | 0.44 | -51 | -49 | -101 | -101 |
| 25% | 0.92 | 0.93 | 0 | 0 | -86 | -85 |

The attacker picks K accounts per period, by size or by revealed votes (19% attacker stake):

| K | Stake of the K largest | A.1, VRF | A.1 | Next misses, VRF | Next misses | B.1, VRF | B.1 |
|---|---|---|---|---|---|---|---|
| 0 | 0.0% | -138.2 | -138.2 | 0.03% | 0.04% | -143 | -143 |
| 1 | 3.3% | -107.4 | -107.4 | 21.24% | 22.04% | -89 | -89 |
| 2 | 6.2% | -84.7 | -84.7 | 93.88% | 94.13% | 0 | 0 |
| 3 | 9.0% | -66.1 | -66.2 | 100.00% | 99.98% | 0 | 0 |
| 5 | 14.1% | -39.6 | -39.6 | 100.00% | 100.00% | 0 | 0 |
| 10 | 24.0% | -9.9 | -9.8 | 100.00% | 100.00% | 0 | 0 |

The attacker picks K accounts per period, by size or by revealed votes (20% attacker stake):

| K | Stake of the K largest | A.1, VRF | A.1 | Next misses, VRF | Next misses | B.1, VRF | B.1 |
|---|---|---|---|---|---|---|---|
| 0 | 0.0% | -128.2 | -128.3 | 0.49% | 0.49% | -135 | -135 |
| 1 | 3.2% | -99.5 | -99.5 | 49.77% | 49.76% | -45 | -45 |
| 2 | 6.1% | -78.2 | -78.2 | 99.06% | 98.87% | 0 | 0 |
| 3 | 8.9% | -60.8 | -60.9 | 100.00% | 100.00% | 0 | 0 |
| 5 | 13.9% | -36.1 | -36.1 | 100.00% | 100.00% | 0 | 0 |
| 10 | 23.7% | -8.6 | -8.6 | 100.00% | 100.00% | 0 | 0 |
