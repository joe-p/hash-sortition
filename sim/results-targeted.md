P=3, depth 24, 3M-round keys. Bounds are log2 of a failure probability; 0 means no useful bound.

## mainnet-stake-2026-12-30.csv

Accounts selected at least 99% of the time, at 20% attacker stake:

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

The attacker picks K accounts per period, by size or by revealed votes (5% attacker stake):

| K | Stake of the K largest | A.1, VRF | A.1 | Next misses, VRF | Next misses | B.1, VRF | B.1 |
|---|---|---|---|---|---|---|---|
| 0 | 0.0% | -360.4 | -360.5 | 0.00% | 0.00% | -259 | -259 |
| 1 | 3.8% | -280.3 | -280.2 | 0.00% | 0.00% | -259 | -259 |
| 2 | 7.2% | -223.3 | -223.4 | 0.00% | 0.00% | -259 | -259 |
| 3 | 10.5% | -177.9 | -177.9 | 0.00% | 0.00% | -259 | -259 |
| 5 | 16.5% | -113.9 | -113.9 | 8.48% | 8.48% | -179 | -179 |
| 10 | 28.2% | -39.1 | -39.1 | 100.00% | 100.00% | 0 | 0 |

The attacker picks K accounts per period, by size or by revealed votes (10% attacker stake):

| K | Stake of the K largest | A.1, VRF | A.1 | Next misses, VRF | Next misses | B.1, VRF | B.1 |
|---|---|---|---|---|---|---|---|
| 0 | 0.0% | -259.4 | -259.3 | 0.00% | 0.00% | -199 | -199 |
| 1 | 3.6% | -202.8 | -202.9 | 0.00% | 0.00% | -199 | -199 |
| 2 | 6.8% | -161.8 | -161.8 | 0.00% | 0.00% | -199 | -199 |
| 3 | 10.0% | -128.6 | -128.6 | 0.45% | 0.45% | -192 | -192 |
| 5 | 15.7% | -81.2 | -81.2 | 97.56% | 97.56% | 0 | 0 |
| 10 | 26.7% | -25.8 | -25.8 | 100.00% | 100.00% | 0 | 0 |

The attacker picks K accounts per period, by size or by revealed votes (15% attacker stake):

| K | Stake of the K largest | A.1, VRF | A.1 | Next misses, VRF | Next misses | B.1, VRF | B.1 |
|---|---|---|---|---|---|---|---|
| 0 | 0.0% | -184.5 | -184.5 | 0.00% | 0.00% | -164 | -164 |
| 1 | 3.4% | -144.3 | -144.1 | 0.01% | 0.01% | -164 | -164 |
| 2 | 6.5% | -114.4 | -114.5 | 7.72% | 7.73% | -131 | -131 |
| 3 | 9.4% | -90.4 | -90.4 | 82.67% | 82.68% | -4 | -4 |
| 5 | 14.8% | -55.6 | -55.6 | 100.00% | 100.00% | 0 | 0 |
| 10 | 25.2% | -15.8 | -15.8 | 100.00% | 100.00% | 0 | 0 |

The attacker picks K accounts per period, by size or by revealed votes (20% attacker stake):

| K | Stake of the K largest | A.1, VRF | A.1 | Next misses, VRF | Next misses | B.1, VRF | B.1 |
|---|---|---|---|---|---|---|---|
| 0 | 0.0% | -128.2 | -128.3 | 0.49% | 0.49% | -135 | -135 |
| 1 | 3.2% | -99.5 | -99.5 | 49.45% | 49.46% | -45 | -45 |
| 2 | 6.1% | -78.2 | -78.2 | 98.99% | 98.99% | 0 | 0 |
| 3 | 8.9% | -60.8 | -60.9 | 100.00% | 100.00% | 0 | 0 |
| 5 | 13.9% | -36.1 | -36.1 | 100.00% | 100.00% | 0 | 0 |
| 10 | 23.7% | -8.6 | -8.6 | 100.00% | 100.00% | 0 | 0 |
