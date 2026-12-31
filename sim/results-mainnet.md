Attacker 19.0%. Bounds are log2 of a failure probability; 0 means no useful bound.

## mainnet-stake-2026-12-30.csv

| Design | Pool used | Next misses | B.1, if silenced | A.1, if compromised | A.1, nothing predictable | Stuck round: days to 10% / 50% misses |
|---|---|---|---|---|---|---|
| P=2, depth 23, 3M rounds | 5.60% | 44.77% | -32 | -33 | -138 | 10 / 29 |
| Rotate at 1% pool use | 1.00% | 2.90% | -132 | -58 | -138 | 10 / 29 |
| 1.5M-round keys | 1.24% | 4.07% | -128 | -55 | -138 | 23 / 65 |
| P=3, 1.5M-round keys | 0.33% | 0.61% | -140 | -71 | -138 | 16 / 47 |
| Depth 24 | 1.24% | 4.07% | -128 | -55 | -138 | 45 / 130 |
| Depth 24, rotate at 1% | 1.00% | 2.90% | -132 | -58 | -138 | 45 / 130 |
| P=3, depth 24 (recommended) | 0.33% | 0.61% | -140 | -71 | -138 | 32 / 94 |
| Depth 25 | 0.49% | 1.01% | -139 | -67 | -138 | 115 / 332 |
| P=3, depth 25 | 0.10% | 0.18% | -142 | -83 | -138 | 103 / 296 |
| Two pool slots per vote | 5.60% | 3.43% | -130 | -56 | -138 | 37 / 67 |
| P=3, depth 24, two pool slots | 0.33% | 0.04% | -143 | -106 | -138 | 121 / 219 |
| 2x committees | 5.60% | 45.75% | -34 | -37 | -272 | 11 / 28 |
| 2x committees, thresholds 0.72 | 5.60% | 4.81% | -106 | -23 | -165 | 32 / 60 |
| 3x committees, thresholds 0.72 | 5.60% | 4.77% | -107 | -24 | -245 | 32 / 59 |
| P=3, depth 24, 2x committees, thresholds 0.72 | 0.33% | 0.00% | -144 | -60 | -165 | 104 / 196 |

Costs:

| Design | Normal credential | Next_0 credential in the pool | Largest bundle at this depth | Key generation | Days per key, normal | Days per key, under withheld blocks |
|---|---|---|---|---|---|---|
| P=2, depth 23, 3M rounds | 832 B | 960 B | 7.9 MiB | 1x | 97 | 150 |
| Rotate at 1% pool use | 832 B | 960 B | 7.9 MiB | 1x | 97 | 27 |
| 1.5M-round keys | 832 B | 960 B | 7.9 MiB | 1x | 49 | 75 |
| P=3, 1.5M-round keys | 832 B | 960 B | 7.9 MiB | 1x | 49 | 75 |
| Depth 24 | 864 B | 992 B | 8.1 MiB | 2x | 97 | 150 |
| Depth 24, rotate at 1% | 864 B | 992 B | 8.1 MiB | 2x | 97 | 121 |
| P=3, depth 24 (recommended) | 864 B | 992 B | 8.1 MiB | 2x | 97 | 150 |
| Depth 25 | 896 B | 1,024 B | 8.2 MiB | 4x | 97 | 150 |
| P=3, depth 25 | 896 B | 1,024 B | 8.2 MiB | 4x | 97 | 150 |
| Two pool slots per vote | 832 B | 1,920 B | 12.0 MiB | 1x | 97 | 150 |
| P=3, depth 24, two pool slots | 864 B | 1,984 B | 12.2 MiB | 2x | 97 | 150 |
| 2x committees | 832 B | 960 B | 15.9 MiB | 1x | 97 | 150 |
| 2x committees, thresholds 0.72 | 832 B | 960 B | 15.9 MiB | 1x | 97 | 150 |
| 3x committees, thresholds 0.72 | 832 B | 960 B | 23.8 MiB | 1x | 97 | 150 |
| P=3, depth 24, 2x committees, thresholds 0.72 | 864 B | 992 B | 16.1 MiB | 2x | 97 | 150 |
