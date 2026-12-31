Attacker 20.0%. Bounds are log2 of a failure probability; 0 means no useful bound.

## mainnet-stake-2026-12-30.csv

| Design | Pool used | Next misses | B.1, if silenced | A.1, if compromised | A.1, nothing predictable | Stuck round: days to 10% / 50% misses |
|---|---|---|---|---|---|---|
| P=2, depth 23, 3M rounds | 6.28% | 65.30% | 0 | -30 | -128 | 6 / 23 |
| Rotate at 1% pool use | 1.00% | 7.20% | -114 | -56 | -128 | 6 / 23 |
| 1.5M-round keys | 1.39% | 10.84% | -104 | -52 | -128 | 14 / 51 |
| P=3, 1.5M-round keys | 0.39% | 2.58% | -128 | -67 | -128 | 10 / 37 |
| Depth 24 | 1.39% | 10.84% | -104 | -52 | -128 | 27 / 102 |
| Depth 24, rotate at 1% | 1.00% | 7.20% | -114 | -56 | -128 | 27 / 102 |
| P=3, depth 24 (recommended) | 0.39% | 2.58% | -128 | -67 | -128 | 20 / 73 |
| Depth 25 | 0.54% | 3.63% | -125 | -63 | -128 | 70 / 260 |
| P=3, depth 25 | 0.12% | 1.07% | -133 | -78 | -128 | 63 / 231 |
| Two pool slots per vote | 6.28% | 10.72% | -105 | -52 | -128 | 29 / 58 |
| P=3, depth 24, two pool slots | 0.39% | 0.51% | -135 | -99 | -128 | 93 / 190 |
| 2x committees | 6.28% | 67.54% | 0 | -33 | -252 | 7 / 22 |
| 2x committees, thresholds 0.72 | 6.28% | 11.57% | -72 | -21 | -150 | 28 / 53 |
| 3x committees, thresholds 0.72 | 6.28% | 11.62% | -72 | -22 | -222 | 28 / 53 |
| P=3, depth 24, 2x committees, thresholds 0.72 | 0.39% | 0.00% | -139 | -55 | -150 | 92 / 174 |

Costs:

| Design | Normal credential | Next_0 credential in the pool | Largest bundle at this depth | Key generation | Days per key, normal | Days per key, under withheld blocks |
|---|---|---|---|---|---|---|
| P=2, depth 23, 3M rounds | 832 B | 960 B | 7.9 MiB | 1x | 97 | 155 |
| Rotate at 1% pool use | 832 B | 960 B | 7.9 MiB | 1x | 97 | 25 |
| 1.5M-round keys | 832 B | 960 B | 7.9 MiB | 1x | 49 | 77 |
| P=3, 1.5M-round keys | 832 B | 960 B | 7.9 MiB | 1x | 49 | 77 |
| Depth 24 | 864 B | 992 B | 8.1 MiB | 2x | 97 | 155 |
| Depth 24, rotate at 1% | 864 B | 992 B | 8.1 MiB | 2x | 97 | 111 |
| P=3, depth 24 (recommended) | 864 B | 992 B | 8.1 MiB | 2x | 97 | 155 |
| Depth 25 | 896 B | 1,024 B | 8.2 MiB | 4x | 97 | 155 |
| P=3, depth 25 | 896 B | 1,024 B | 8.2 MiB | 4x | 97 | 155 |
| Two pool slots per vote | 832 B | 1,920 B | 12.0 MiB | 1x | 97 | 155 |
| P=3, depth 24, two pool slots | 864 B | 1,984 B | 12.2 MiB | 2x | 97 | 155 |
| 2x committees | 832 B | 960 B | 15.9 MiB | 1x | 97 | 155 |
| 2x committees, thresholds 0.72 | 832 B | 960 B | 15.9 MiB | 1x | 97 | 155 |
| 3x committees, thresholds 0.72 | 832 B | 960 B | 23.8 MiB | 1x | 97 | 155 |
| P=3, depth 24, 2x committees, thresholds 0.72 | 864 B | 992 B | 16.1 MiB | 2x | 97 | 155 |
