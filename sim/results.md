Attacker 20.0%. Bounds are log2 of a failure probability; 0 means no useful bound.

## zipf: 1,000 accounts, stake ~ 1/rank

| Pool used (n/M) | Avg predictable stake (next) | Next misses quorum | A.1 double soft quorum, if compromised | B.1, if silenced | B.2, only next_0 exposed | B.2, all next-steps exposed |
|---|---|---|---|---|---|---|
| 0 | 0.00% | 0.49% | -128 | -135 | -95 | -95 |
| 0.0005 | 0.04% | 0.69% | -49 | -134 | -94 | -4 |
| 0.001 | 0.07% | 0.90% | -46 | -133 | -94 | -3 |
| 0.002 | 0.15% | 1.33% | -43 | -131 | -93 | -2 |
| 0.004 | 0.30% | 2.26% | -40 | -127 | -93 | -1 |
| 0.007 | 0.52% | 3.80% | -37 | -120 | -92 | -0 |
| 0.012 | 0.89% | 6.79% | -33 | -110 | -91 | 0 |
| 0.02 | 1.47% | 12.70% | -30 | -92 | -90 | 0 |
| 0.03 | 2.20% | 21.87% | -26 | -72 | -89 | 0 |
| 0.045 | 3.28% | 38.18% | -23 | -43 | -89 | 0 |
| 0.06 | 4.34% | 55.12% | -20 | -19 | -88 | 0 |
| 0.08 | 5.73% | 74.41% | -18 | 0 | -88 | 0 |
| 0.12 | 8.44% | 94.60% | -13 | 0 | -87 | 0 |
| 0.18 | 12.31% | 99.79% | -9 | 0 | -87 | 0 |
| 0.27 | 17.72% | 100.00% | -6 | 0 | -87 | 0 |
| 0.4 | 24.76% | 100.00% | -3 | 0 | -87 | 0 |
| 0.6 | 34.04% | 100.00% | -1 | 0 | -87 | 0 |
| 1 | 48.07% | 100.00% | -0 | 0 | -87 | 0 |
| 0.004: P=3, depth 24, key expiry under withheld blocks | 0.29% | 2.19% | -40 | -127 | -93 | -1 |
| 0.063: P=2, depth 23, key expiry under withheld blocks | 4.54% | 58.13% | -20 | -15 | -88 | 0 |
| 0.139: P=1, depth 23, key expiry under withheld blocks | 9.70% | 97.87% | -12 | 0 | -87 | 0 |
| 0.628: P=1, depth 22, key expiry under withheld blocks | 35.20% | 100.00% | -1 | 0 | -87 | 0 |

Days until next votes miss quorum in 10% / 50% of pool periods:

| Design | Attack | Pool periods/day | 10% | 50% |
|---|---|---|---|---|
| P=3, depth 24 | one round kept stuck | 5,082 | 25.0 | 84.9 |
| P=3, depth 24 | withheld blocks (stake only) | 194 | key expires first | key expires first |
| P=2, depth 23 | one round kept stuck | 5,082 | 7.7 | 26.1 |
| P=2, depth 23 | withheld blocks (stake only) | 971 | 40.2 | 136.5 |
| P=1, depth 23 | one round kept stuck | 5,082 | 17.3 | 58.8 |
| P=1, depth 23 | one failed period per round | 12,706 | 6.9 | 23.5 |
| P=1, depth 23 | withheld blocks (stake only) | 4,854 | 18.1 | 61.6 |
| P=1, depth 22 | one round kept stuck | 5,082 | 3.8 | 13.0 |
| P=1, depth 22 | one failed period per round | 12,706 | 1.5 | 5.2 |
| P=1, depth 22 | withheld blocks (stake only) | 4,854 | 4.0 | 13.6 |

## flat: 1,000 equal accounts

| Pool used (n/M) | Avg predictable stake (next) | Next misses quorum | A.1 double soft quorum, if compromised | B.1, if silenced | B.2, only next_0 exposed | B.2, all next-steps exposed |
|---|---|---|---|---|---|---|
| 0 | 0.00% | 0.49% | -128 | -135 | -95 | -95 |
| 0.0005 | 0.04% | 0.54% | -128 | -135 | -95 | -85 |
| 0.001 | 0.08% | 0.59% | -127 | -135 | -94 | -78 |
| 0.002 | 0.16% | 0.72% | -126 | -134 | -94 | -68 |
| 0.004 | 0.31% | 1.03% | -124 | -133 | -94 | -55 |
| 0.007 | 0.55% | 1.72% | -121 | -131 | -93 | -41 |
| 0.012 | 0.94% | 3.65% | -117 | -126 | -92 | -27 |
| 0.02 | 1.56% | 9.81% | -110 | -114 | -91 | -14 |
| 0.03 | 2.32% | 24.36% | -103 | -92 | -89 | -5 |
| 0.045 | 3.46% | 56.08% | -92 | -52 | -88 | 0 |
| 0.06 | 4.58% | 82.92% | -83 | -15 | -87 | 0 |
| 0.08 | 6.04% | 97.44% | -73 | 0 | -87 | 0 |
| 0.12 | 8.89% | 99.99% | -56 | 0 | -87 | 0 |
| 0.18 | 12.96% | 100.00% | -37 | 0 | -87 | 0 |
| 0.27 | 18.63% | 100.00% | -20 | 0 | -87 | 0 |
| 0.4 | 25.98% | 100.00% | -7 | 0 | -87 | 0 |
| 0.6 | 35.61% | 100.00% | -0 | 0 | -87 | 0 |
| 1 | 50.03% | 100.00% | -0 | 0 | -87 | 0 |
| 0.004: P=3, depth 24, key expiry under withheld blocks | 0.30% | 1.01% | -124 | -133 | -94 | -55 |
| 0.063: P=2, depth 23, key expiry under withheld blocks | 4.78% | 86.32% | -82 | -9 | -87 | 0 |
| 0.139: P=1, depth 23, key expiry under withheld blocks | 10.22% | 100.00% | -49 | 0 | -87 | 0 |
| 0.628: P=1, depth 22, key expiry under withheld blocks | 36.81% | 100.00% | -0 | 0 | -87 | 0 |

Days until next votes miss quorum in 10% / 50% of pool periods:

| Design | Attack | Pool periods/day | 10% | 50% |
|---|---|---|---|---|
| P=3, depth 24 | one round kept stuck | 5,082 | 30.8 | 64.5 |
| P=3, depth 24 | withheld blocks (stake only) | 194 | key expires first | key expires first |
| P=2, depth 23 | one round kept stuck | 5,082 | 9.5 | 19.8 |
| P=2, depth 23 | withheld blocks (stake only) | 971 | 49.5 | 103.7 |
| P=1, depth 23 | one round kept stuck | 5,082 | 21.3 | 44.7 |
| P=1, depth 23 | one failed period per round | 12,706 | 8.5 | 17.9 |
| P=1, depth 23 | withheld blocks (stake only) | 4,854 | 22.4 | 46.8 |
| P=1, depth 22 | one round kept stuck | 5,082 | 4.7 | 9.9 |
| P=1, depth 22 | one failed period per round | 12,706 | 1.9 | 4.0 |
| P=1, depth 22 | withheld blocks (stake only) | 4,854 | 5.0 | 10.4 |

## concentrated: 100 accounts, stake ~ 1/rank

| Pool used (n/M) | Avg predictable stake (next) | Next misses quorum | A.1 double soft quorum, if compromised | B.1, if silenced | B.2, only next_0 exposed | B.2, all next-steps exposed |
|---|---|---|---|---|---|---|
| 0 | 0.00% | 0.49% | -128 | -135 | -95 | -95 |
| 0.0005 | 0.04% | 0.77% | -31 | -134 | -94 | -3 |
| 0.001 | 0.08% | 1.06% | -29 | -132 | -94 | -2 |
| 0.002 | 0.16% | 1.65% | -27 | -129 | -93 | -1 |
| 0.004 | 0.32% | 2.87% | -24 | -124 | -92 | -0 |
| 0.007 | 0.56% | 4.82% | -22 | -115 | -92 | 0 |
| 0.012 | 0.95% | 8.38% | -20 | -102 | -91 | 0 |
| 0.02 | 1.58% | 14.73% | -17 | -82 | -90 | 0 |
| 0.03 | 2.36% | 23.52% | -15 | -60 | -89 | 0 |
| 0.045 | 3.52% | 37.49% | -13 | -32 | -89 | 0 |
| 0.06 | 4.66% | 51.11% | -12 | -10 | -88 | 0 |
| 0.08 | 6.15% | 66.89% | -10 | 0 | -88 | 0 |
| 0.12 | 9.05% | 87.37% | -8 | 0 | -87 | 0 |
| 0.18 | 13.18% | 97.92% | -5 | 0 | -87 | 0 |
| 0.27 | 18.93% | 99.92% | -3 | 0 | -87 | 0 |
| 0.4 | 26.37% | 100.00% | -2 | 0 | -87 | 0 |
| 0.6 | 36.09% | 100.00% | -1 | 0 | -87 | 0 |
| 1 | 50.57% | 100.00% | -0 | 0 | -87 | 0 |
| 0.004: P=3, depth 24, key expiry under withheld blocks | 0.31% | 2.78% | -25 | -124 | -92 | -0 |
| 0.063: P=2, depth 23, key expiry under withheld blocks | 4.87% | 53.51% | -11 | -6 | -88 | 0 |
| 0.139: P=1, depth 23, key expiry under withheld blocks | 10.39% | 92.61% | -7 | 0 | -87 | 0 |
| 0.628: P=1, depth 22, key expiry under withheld blocks | 37.31% | 100.00% | -1 | 0 | -87 | 0 |

Days until next votes miss quorum in 10% / 50% of pool periods:

| Design | Attack | Pool periods/day | 10% | 50% |
|---|---|---|---|---|
| P=3, depth 24 | one round kept stuck | 5,082 | 21.5 | 90.0 |
| P=3, depth 24 | withheld blocks (stake only) | 194 | key expires first | key expires first |
| P=2, depth 23 | one round kept stuck | 5,082 | 6.6 | 27.6 |
| P=2, depth 23 | withheld blocks (stake only) | 971 | 34.6 | 144.6 |
| P=1, depth 23 | one round kept stuck | 5,082 | 14.9 | 62.3 |
| P=1, depth 23 | one failed period per round | 12,706 | 6.0 | 24.9 |
| P=1, depth 23 | withheld blocks (stake only) | 4,854 | 15.6 | 65.3 |
| P=1, depth 22 | one round kept stuck | 5,082 | 3.3 | 13.8 |
| P=1, depth 22 | one failed period per round | 12,706 | 1.3 | 5.5 |
| P=1, depth 22 | withheld blocks (stake only) | 4,854 | 3.5 | 14.5 |
