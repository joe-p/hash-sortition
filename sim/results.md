Attacker 19.0%. Bounds are log2 of a failure probability; 0 means no useful bound.

## zipf: 1,000 accounts, stake ~ 1/rank

| Pool used (n/M) | Avg predictable stake (next) | Next misses quorum | A.1 double soft quorum, if compromised | B.1, if silenced | B.2, only next_0 exposed | B.2, all next-steps exposed |
|---|---|---|---|---|---|---|
| 0 | 0.00% | 0.04% | -138 | -143 | -146 | -146 |
| 0.0005 | 0.04% | 0.16% | -51 | -142 | -144 | -4 |
| 0.001 | 0.08% | 0.29% | -48 | -141 | -143 | -3 |
| 0.002 | 0.15% | 0.54% | -45 | -140 | -143 | -2 |
| 0.004 | 0.30% | 1.09% | -41 | -137 | -142 | -1 |
| 0.007 | 0.53% | 2.00% | -38 | -132 | -141 | -0 |
| 0.012 | 0.90% | 3.77% | -35 | -123 | -140 | 0 |
| 0.02 | 1.49% | 7.33% | -31 | -109 | -139 | 0 |
| 0.03 | 2.23% | 13.17% | -28 | -91 | -138 | 0 |
| 0.045 | 3.32% | 24.86% | -24 | -64 | -137 | 0 |
| 0.06 | 4.40% | 39.14% | -21 | -40 | -136 | 0 |
| 0.08 | 5.81% | 59.05% | -18 | -12 | -136 | 0 |
| 0.12 | 8.55% | 87.65% | -14 | 0 | -135 | 0 |
| 0.18 | 12.48% | 99.18% | -10 | 0 | -135 | 0 |
| 0.27 | 17.96% | 100.00% | -6 | 0 | -135 | 0 |
| 0.4 | 25.10% | 100.00% | -3 | 0 | -135 | 0 |
| 0.6 | 34.49% | 100.00% | -1 | 0 | -135 | 0 |
| 1 | 48.71% | 100.00% | -0 | 0 | -135 | 0 |
| 0.003: P=3, depth 24, key expiry under withheld blocks | 0.25% | 0.89% | -43 | -138 | -142 | -2 |
| 0.056: P=2, depth 23, key expiry under withheld blocks | 4.11% | 35.15% | -22 | -46 | -137 | 0 |
| 0.131: P=1, depth 23, key expiry under withheld blocks | 9.26% | 91.75% | -13 | 0 | -135 | 0 |
| 0.589: P=1, depth 22, key expiry under withheld blocks | 34.03% | 100.00% | -1 | 0 | -135 | 0 |

Days until next votes miss quorum in 10% / 50% of pool periods:

| Design | Attack | Pool periods/day | 10% | 50% |
|---|---|---|---|---|
| P=3, depth 24 | one round kept stuck | 5,082 | 37.6 | 108.5 |
| P=3, depth 24 | withheld blocks (stake only) | 169 | key expires first | key expires first |
| P=2, depth 23 | one round kept stuck | 5,082 | 11.5 | 33.3 |
| P=2, depth 23 | withheld blocks (stake only) | 892 | 65.8 | key expires first |
| P=1, depth 23 | one round kept stuck | 5,082 | 26.1 | 75.2 |
| P=1, depth 23 | one failed period per round | 12,706 | 10.4 | 30.1 |
| P=1, depth 23 | withheld blocks (stake only) | 4,694 | 28.2 | 81.4 |
| P=1, depth 22 | one round kept stuck | 5,082 | 5.8 | 16.7 |
| P=1, depth 22 | one failed period per round | 12,706 | 2.3 | 6.7 |
| P=1, depth 22 | withheld blocks (stake only) | 4,694 | 6.3 | 18.0 |

## flat: 1,000 equal accounts

| Pool used (n/M) | Avg predictable stake (next) | Next misses quorum | A.1 double soft quorum, if compromised | B.1, if silenced | B.2, only next_0 exposed | B.2, all next-steps exposed |
|---|---|---|---|---|---|---|
| 0 | 0.00% | 0.04% | -138 | -143 | -146 | -146 |
| 0.0005 | 0.04% | 0.04% | -138 | -143 | -146 | -128 |
| 0.001 | 0.08% | 0.05% | -137 | -143 | -146 | -117 |
| 0.002 | 0.16% | 0.06% | -136 | -143 | -146 | -102 |
| 0.004 | 0.32% | 0.10% | -134 | -142 | -145 | -82 |
| 0.007 | 0.56% | 0.20% | -131 | -142 | -144 | -64 |
| 0.012 | 0.95% | 0.54% | -126 | -140 | -143 | -45 |
| 0.02 | 1.58% | 2.11% | -119 | -136 | -141 | -26 |
| 0.03 | 2.35% | 7.86% | -110 | -124 | -139 | -13 |
| 0.045 | 3.50% | 29.38% | -99 | -92 | -137 | -2 |
| 0.06 | 4.64% | 60.91% | -90 | -50 | -136 | 0 |
| 0.08 | 6.12% | 90.33% | -78 | -4 | -135 | 0 |
| 0.12 | 9.01% | 99.92% | -60 | 0 | -135 | 0 |
| 0.18 | 13.13% | 100.00% | -41 | 0 | -135 | 0 |
| 0.27 | 18.87% | 100.00% | -22 | 0 | -135 | 0 |
| 0.4 | 26.32% | 100.00% | -7 | 0 | -135 | 0 |
| 0.6 | 36.08% | 100.00% | -1 | 0 | -135 | 0 |
| 1 | 50.68% | 100.00% | -0 | 0 | -135 | 0 |
| 0.003: P=3, depth 24, key expiry under withheld blocks | 0.26% | 0.09% | -135 | -142 | -145 | -88 |
| 0.056: P=2, depth 23, key expiry under withheld blocks | 4.33% | 52.46% | -92 | -61 | -136 | 0 |
| 0.131: P=1, depth 23, key expiry under withheld blocks | 9.75% | 99.99% | -56 | 0 | -135 | 0 |
| 0.589: P=1, depth 22, key expiry under withheld blocks | 35.60% | 100.00% | -1 | 0 | -135 | 0 |

Days until next votes miss quorum in 10% / 50% of pool periods:

| Design | Attack | Pool periods/day | 10% | 50% |
|---|---|---|---|---|
| P=3, depth 24 | one round kept stuck | 5,082 | 48.2 | 83.9 |
| P=3, depth 24 | withheld blocks (stake only) | 169 | key expires first | key expires first |
| P=2, depth 23 | one round kept stuck | 5,082 | 14.8 | 25.8 |
| P=2, depth 23 | withheld blocks (stake only) | 892 | 84.3 | 146.8 |
| P=1, depth 23 | one round kept stuck | 5,082 | 33.4 | 58.1 |
| P=1, depth 23 | one failed period per round | 12,706 | 13.4 | 23.2 |
| P=1, depth 23 | withheld blocks (stake only) | 4,694 | 36.2 | 62.9 |
| P=1, depth 22 | one round kept stuck | 5,082 | 7.4 | 12.9 |
| P=1, depth 22 | one failed period per round | 12,706 | 3.0 | 5.2 |
| P=1, depth 22 | withheld blocks (stake only) | 4,694 | 8.0 | 13.9 |

## concentrated: 100 accounts, stake ~ 1/rank

| Pool used (n/M) | Avg predictable stake (next) | Next misses quorum | A.1 double soft quorum, if compromised | B.1, if silenced | B.2, only next_0 exposed | B.2, all next-steps exposed |
|---|---|---|---|---|---|---|
| 0 | 0.00% | 0.04% | -138 | -143 | -146 | -146 |
| 0.0005 | 0.04% | 0.22% | -33 | -142 | -144 | -4 |
| 0.001 | 0.08% | 0.41% | -30 | -140 | -143 | -3 |
| 0.002 | 0.16% | 0.80% | -28 | -138 | -142 | -2 |
| 0.004 | 0.32% | 1.60% | -25 | -133 | -141 | -1 |
| 0.007 | 0.57% | 2.89% | -23 | -127 | -140 | 0 |
| 0.012 | 0.97% | 5.26% | -21 | -115 | -139 | 0 |
| 0.02 | 1.60% | 9.65% | -18 | -98 | -138 | 0 |
| 0.03 | 2.39% | 16.04% | -16 | -77 | -138 | 0 |
| 0.045 | 3.56% | 27.08% | -14 | -50 | -137 | 0 |
| 0.06 | 4.72% | 39.02% | -12 | -27 | -136 | 0 |
| 0.08 | 6.23% | 54.62% | -10 | -2 | -136 | 0 |
| 0.12 | 9.16% | 79.00% | -8 | 0 | -135 | 0 |
| 0.18 | 13.34% | 95.44% | -6 | 0 | -135 | 0 |
| 0.27 | 19.17% | 99.75% | -3 | 0 | -135 | 0 |
| 0.4 | 26.70% | 100.00% | -2 | 0 | -135 | 0 |
| 0.6 | 36.55% | 100.00% | -1 | 0 | -135 | 0 |
| 1 | 51.20% | 100.00% | -0 | 0 | -135 | 0 |
| 0.003: P=3, depth 24, key expiry under withheld blocks | 0.26% | 1.30% | -26 | -135 | -141 | -1 |
| 0.056: P=2, depth 23, key expiry under withheld blocks | 4.41% | 35.79% | -12 | -33 | -137 | 0 |
| 0.131: P=1, depth 23, key expiry under withheld blocks | 9.92% | 83.48% | -7 | 0 | -135 | 0 |
| 0.589: P=1, depth 22, key expiry under withheld blocks | 36.06% | 100.00% | -1 | 0 | -135 | 0 |

Days until next votes miss quorum in 10% / 50% of pool periods:

| Design | Attack | Pool periods/day | 10% | 50% |
|---|---|---|---|---|
| P=3, depth 24 | one round kept stuck | 5,082 | 31.5 | 113.4 |
| P=3, depth 24 | withheld blocks (stake only) | 169 | key expires first | key expires first |
| P=2, depth 23 | one round kept stuck | 5,082 | 9.7 | 34.8 |
| P=2, depth 23 | withheld blocks (stake only) | 892 | 55.0 | key expires first |
| P=1, depth 23 | one round kept stuck | 5,082 | 21.8 | 78.5 |
| P=1, depth 23 | one failed period per round | 12,706 | 8.7 | 31.4 |
| P=1, depth 23 | withheld blocks (stake only) | 4,694 | 23.6 | 85.0 |
| P=1, depth 22 | one round kept stuck | 5,082 | 4.8 | 17.4 |
| P=1, depth 22 | one failed period per round | 12,706 | 1.9 | 7.0 |
| P=1, depth 22 | withheld blocks (stake only) | 4,694 | 5.2 | 18.8 |
