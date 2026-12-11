# Committee-signing scaling sweep

Single host, all parties on loopback TCP. Semi-honest ATLAS and malicious-with-abort ATLAS, honest majority (n = 2t + 1). Research prototype with no outside review; wall times on one host do not carry over to a network.

Host: AMD Ryzen Threadripper PRO 5975WX 32-Cores, 64 cores, 169.0 GB RAM, Ubuntu 24.04.4 LTS, kernel 6.18.33.2-microsoft-standard-WSL2 (WSL2).

| n | protocol | mode | run | status | rounds/attempt | MB/party/attempt | wall/attempt (s) | peak RSS/party (MB) | peak RSS total (GB) | threads/party | verified | byte-identical |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 63 | semi-honest | audit | 1 | ok | 2,518 | 69.72 | 38.2 | 115.7 | 7.5 | 251 | True | True |
| 63 | semi-honest | audit | 2 | ok | 2,518 | 69.72 | 38.2 | 119.2 | 7.5 | 251 | True | True |
| 63 | semi-honest | audit | 3 | ok | 2,518 | 69.72 | 42.4 | 121.5 | 7.5 | 251 | True | True |
| 63 | semi-honest | random | 1 | ok | 2,514 | 70.59 | 38.9 | 119.9 | 7.5 | 251 | True | – |
| 63 | semi-honest | random | 2 | ok | 2,517 | 70.62 | 39.6 | 117.9 | 7.5 | 251 | True | – |
| 63 | semi-honest | random | 3 | ok | 2,517 | 70.62 | 38.6 | 117.3 | 7.5 | 251 | True | – |
| 63 | malicious-with-abort | audit | 1 | ok | 2,822 | 72.35 | 60.7 | 190.7 | 11.7 | 251 | True | True |
| 63 | malicious-with-abort | audit | 2 | ok | 2,822 | 72.35 | 63.8 | 184.3 | 11.7 | 251 | True | True |
| 63 | malicious-with-abort | audit | 3 | ok | 2,822 | 72.35 | 64.2 | 189.5 | 11.7 | 251 | True | True |
| 63 | malicious-with-abort | random | 1 | ok | 2,815 | 72.91 | 60.7 | 188.6 | 11.7 | 251 | True | – |
| 63 | malicious-with-abort | random | 2 | ok | 2,816 | 72.92 | 60.8 | 190.4 | 11.7 | 251 | True | – |
| 63 | malicious-with-abort | random | 3 | ok | 2,821 | 72.95 | 60.7 | 189.6 | 11.6 | 251 | True | – |
| 95 | semi-honest | audit | 1 | ok | 2,614 | 70.37 | 84.0 | 146.1 | 13.3 | 379 | True | True |
| 95 | semi-honest | audit | 2 | ok | 2,614 | 70.37 | 86.2 | 145.2 | 13.3 | 379 | True | True |
| 95 | semi-honest | audit | 3 | ok | 2,614 | 70.37 | 87.2 | 144.1 | 13.3 | 379 | True | True |
| 95 | malicious-with-abort | audit | 1 | ok | 2,982 | 73.64 | 155.9 | 208.7 | 19.6 | 379 | True | True |
| 95 | malicious-with-abort | audit | 2 | ok | 2,982 | 73.64 | 159.1 | 207.3 | 19.5 | 379 | True | True |
| 95 | malicious-with-abort | audit | 3 | ok | 2,982 | 73.64 | 158.9 | 214.6 | 19.6 | 379 | True | True |
| 127 | semi-honest | audit | 1 | ok | 2,710 | 70.83 | 155.3 | 165.9 | 19.9 | 507 | True | True |
| 127 | semi-honest | audit | 2 | ok | 2,710 | 70.83 | 156.3 | 167.4 | 19.9 | 507 | True | True |
| 127 | semi-honest | audit | 3 | ok | 2,710 | 70.83 | 156.4 | 168.3 | 19.9 | 507 | True | True |
| 127 | malicious-with-abort | audit | 1 | ok | 3,142 | 74.93 | 370.6 | 234.0 | 28.4 | 507 | True | True |
| 127 | malicious-with-abort | audit | 2 | ok | 3,142 | 74.93 | 365.6 | 239.5 | 28.0 | 507 | True | True |
| 127 | malicious-with-abort | audit | 3 | ok | 3,142 | 74.93 | 369.0 | 236.0 | 28.4 | 507 | True | True |
| 191 | semi-honest | audit | 1 | ok | 2,909 | 73.37 | 411.2 | 220.0 | 37.2 | 763 | True | True |
| 191 | semi-honest | audit | 2 | ok | 2,902 | 71.55 | 389.9 | 220.0 | 37.2 | 763 | True | True |
| 191 | semi-honest | audit | 3 | ok | 2,902 | 71.55 | 396.1 | 219.5 | 37.2 | 763 | True | True |
| 191 | malicious-with-abort | audit | 1 | ok | 3,462 | 77.9 | 1621.7 | 298.0 | 51.9 | 763 | True | True |
| 191 | malicious-with-abort | audit | 2 | ok | 3,462 | 77.9 | 1611.0 | 297.7 | 52.0 | 763 | True | True |
| 191 | malicious-with-abort | audit | 3 | ok | 3,462 | 77.9 | 1607.8 | 297.5 | 52.0 | 763 | True | True |
| 255 | semi-honest | audit | 1 | ok | 3,092 | 71.8 | 786.8 | 272.3 | 58.7 | 1,019 | True | True |
| 255 | semi-honest | audit | 2 | failed | – | – | – | – | 48.7 | 1,019 | – | – |
| 255 | semi-honest | audit | 3 | failed | – | – | – | – | 48.7 | 1,019 | – | – |
| 255 | malicious-with-abort | audit | 1 | ok | 3,780 | 81.17 | 5439.3 | 353.1 | 76.9 | 1,019 | True | True |
| 255 | malicious-with-abort | audit | 2 | ok | 3,780 | 81.17 | 5434.4 | 349.1 | 76.9 | 1,019 | True | True |
| 255 | malicious-with-abort | audit | 3 | ok | 3,780 | 81.17 | 5443.8 | 348.8 | 76.9 | 1,019 | True | True |

Spread over repeats: median (min to max) of the successful runs.

| n | protocol | mode | runs | wall/attempt (s) | wall, whole run (s) | rounds/attempt | MB/party/attempt | peak RSS/party (MB) |
|---|---|---|---|---|---|---|---|---|
| 63 | semi-honest | audit | 3 | 38.2 (38.2 to 42.4) | 154.7 (45.1 to 220.0) | 2518 (2518 to 2518) | 69.7 (69.72 to 69.72) | 119.2 (115.7 to 121.5) |
| 63 | semi-honest | random | 3 | 38.9 (38.6 to 39.6) | 217.0 (215.5 to 385.3) | 2517 (2514 to 2517) | 70.6 (70.59 to 70.62) | 117.9 (117.3 to 119.9) |
| 63 | malicious-with-abort | audit | 3 | 63.8 (60.7 to 64.2) | 66.9 (63.5 to 67.2) | 2822 (2822 to 2822) | 72.3 (72.35 to 72.35) | 189.5 (184.3 to 190.7) |
| 63 | malicious-with-abort | random | 3 | 60.7 (60.7 to 60.8) | 359.3 (240.7 to 481.0) | 2816 (2815 to 2821) | 72.9 (72.91 to 72.95) | 189.6 (188.6 to 190.4) |
| 95 | semi-honest | audit | 3 | 86.2 (84.0 to 87.2) | 92.6 (91.6 to 261.9) | 2614 (2614 to 2614) | 70.4 (70.37 to 70.37) | 145.2 (144.1 to 146.1) |
| 95 | malicious-with-abort | audit | 3 | 158.9 (155.9 to 159.1) | 165.8 (163.4 to 165.9) | 2982 (2982 to 2982) | 73.6 (73.64 to 73.64) | 208.7 (207.3 to 214.6) |
| 127 | semi-honest | audit | 3 | 156.3 (155.3 to 156.4) | 167.2 (167.0 to 343.2) | 2710 (2710 to 2710) | 70.8 (70.83 to 70.83) | 167.4 (165.9 to 168.3) |
| 127 | malicious-with-abort | audit | 3 | 369.0 (365.6 to 370.6) | 385.3 (380.5 to 385.6) | 3142 (3142 to 3142) | 74.9 (74.93 to 74.93) | 236.0 (234.0 to 239.5) |
| 191 | semi-honest | audit | 3 | 396.1 (389.9 to 411.2) | 433.4 (427.1 to 626.8) | 2902 (2902 to 2909) | 71.5 (71.55 to 73.37) | 220.0 (219.5 to 220.0) |
| 191 | malicious-with-abort | audit | 3 | 1611.0 (1607.8 to 1621.7) | 1670.0 (1667.3 to 1680.7) | 3462 (3462 to 3462) | 77.9 (77.9 to 77.9) | 297.7 (297.5 to 298.0) |
| 255 | malicious-with-abort | audit | 3 | 5439.3 (5434.4 to 5443.8) | 5609.7 (5604.0 to 5617.1) | 3780 (3780 to 3780) | 81.2 (81.17 to 81.17) | 349.1 (348.8 to 353.1) |

Random-mode signatures (real rejection sampling): attempts and time per signature. A random-mode run deals a fresh key and compiles the programs for it, so the whole run includes a compile.

| n | protocol | run | attempts | wall/attempt (s) | wall, whole run incl. compile (s) |
|---|---|---|---|---|---|
| 63 | semi-honest | 1 | 5 | 38.9 | 385.3 |
| 63 | semi-honest | 2 | 1 | 39.6 | 217.0 |
| 63 | semi-honest | 3 | 1 | 38.6 | 215.5 |
| 63 | malicious-with-abort | 1 | 5 | 60.7 | 481.0 |
| 63 | malicious-with-abort | 2 | 3 | 60.8 | 359.3 |
| 63 | malicious-with-abort | 3 | 1 | 60.7 | 240.7 |

7 failed tries are recorded in results.jsonl with their error tails.
