# Limits of the timing tests

Each entry is the smallest delay in cycles, in all calls of one class, that the test flags nine times out of ten. The column of cycles is a median over the processors. Builds named leak have a planted leak.

| operation | cycles | Cascade Lake | Ice Lake | Sapphire Rapids | Emerald Rapids | Granite Rapids | Zen 2 | Zen 3 | Zen 4 | Zen 5 | Neoverse N1 | Neoverse V1 | Neoverse V2 | Apple M2 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| scanner clang-avx2 scan | 342,400 | 44 | 39 ● | 240† | 93† | 125† | 87 | 137† | 36 | 29 |  |  |  |  |
| scanner leak10-avx2 scan | 351,200 | 60 ● | 82 ● | 361 ● | 272 ● | 175 ● | 143 ● | 169 ● | 58 ● | 32 ● |  |  |  |  |
| scanner leak11-avx2 scan | 349,300 | 64 ● | 65 ● | 352 ○ | 222 ● | 178 ● | 157 ● | 351 ● | 53 ● | 23 ● |  |  |  |  |
| scanner leak12-avx2 scan | 343,500 | 56 | 45 | 262† | 153† | 234† | 106† | 213† | 54 | 20 |  |  |  |  |
| uniform gcc-O2 decode | 38,930 | 2.2 | 2.5 | 6.9 | 2.7 | 1.6 | 0.91 | 24† | 0.71 | 0.063 | 2.9 | 1.6 | 2.1 |  |
| uniform gcc-O2 lift | 34,550 | 1.5 | 2.5 | 5.1 | 1.8 | 2.2 | 0.89 | 6† | 0.79 | 0.89 | 3.8 | 7.8 | 1.8 |  |
| uniform gcc-O2 inverse | 28,030 | 1.6 | 19 ● | 2.9 | 1.7 | 1.5 | 0.57 | 3.6† | 0.52 | 0.05 | 1.4 | 1.2 | 1.1 |  |
| uniform gcc-O2 equal | 1,340 | 0.037 | 0.13 | 0.13 | 0.13 | 0.14 | 0.27 | 0.45 | 0.28 | 0.13 | 0.27 | 0.033 | 0.048 |  |
| d87 D87-avx512 decode | 1,766 | 0.15 | 0.53 | 0.26 | 0.2 | 0.18 |  |  | 0.52 | 0.2 |  |  |  |  |
| d87 D87-avx512 key | 24,960 | 1.8 | 2.1 | 1.9 | 1.2 | 1.3 |  |  | 2.3 ○ | 0.97 |  |  |  |  |
| d87 D87-avx512 sample | 460,300 | 82 | 19 | 156† | 261† | 44 |  |  | 1387† | 37† |  |  |  |  |
| d87 D87-avx512 addr | 1,063,000 | 790† | 216† | – | 2973† | 2918† |  |  | 2445† | 102 |  |  |  |  |
| d87 D87-avx512 enc | 291,000 | 38 | 61 | 59† | 65† | 36 |  |  | 48† | 18 |  |  |  |  |
| check-field gcc-avx512 load | 80,790 | 55† | 23† | 25† | 17 | 20† |  |  | 7.7 | 17† |  |  |  |  |
| many-key clang-avx512 addr | 4,887 | 0.93 | 0.75 | 1.1 | 1 | 0.81 ● |  |  | 0.52 | 0.48 |  |  |  |  |
| many-key clang-avx512 fill | 4,824 | 29† | 0.48 ○ | 0.55 | 0.65 | 0.54 |  |  | 0.45 | 0.41 |  |  |  |  |
| many-key clang-avx512 enc | 19,440 | 23† | 1.7 | 2 | 1.3 | 1.2 |  |  | 1.1 | 0.8 |  |  |  |  |
| d87 D87-avx512 dec | 1,136,000 | 4413† | – | – | 3209† | 626† |  |  | 1916† | 76 |  |  |  |  |
| check-field gcc-avx512 star | 242,500 | 66 | 29 | 81† | 43 | 228† |  |  | 69† | 9.5 |  |  |  |  |
| many-key clang-avx512 dec | 34,510 | 8.7 | 3.3 | 4.8 | 2.7 | 16† |  |  | 3.3 | 2.1 |  |  |  |  |
| many-key clang-avx512 dec-four | 126,600 | 23 | 9 | 17 | 14 | 50† |  |  | 23 | 6 ● |  |  |  |  |
| diversified gcc-avx512 narrow | 1,823 | 0.13 | 0.18 | 0.13 | 0.17 | 0.12 |  |  | 0.51 | 0.13 |  |  |  |  |
| diversified gcc-avx512 wide | 15,570 | 1.2 | 0.53 | 0.56 | 0.68 | 0.73 |  |  | 2.8 | 0.89 |  |  |  |  |
| diversified gcc-avx512 decode | 1,304 | 0.18 | 0.18 | 0.32 | 0.29 | 0.29 |  |  | 0.4 | 0.2 |  |  |  |  |
| diversified gcc-avx512 key | 11,170 | 0.77 | 0.56 | 0.68 | 0.85 | 0.62 |  |  | 2 | 1 |  |  |  |  |
| diversified gcc-avx512 addr | 85,560 | 13 | 7.5 | 8.8 | 7.5 | 12 |  |  | 17 | 4.8 |  |  |  |  |
| diversified gcc-avx512 seal | 132,200 | 19 | 11 | 25 | 16 | 33† |  |  | 32 | 10 |  |  |  |  |
| diversified gcc-avx512 open | 184,400 | 25 | 15 | 28 | 18 | 41† |  |  | 41 | 12 |  |  |  |  |
| diversified gcc-avx512 shared | 243,300 | 37 | 22 | 39 | 22 | 155† |  |  | 52 | 23 |  |  |  |  |
| diversified gcc-avx512 shared-owner | 249,100 | 38 | 24 | 43 | 24 | 121† |  |  | 55 | 26 |  |  |  |  |
| rust padding-avx512 pad | 45,520 | 2.5 | 2.1 | 2.1 | 1.2 | 1.1 |  |  | 0.87 | 1.7 |  |  |  |  |
| rust padding-avx512 unpad | 31,830 | 3.4 | 3.6 ● | 2.4 | 1.6 | 1.7 |  |  | 0.81 | 0.8 |  |  |  |  |
| rust MK-avx512 addr | 3,536 | 1.6 | 0.96 | 3.1 | 1.2 | 1.5 |  |  | 3 | 2 |  |  |  |  |
| rust MK-avx512 dec | 60,450 | 16 | 9.1 | 14 | 8.8 | 20† |  |  | 13 | 6.6 |  |  |  |  |
| rust MKs-avx512 dec | 98,630 | 20 | 24 ● | 24 | 13 | 20 |  |  | 16 ● | 9.2 ● |  |  |  |  |
| rust KS-avx512 addr | 1,264 | 0.81 | 0.67 | 1.4 | 0.63 | 0.92 |  |  | 1.3 | 1.1 |  |  |  |  |
| rust KS-avx512 dec | 329,000 | 34 | 29 | 45† | 68† | 39 |  |  | 25 | 15 |  |  |  |  |
| rust L34-avx512 chi | 32,170 | 6.5 | 2.8 | 4.6 | 1.9 | 3.5 |  |  | 1.3 | 1 |  |  |  |  |
| rust L34-avx512 key | 44,560 | 3.8 | 1.8 | 2.2 | 2.2 | 2.1 |  |  | 1.8 | 1.4 |  |  |  |  |
| rust L34-avx512 dec | 147,200 | 15 | 8.3 | 16 | 34† | 12 |  |  | 10 | 5.8 |  |  |  |  |
| rust L35-avx512 dec | 172,800 | 19 | 10 | 42† | 234† | 14 |  |  | 11 | 6.6 |  |  |  |  |
| rust node-avx512 dec | 138,200 | 13 | 16 | 21 | 15 | 14 |  |  | 8.4 | 5.9 |  |  |  |  |
| light clang-avx512 staged | 113,700 | 30 | 37† | 40† | 22 | 35† |  |  | 9.2 | 5.3 |  |  |  |  |
| d87 D87-avx2 decode | 3,679 |  |  |  |  |  | 0.29 | 1.3 |  |  |  |  |  |  |
| d87 D87-avx2 key | 39,720 |  |  |  |  |  | 1.5 | 2.1 |  |  |  |  |  |  |
| d87 D87-avx2 sample | 409,200 |  |  |  |  |  | 74† | 357† |  |  |  |  |  |  |
| d87 D87-avx2 addr | 1,540,000 |  |  |  |  |  | 419† | – |  |  |  |  |  |  |
| d87 D87-avx2 enc | 473,500 |  |  |  |  |  | 43 | 159† |  |  |  |  |  |  |
| check-field gcc-avx2 load | 63,060 |  |  |  |  |  | 20† | 26† |  |  |  |  |  |  |
| many-key clang-avx2 addr | 7,616 |  |  |  |  |  | 0.68 | 1.5 |  |  |  |  |  |  |
| many-key clang-avx2 fill | 6,612 |  |  |  |  |  | 0.6 | 1.1 |  |  |  |  |  |  |
| many-key clang-avx2 enc | 28,500 |  |  |  |  |  | 1.1 | 9.9† |  |  |  |  |  |  |
| d87 D87-avx2 dec | 1,692,000 |  |  |  |  |  | 4292† | 1800† |  |  |  |  |  |  |
| check-field gcc-avx2 star | 426,900 |  |  |  |  |  | 48 | 115† |  |  |  |  |  |  |
| many-key clang-avx2 dec | 42,510 |  |  |  |  |  | 11† | 23† |  |  |  |  |  |  |
| many-key clang-avx2 dec-four | 188,500 |  |  |  |  |  | 19 | 74† |  |  |  |  |  |  |
| diversified gcc-avx2 narrow | 3,883 |  |  |  |  |  | 0.4 | 0.36 |  |  |  |  |  |  |
| diversified gcc-avx2 wide | 63,960 |  |  |  |  |  | 4.6 | 6.3 |  |  |  |  |  |  |
| diversified gcc-avx2 decode | 1,226 |  |  |  |  |  | 0.29 | 0.45 |  |  |  |  |  |  |
| diversified gcc-avx2 key | 30,870 |  |  |  |  |  | 0.49 | 0.65 |  |  |  |  |  |  |
| diversified gcc-avx2 addr | 248,000 |  |  |  |  |  | 52 | 48† |  |  |  |  |  |  |
| diversified gcc-avx2 seal | 339,800 |  |  |  |  |  | 128† | 80† |  |  |  |  |  |  |
| diversified gcc-avx2 open | 494,500 |  |  |  |  |  | 102 | 115† |  |  |  |  |  |  |
| diversified gcc-avx2 shared | 524,000 |  |  |  |  |  | 126† | 300† |  |  |  |  |  |  |
| diversified gcc-avx2 shared-owner | 535,100 |  |  |  |  |  | 105 | 278† |  |  |  |  |  |  |
| rust padding-avx2 pad | 48,200 |  |  |  |  |  | 0.99 | 1.1 |  |  |  |  |  |  |
| rust padding-avx2 unpad | 39,810 |  |  |  |  |  | 0.67 | 0.85 |  |  |  |  |  |  |
| rust MK-avx2 addr | 2,957 |  |  |  |  |  | 4.1 | 4.8† |  |  |  |  |  |  |
| rust MK-avx2 dec | 93,930 |  |  |  |  |  | 92† | 63† |  |  |  |  |  |  |
| rust MKs-avx2 dec | 133,700 |  |  |  |  |  | 75† | 125† |  |  |  |  |  |  |
| rust KS-avx2 addr | 1,579 |  |  |  |  |  | 2.4 | 4 |  |  |  |  |  |  |
| rust KS-avx2 dec | 326,600 |  |  |  |  |  | 82† | 143† |  |  |  |  |  |  |
| rust L34-avx2 chi | 39,690 |  |  |  |  |  | 3.7 | 5.3 |  |  |  |  |  |  |
| rust L34-avx2 key | 60,160 |  |  |  |  |  | 2.4 | 3.9 |  |  |  |  |  |  |
| rust L34-avx2 dec | 204,600 |  |  |  |  |  | 9.2 | 15 |  |  |  |  |  |  |
| rust L35-avx2 dec | 247,300 |  |  |  |  |  | 16 | 19 |  |  |  |  |  |  |
| rust node-avx2 dec | 206,400 |  |  |  |  |  | 9.8 | 17 |  |  |  |  |  |  |
| light clang-avx2 staged | 201,700 |  |  |  |  |  | 217† | 20 |  |  |  |  |  |  |
| scanner clang-neon scan | 512,000 |  |  |  |  |  |  |  |  |  | 201† | 125† | 491† |  |
| scanner leak10-neon scan | 506,700 |  |  |  |  |  |  |  |  |  | 214 ● | 178 ● | 589† |  |
| scanner leak11-neon scan | 510,700 |  |  |  |  |  |  |  |  |  | 373 ● | 185 ● | 691† |  |
| scanner leak12-neon scan | 511,300 |  |  |  |  |  |  |  |  |  | 275† | 205† | 731† |  |
| diversified gcc-neon narrow | 20,060 |  |  |  |  |  |  |  |  |  | 0.55 | 1.2 | 1.7 |  |
| diversified gcc-neon wide | 260,200 |  |  |  |  |  |  |  |  |  | 14 | 72† | 246† |  |
| diversified gcc-neon decode | 1,577 |  |  |  |  |  |  |  |  |  | 0.23 | 0.25 | 0.66 |  |
| diversified gcc-neon key | 69,210 |  |  |  |  |  |  |  |  |  | 0.8 | 8.6 | 49† |  |
| diversified gcc-neon addr | 612,800 |  |  |  |  |  |  |  |  |  | 68† | 324† | 816† |  |
| diversified gcc-neon seal | 815,900 |  |  |  |  |  |  |  |  |  | 1179† | 717† | 879† |  |
| diversified gcc-neon open | 1,262,000 |  |  |  |  |  |  |  |  |  | 297† | 513† | 1422† |  |
| diversified gcc-neon shared | 1,421,000 |  |  |  |  |  |  |  |  |  | 368† | 1272† | 1635† |  |
| diversified gcc-neon shared-owner | 1,430,000 |  |  |  |  |  |  |  |  |  | 351† | 1279† | 1424† |  |
| diversified clang-neon decode | 1,416 |  |  |  |  |  |  |  |  |  | 0.2 | 0.31 | 0.4 |  |
| diversified clang-neon open | 1,107,000 |  |  |  |  |  |  |  |  |  | 410† | 928† | 1305† |  |
| light clang-neon staged | 136,000 |  |  |  |  |  |  |  |  |  | 30 | 24 | 20 | 4.8 |
| scanner clang-sha3 scan | 518,900 |  |  |  |  |  |  |  |  |  |  | 136 | 517† |  |
| uniform clang-O2 decode | 30,180 |  |  |  |  |  |  |  |  |  |  |  |  | 1.6 |
| uniform clang-O2 lift | 26,430 |  |  |  |  |  |  |  |  |  |  |  |  | 1.8 |
| uniform clang-O2 inverse | 22,260 |  |  |  |  |  |  |  |  |  |  |  |  | 1.7 |
| uniform clang-O2 equal | 897 |  |  |  |  |  |  |  |  |  |  |  |  | 1.3 |
| scanner clang-noasm scan | 360,200 |  |  |  |  |  |  |  |  |  |  |  |  | 14 |

● a difference that recurs in fresh processes; ○ flagged, not settled; \* single inputs not compared; † no limit for late calls; s measured beside an active sibling thread; – nothing claimed.
