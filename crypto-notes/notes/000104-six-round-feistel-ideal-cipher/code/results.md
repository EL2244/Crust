# Results

The output of reproduce.sh. README.md explains the names and the columns.

## The five examples of the paper

| attack | target | runs | outcome | queries | entries | cipher queries | runs with (Meet) / with (Xor) / with a completed wraparound chain of length 4 / most chains solved at once |
|---|---|---|---|---|---|---|---|
| ex:five5 | real | 16 | pass 16; sum is 0 in 16 | 18 | 0 | 0 | 0/0/0/0 |
| ex:five5 | five1 | 16 | abort (Independence) (before the final evaluation) 16; sum is 0 in 0 | 12 | 9 | 0 | 0/0/0/2 |
| ex:five | sim | 16 | pass 16; sum is 0 in 0 | 22 | 22 | 16 | 0/0/0/2 |
| ex:three | six08 | 16 | abort at step 9 (before the final evaluation) 16 | 10 | 21 | 170 | 0/0/0/0 |
| ex:three | sim | 16 | pass 16 | 44 | 44 | 219 | 0/16/0/4 |
| ex:four | six08 | 16 | abort at step 9 (before the final evaluation) 16 | 14 | 32 | 912 | 0/0/0/0 |
| ex:four | sim | 16 | pass 16 | 75 | 75 | 8514 | 0/16/0/6 |
| ex:many, m = 3 | six08 | 24 | abort at step 9 (before the final evaluation) 1, pass 23 | 46 | 37 | 2177 | 0/0/0/0 |
| ex:many, m = 4 | six08 | 24 | abort at step 9 (before the final evaluation) 5, pass 19 | 79 | 63 | 22211 | 0/0/0/0 |
| ex:many, m = 3 | sim+fast+cross | 48 | pass 48 | 46 | 46 | 9 | 0/16/0/6 |
| ex:many, m = 4 | sim+fast+cross | 48 | pass 48 | 79 | 79 | 16 | 0/15/0/6 |
| ex:many, m = 5 | sim+fast+cross | 48 | pass 48 | 121 | 121 | 25 | 0/16/0/8 |
| ex:many, m = 6 | sim+fast+cross | 48 | pass 48 | 172 | 172 | 36 | 0/15/0/12 |
| ex:many, m = 7 | sim+fast+cross | 48 | pass 48 | 232 | 232 | 49 | 0/14/0/10 |
| ex:many, m = 8 | sim+fast+cross | 48 | pass 48 | 301 | 301 | 64 | 0/16/0/12 |
| ex:xor | sim-xor | 16 | abort (Independence) (before the final evaluation) 16 | 16 | 40 | 45 | 0/0/0/6 |
| ex:xor | sim-distinct | 16 | abort (Independence) (before the final evaluation) 16 | 16 | 40 | 27 | 0/0/0/6 |
| ex:xor | sim | 16 | pass 16 | 46 | 46 | 947 | 0/16/0/2 |
| ex:meet | sim-meet | 16 | abort (Independence) (before the final evaluation) 16 | 17 | 61 | 710 | 0/0/0/8 |
| ex:meet | sim | 8 | pass 8 | 117 | 117 | 121968 | 8/0/0/4 |

## Example 12.2: the chain that waits

The two chains in the trace of ex:three with sim, and the order in which they are set aside.

    chain C0: c+s1+v1+v3+v6 | v2+v5 | c+s1+v1+v3 | v2 | v3 | b3 | s3+v3+v4 | b3+v9
    chain C1: c+s1+v1+v3+v7 | a2+a1+v2+v5 | c+s1+v1+v3 | a2+a1+v2 | s1+v1 | bbar | s1+v0+v1 | bbar+v8
    independent sides: ciphertext of C0, ciphertext of C1
    3: Z2 = C0, ciphertext; variables that occur in no other remaining vector: v4, v9
    independent sides: plaintext of C1, ciphertext of C1
    3: Z1 = C1, plaintext; variables that occur in no other remaining vector: v3, v2

The chain that waits is C0, with x5 = b3.

## Each kind of check is needed

| attack | target | runs | outcome | queries | entries | cipher queries | runs with (Meet) / with (Xor) / with a completed wraparound chain of length 4 / most chains solved at once |
|---|---|---|---|---|---|---|---|
| omitted:first | sim-first | 16 | abort (Collision) (before the final evaluation) 16 | 14 | 29 | 30 | 11/0/0/4 |
| omitted:first | sim | 16 | pass 16 | 81 | 81 | 26770 | 0/0/0/2 |
| omitted:561 | sim-561 | 16 | abort (Admissibility) (before the final evaluation) 16 | 17 | 24 | 128 | 0/0/16/0 |
| mirror:omitted:561 | sim-612 | 16 | abort (Admissibility) (before the final evaluation) 16 | 17 | 24 | 128 | 0/0/16/0 |
| omitted:561 | sim | 16 | pass 16 | 46 | 46 | 947 | 0/0/0/3 |

## The five-round attack, in other rounds and other orders

| attack | target | runs | outcome | queries | entries | cipher queries | runs with (Meet) / with (Xor) / with a completed wraparound chain of length 4 / most chains solved at once |
|---|---|---|---|---|---|---|---|
| five-round attack, r = 5 | real | 64 | pass 64; sum is 0 in 64 | 18 | 0 | 0 | 0/0/0/0 |
| five-round attack, r = 5 | five1 | 64 | abort (Independence) (before the final evaluation) 64; sum is 0 in 0 | 12 | 9 | 0 | 0/0/0/2 |
| five-round attack, r = 5 | five2 | 64 | abort (Independence) (before the final evaluation) 64; sum is 0 in 0 | 10 | 14 | 0 | 0/0/0/4 |
| five-round attack, r = 5 | five1+audit | 64 | abort (Independence) (before the final evaluation) 64; sum is 0 in 0 | 12 | 9 | 0 | 0/0/0/2 |
| five-round attack, r = 5 | five2+audit | 64 | abort (Independence) (before the final evaluation) 64; sum is 0 in 0 | 10 | 14 | 0 | 0/0/0/4 |
| five-round attack, r = 5, random orders | five1 | 50 | abort (Independence) (before the final evaluation) 50; sum is 0 in 0 | 18 | 17 | 6 | 0/0/0/2 |
| five-round attack, r = 5, random orders | five2 | 50 | abort (Independence) (before the final evaluation) 50; sum is 0 in 0 | 18 | 17 | 3 | 0/0/0/4 |
| the same in rounds 1-5, towards the plaintext, random orders | sim | 100 | pass 100; sum is 0 in 0 | 22 | 22 | 16 | 0/0/0/2 |
| the same in rounds 2-6, towards the ciphertext, random orders | sim | 100 | pass 100; sum is 0 in 0 | 22 | 22 | 16 | 0/0/0/2 |
| the same in rounds 1-5, part 1, random orders | sim | 100 | pass 100; sum is 0 in 100 | 22 | 22 | 16 | 0/0/0/2 |
| the same in rounds 1-5, part 2, random orders | sim | 100 | pass 100; sum is 0 in 0 | 22 | 22 | 16 | 13/0/0/3 |
| the same in rounds 2-6, part 0, random orders | sim | 100 | pass 100; sum is 0 in 100 | 22 | 22 | 16 | 0/0/0/2 |
| the same in rounds 2-6, part 1, random orders | sim | 100 | pass 100; sum is 0 in 0 | 22 | 22 | 16 | 0/0/0/2 |
| the same in rounds 2-6, part 2, random orders | sim | 100 | pass 100; sum is 0 in 100 | 22 | 22 | 16 | 13/0/0/3 |
| the same in rounds 1-5, part 2, random orders | sim+audit | 10 | pass 10; sum is 0 in 0 | 22 | 22 | 16 | 0/0/0/2 |
| the same, r = 7, rounds 1-5, random orders | sim+fast | 10 | pass 10; sum is 0 in 0 | 26 | 22 | 4 | 0/0/0/2 |
| the same, r = 7, rounds 3-7, random orders | sim+fast | 10 | pass 10; sum is 0 in 10 | 48 | 40 | 8 | 0/0/0/2 |
| the same, r = 8, rounds 1-5, random orders | sim+fast | 10 | pass 10; sum is 0 in 0 | 30 | 22 | 4 | 0/0/0/2 |
| the same, r = 8, rounds 4-8, random orders | sim+fast | 10 | pass 10; sum is 0 in 10 | 112 | 82 | 16 | 0/0/0/2 |
| the same, r = 9, rounds 1-5, random orders | sim+fast | 10 | pass 10; sum is 0 in 0 | 34 | 22 | 4 | 0/0/0/2 |
| the same, r = 9, rounds 5-9, random orders | sim+fast | 10 | pass 10; sum is 0 in 10 | 130 | 86 | 16 | 0/0/0/1 |
| the same, r = 10, rounds 1-5, random orders | sim+fast | 10 | pass 10; sum is 0 in 0 | 38 | 22 | 4 | 0/0/0/2 |
| the same, r = 10, rounds 6-10, random orders | sim+fast | 10 | pass 10; sum is 0 in 10 | 146 | 88 | 16 | 0/0/0/1 |

## An attack on the 2008 simulator, in every order

| attack | target | runs | outcome | queries | entries | cipher queries | runs with (Meet) / with (Xor) / with a completed wraparound chain of length 4 / most chains solved at once |
|---|---|---|---|---|---|---|---|
| one honest evaluation | six08-skip | 64 | abort at step 9 (before the final evaluation) 64 | 5 | 6 | 2 | 0/0/0/0 |
| one honest evaluation | six08 | 64 | pass 64 | 7 | 6 | 2 | 0/0/0/0 |
| three chains, all 20 orders | six08 | 320 | abort at step 9 (before the final evaluation) 320 | 10 | 21 | 185 | 0/0/0/0 |
| three chains, all 20 orders | six08+swap | 320 | abort at step 9 (before the final evaluation) 320 | 10 | 21 | 162 | 0/0/0/0 |
| three chains, all 20 orders | six08+both | 320 | abort at step 9 (before the final evaluation) 320 | 10 | 21 | 185 | 0/0/0/0 |
| three chains, mirror image, all 20 orders | six08 | 320 | abort at step 9 (before the final evaluation) 320 | 10 | 21 | 185 | 0/0/0/0 |
| three chains, all 20 orders | sim | 320 | pass 320 | 44 | 44 | 219 | 0/320/0/4 |
| three chains, mirror image, all 20 orders | sim | 320 | pass 320 | 44 | 44 | 219 | 0/320/0/4 |
| three chains | sim+audit | 8 | pass 8 | 44 | 44 | 219 | 0/8/0/4 |
| three chains, r = 7, random orders | sim | 8 | pass 8 | 53 | 44 | 219 | 0/8/0/4 |
| three chains, r = 8, random orders | sim | 8 | pass 8 | 62 | 44 | 219 | 0/8/0/4 |
| three chains, r = 9, random orders | sim | 8 | pass 8 | 71 | 44 | 219 | 0/8/0/4 |
| three chains, r = 10, random orders | sim | 8 | pass 8 | 80 | 44 | 219 | 0/8/0/4 |

## Seurin's attack on the ten-round simulator of 2009, and versions for fewer rounds

| attack | target | runs | outcome | queries | entries | cipher queries | runs with (Meet) / with (Xor) / with a completed wraparound chain of length 4 / most chains solved at once |
|---|---|---|---|---|---|---|---|
| ten-round attack | ten09 | 64 | overwrite (before the final evaluation) 20, overwrite, inconsistent with the cipher (before the final evaluation) 44 | 41 | 100 | 129 | 0/0/0/0 |
| ten-round attack | sim | 16 | pass 16 | 107 | 59 | 4700 | 16/16/0/2 |
| ten-round attack, mirror image | ten09 | 16 | overwrite (before the final evaluation) 4, overwrite, inconsistent with the cipher (before the final evaluation) 12 | 41 | 100 | 147 | 0/0/0/0 |
| ten-round attack, mirror image | sim+fast | 16 | pass 16 | 323 | 186 | 36 | 0/0/0/2 |
| ten-round attack, random orders | sim+fast | 8 | pass 8 | 107 | 59 | 12 | 8/4/0/2 |
| ports to r = 6: all m, d, mirror images, random orders | sim+fast | 80 | pass 80 | 83 | 83 | 16 | 2/7/0/2 |
| ports to r = 7: all m, d, mirror images, random orders | sim+fast | 8 | pass 8 | 151 | 128 | 25 | 2/2/0/3 |
| ports to r = 8: all m, d, mirror images, random orders | sim+fast | 8 | pass 8 | 178 | 133 | 25 | 0/0/0/2 |
| ports to r = 9: all m, d, mirror images, random orders | sim+fast | 8 | pass 8 | 203 | 135 | 25 | 0/0/0/2 |
| port to r = 6, m = 5, d = 6 | six08 | 16 | pass 16 | 59 | 47 | 6395 | 0/0/0/0 |
| port to r = 6, m = 5, d = 6 | sim | 16 | pass 16 | 59 | 59 | 4700 | 0/16/0/2 |
| port to r = 6, m = 5, d = 7 | six08 | 16 | pass 16 | 59 | 47 | 6372 | 0/0/0/0 |
| port to r = 6, m = 5, d = 7 | sim | 16 | pass 16 | 59 | 59 | 4700 | 16/16/0/2 |
| port to r = 6, m = 5, d = 5 | six08 | 16 | pass 16 | 59 | 47 | 6382 | 0/0/0/0 |
| port to r = 6, m = 5, d = 5 | sim | 16 | pass 16 | 59 | 59 | 4700 | 0/0/0/2 |
| port to r = 6, m = 3, d = 6 | six08 | 16 | pass 16 | 22 | 18 | 118 | 0/0/0/0 |
| port to r = 6, m = 3, d = 6 | sim | 16 | pass 16 | 22 | 22 | 16 | 0/0/0/2 |
| port to r = 6, m = 3, d = 5 | six08 | 16 | pass 16 | 22 | 18 | 118 | 0/0/0/0 |
| port to r = 6, m = 3, d = 5 | sim | 16 | pass 16 | 22 | 22 | 16 | 0/0/0/2 |

## Situations that the extra procedures of the 2008 simulator guard against

| attack | target | runs | outcome | queries | entries | cipher queries | runs with (Meet) / with (Xor) / with a completed wraparound chain of length 4 / most chains solved at once |
|---|---|---|---|---|---|---|---|
| configuration for virtual | six08-virtual | 64 | pass 64 | 40 | 32 | 1079 | 0/0/0/0 |
| configuration for virtual | six08 | 64 | pass 64 | 40 | 32 | 1064 | 0/0/0/0 |
| configuration for virtual | six08+both | 64 | pass 64 | 40 | 32 | 1064 | 0/0/0/0 |
| configuration for virtual, random orders | sim | 40 | pass 40 | 40 | 40 | 348 | 0/0/0/2 |
| configuration for virtual, mirror image, random orders | sim+fast | 40 | pass 40 | 40 | 40 | 8 | 0/0/0/2 |
| configuration for xor1 | six08-xor1 | 64 | abort at step 9 (before the final evaluation) 64 | 9 | 17 | 49 | 0/0/0/0 |
| configuration for xor1 | six08 | 64 | pass 64 | 22 | 18 | 141 | 0/0/0/0 |
| configuration for xor1 | six08+both | 64 | pass 64 | 22 | 18 | 141 | 0/0/0/0 |
| configuration for xor1, random orders | sim | 40 | pass 40 | 22 | 22 | 16 | 31/2/0/3 |
| configuration for xor1, mirror image, random orders | sim+fast | 40 | pass 40 | 22 | 22 | 4 | 31/2/0/3 |
| configuration for xor2 | six08-xor2 | 64 | abort at step 9 (before the final evaluation) 64 | 13 | 14 | 17 | 0/0/0/0 |
| configuration for xor2 | six08 | 64 | pass 64 | 40 | 32 | 1074 | 0/0/0/0 |
| configuration for xor2 | six08+both | 64 | pass 64 | 40 | 32 | 1073 | 0/0/0/0 |
| configuration for xor2, random orders | sim | 40 | pass 40 | 40 | 40 | 348 | 0/0/0/2 |
| configuration for xor2, mirror image, random orders | sim+fast | 40 | pass 40 | 40 | 40 | 8 | 0/0/0/2 |
| configuration for xor3 | six08-xor3 | 64 | pass 64 | 40 | 32 | 1072 | 0/0/0/0 |
| configuration for xor3 | six08 | 64 | pass 64 | 40 | 32 | 1071 | 0/0/0/0 |
| configuration for xor3 | six08+both | 64 | pass 64 | 40 | 32 | 1071 | 0/0/0/0 |
| configuration for xor3, random orders | sim | 40 | pass 40 | 40 | 40 | 348 | 0/0/0/2 |
| configuration for xor3, mirror image, random orders | sim+fast | 40 | pass 40 | 40 | 40 | 8 | 0/0/0/2 |
| encryption, F1, F2, F6, F5, all 10 orders | six12 | 160 | inconsistent with the cipher 24, overwrite, inconsistent with the cipher 136 | 9 | 10 | 1 | 0/0/0/0 |
| encryption, F1, F2, F6, F5, all 10 orders | sim | 160 | pass 160 | 7 | 7 | 1 | 0/0/0/0 |

## Many chains through the cipher, with related words

| attack | target | runs | outcome | queries | entries | cipher queries | runs with (Meet) / with (Xor) / with a completed wraparound chain of length 4 / most chains solved at once |
|---|---|---|---|---|---|---|---|
| family, r = 6, 3 chains, shape 0, early 0 | six08 | 40 | abort at step 9 (before the final evaluation) 15, pass 25 | 46 | 37 | 2168 | 0/0/0/0 |
| family, r = 6, 3 chains, shape 0, early 2 | six08 | 40 | abort at step 9 (before the final evaluation) 20, pass 20 | 46 | 37 | 2177 | 0/0/0/0 |
| family, r = 6, 3 chains, shape 1, early 0 | six08 | 40 | abort at step 9 (before the final evaluation) 10, pass 30 | 50 | 41 | 3711 | 0/0/0/0 |
| family, r = 6, 3 chains, shape 1, early 2 | six08 | 40 | abort at step 9 (before the final evaluation) 6, pass 34 | 49 | 40 | 3772 | 0/0/0/0 |
| family, r = 6, 3 chains, shape 3, early 0 | six08 | 40 | abort at step 9 (before the final evaluation) 8, pass 32 | 50 | 41 | 4276 | 0/0/0/0 |
| family, r = 6, 3 chains, shape 3, early 2 | six08 | 40 | abort at step 9 (before the final evaluation) 5, pass 35 | 60 | 48 | 6546 | 0/0/0/0 |
| family, r = 6, 3 chains, shape 5, early 0 | six08 | 40 | abort at step 9 (before the final evaluation) 5, pass 35 | 46 | 37 | 2146 | 0/0/0/0 |
| family, r = 6, 3 chains, shape 5, early 2 | six08 | 40 | abort at step 9 (before the final evaluation) 8, pass 32 | 46 | 37 | 2190 | 0/0/0/0 |
| family, r = 6, 6 chains, shape 7, early 0 | sim-123+fast | 300 | abort (Admissibility) 11, pass 289 | 118 | 132 | 27 | 38/6/96/6 |
| family, r = 6, 6 chains, shape 7, early 2 | sim-123+fast | 300 | abort (Admissibility) 9, pass 291 | 118 | 135 | 26 | 58/12/96/6 |
| family, r = 6, 6 chains, shape 7, early 0 | sim-234+fast | 300 | abort (Independence) 1, pass 299 | 118 | 130 | 26 | 37/7/0/8 |
| family, r = 6, 6 chains, shape 7, early 2 | sim-234+fast | 300 | pass 300 | 118 | 130 | 26 | 58/13/0/4 |
| family, r = 6, 6 chains, shape 7, early 0 | sim-345+fast | 300 | abort (Independence) 4, pass 296 | 118 | 124 | 25 | 37/7/0/4 |
| family, r = 6, 6 chains, shape 7, early 2 | sim-345+fast | 300 | pass 300 | 118 | 134 | 27 | 58/13/0/6 |
| family, r = 6, 6 chains, shape 7, early 0 | sim-456+fast | 300 | abort (Admissibility) 6, pass 294 | 118 | 138 | 28 | 39/7/88/8 |
| family, r = 6, 6 chains, shape 7, early 2 | sim-456+fast | 300 | abort (Admissibility) 5, pass 295 | 118 | 131 | 26 | 59/13/115/6 |
| family, r = 6, 6 chains, shape 7, early 0 | sim-561+fast | 300 | abort (Admissibility) 25, pass 275 | 118 | 140 | 29 | 35/7/215/11 |
| family, r = 6, 6 chains, shape 7, early 2 | sim-561+fast | 300 | abort (Admissibility) 25, pass 275 | 118 | 138 | 28 | 58/15/222/6 |
| family, r = 6, 6 chains, shape 7, early 0 | sim-612+fast | 300 | abort (Admissibility) 27, pass 273 | 118 | 140 | 29 | 37/5/221/6 |
| family, r = 6, 6 chains, shape 7, early 2 | sim-612+fast | 300 | abort (Admissibility) 35, pass 265 | 118 | 138 | 28 | 55/12/206/7 |
| family, r = 6, 6 chains, shape 7, early 0 | sim-first+fast | 300 | abort (Collision) 2, pass 298 | 118 | 140 | 29 | 36/6/108/12 |
| family, r = 6, 6 chains, shape 7, early 2 | sim-first+fast | 300 | abort (Collision) 1, pass 299 | 118 | 138 | 28 | 58/13/126/10 |
| family, r = 6, 4 chains, shape 0, early 0 | sim+fast | 200 | pass 200 | 79 | 79 | 16 | 38/69/0/12 |
| family, r = 6, 4 chains, shape 0, early 2 | sim+fast | 200 | pass 200 | 80 | 80 | 16 | 85/115/0/12 |
| family, r = 6, 4 chains, shape 1, early 0 | sim+fast | 200 | pass 200 | 84 | 280 | 62 | 130/105/0/14 |
| family, r = 6, 4 chains, shape 1, early 2 | sim+fast | 200 | pass 200 | 85 | 280 | 62 | 164/142/0/14 |
| family, r = 6, 4 chains, shape 2, early 0 | sim+fast | 200 | pass 200 | 91 | 150 | 32 | 121/42/0/11 |
| family, r = 6, 4 chains, shape 2, early 2 | sim+fast | 200 | pass 200 | 110 | 193 | 42 | 139/40/0/12 |
| family, r = 6, 4 chains, shape 3, early 0 | sim+fast | 200 | pass 200 | 95 | 194 | 43 | 109/85/0/12 |
| family, r = 6, 4 chains, shape 3, early 2 | sim+fast | 200 | pass 200 | 98 | 163 | 34 | 137/132/0/12 |
| family, r = 6, 4 chains, shape 4, early 0 | sim+fast | 200 | pass 200 | 95 | 148 | 32 | 28/25/0/8 |
| family, r = 6, 4 chains, shape 4, early 2 | sim+fast | 200 | pass 200 | 84 | 112 | 23 | 27/49/0/8 |
| family, r = 6, 4 chains, shape 5, early 0 | sim+fast | 200 | pass 200 | 79 | 79 | 16 | 22/0/0/8 |
| family, r = 6, 4 chains, shape 5, early 2 | sim+fast | 200 | pass 200 | 79 | 79 | 16 | 47/126/0/12 |
| family, r = 6, 4 chains, shape 6, early 0 | sim+fast | 200 | pass 200 | 104 | 107 | 22 | 0/0/0/4 |
| family, r = 6, 4 chains, shape 6, early 2 | sim+fast | 200 | pass 200 | 119 | 119 | 24 | 122/0/0/4 |
| family, r = 6, 4 chains, shape 7, early 0 | sim+fast | 200 | pass 200 | 82 | 132 | 28 | 13/1/0/5 |
| family, r = 6, 4 chains, shape 7, early 2 | sim+fast | 200 | pass 200 | 100 | 120 | 24 | 22/4/0/6 |
| family, r = 6, 8 chains, shape 0, early 0 | sim+fast | 40 | pass 40 | 210 | 249 | 56 | 7/14/0/30 |
| family, r = 6, 8 chains, shape 0, early 2 | sim+fast | 40 | pass 40 | 207 | 239 | 54 | 21/24/0/34 |
| family, r = 6, 8 chains, shape 1, early 0 | sim+fast | 40 | pass 40 | 168 | 283 | 62 | 39/22/0/22 |
| family, r = 6, 8 chains, shape 1, early 2 | sim+fast | 40 | pass 40 | 163 | 327 | 73 | 39/34/0/33 |
| family, r = 6, 8 chains, shape 2, early 0 | sim+fast | 40 | pass 40 | 121 | 194 | 41 | 32/14/0/12 |
| family, r = 6, 8 chains, shape 2, early 2 | sim+fast | 40 | pass 40 | 141 | 259 | 55 | 35/18/0/16 |
| family, r = 6, 8 chains, shape 3, early 0 | sim+fast | 40 | pass 40 | 192 | 276 | 61 | 37/28/0/20 |
| family, r = 6, 8 chains, shape 3, early 2 | sim+fast | 40 | pass 40 | 195 | 274 | 61 | 39/36/0/15 |
| family, r = 6, 8 chains, shape 4, early 0 | sim+fast | 40 | pass 40 | 129 | 186 | 38 | 20/11/0/6 |
| family, r = 6, 8 chains, shape 4, early 2 | sim+fast | 40 | pass 40 | 141 | 163 | 33 | 15/11/0/6 |
| family, r = 6, 8 chains, shape 5, early 0 | sim+fast | 40 | pass 40 | 174 | 202 | 44 | 7/0/0/14 |
| family, r = 6, 8 chains, shape 5, early 2 | sim+fast | 40 | pass 40 | 251 | 301 | 64 | 13/28/0/12 |
| family, r = 6, 8 chains, shape 6, early 0 | sim+fast | 40 | pass 40 | 199 | 219 | 45 | 0/0/0/8 |
| family, r = 6, 8 chains, shape 6, early 2 | sim+fast | 40 | pass 40 | 231 | 325 | 70 | 33/0/0/6 |
| family, r = 6, 8 chains, shape 7, early 0 | sim+fast | 40 | pass 40 | 134 | 146 | 30 | 5/1/0/6 |
| family, r = 6, 8 chains, shape 7, early 2 | sim+fast | 40 | pass 40 | 125 | 126 | 23 | 5/1/0/4 |

## Several keys, and random distinguishers

| attack | target | runs | outcome | queries | entries | cipher queries | runs with (Meet) / with (Xor) / with a completed wraparound chain of length 4 / most chains solved at once |
|---|---|---|---|---|---|---|---|
| ex:three, 3 keys | sim+fast | 40 | pass 40 | 153 | 210 | 42 | 13/40/0/4 |
| ex:xor, 3 keys | sim+fast | 40 | pass 40 | 159 | 258 | 50 | 28/33/0/6 |
| ex:meet, 3 keys | sim+fast | 40 | pass 40 | 321 | 347 | 69 | 28/5/0/11 |
| random scripts, r = 6, at most 20 queries, 3 key(s) | sim+fast | 2000 | pass 2000 | 161 | 161 | 29 | 10/0/0/5 |
| random scripts, r = 6, at most 10 queries, 3 key(s) | sim+audit | 100 | pass 100 | 67 | 67 | 3580 | 0/0/0/2 |

## The option +fast does not change the answers

sim: views differ between queried and indexed checks in 0 of 60 runs

## Growth of the table

| script | target | m | queries | entries: cipher, then rounds 1 to 6 | entries | most chains solved at once | cipher queries | tuples of the second kind | outcome |
|---|---|---|---|---|---|---|---|---|---|
| meet | sim | 1 | 4 | [2, 2, 2, 1, 2, 2, 2] | 13 | 1 | 2 | 32 | pass |
| meet | sim | 2 | 8 | [8, 6, 6, 4, 6, 6, 8] | 44 | 2 | 378 | 4032 | pass |
| meet | sim | 3 | 12 | [18, 12, 12, 9, 12, 12, 18] | 93 | 3 | 12033 | 77760 | pass |
| meet | sim+fast | 4 | 16 | [32, 20, 20, 16, 20, 20, 32] | 160 | 4 | 32 | 665600 | pass |
| meet | sim+fast | 5 | 20 | [50, 30, 30, 25, 30, 30, 50] | 245 | 5 | 50 | 3600000 | pass |
| meet | sim+fast | 6 | 24 | [72, 42, 42, 36, 42, 42, 72] | 348 | 6 | 72 | 14478912 | pass |
| meet | sim+fast | 7 | 28 | [98, 56, 56, 49, 56, 56, 98] | 469 | 7 | 98 | 47328512 | pass |
| meet | sim+fast | 8 | 32 | [128, 72, 72, 64, 72, 72, 128] | 608 | 8 | 128 | 132710400 | pass |
| tight | sim+fast | 1 | 4 | [2, 2, 2, 2, 1, 2, 2] | 13 | 1 | 2 | 32 | pass |
| tight | sim+fast | 2 | 8 | [8, 8, 6, 6, 4, 6, 6] | 44 | 2 | 8 | 4032 | pass |
| tight | sim+fast | 3 | 12 | [18, 18, 12, 12, 9, 12, 12] | 93 | 3 | 18 | 77760 | pass |
| tight | sim+fast | 4 | 16 | [32, 32, 20, 20, 16, 20, 20] | 160 | 4 | 32 | 665600 | pass |
| tight | sim+fast | 5 | 20 | [50, 50, 30, 30, 25, 30, 30] | 245 | 5 | 50 | 3600000 | pass |
| tight | sim+fast | 6 | 24 | [72, 72, 42, 42, 36, 42, 42] | 348 | 6 | 72 | 14478912 | pass |
| tight | sim+fast | 7 | 28 | [98, 98, 56, 56, 49, 56, 56] | 469 | 7 | 98 | 47328512 | pass |
| tight | sim+fast | 8 | 32 | [128, 128, 72, 72, 64, 72, 72] | 608 | 8 | 128 | 132710400 | pass |
| crossed | sim+fast | 8 | 25 | [38, 38, 16, 8, 8, 23, 38] | 169 | 30 | 38 | 2140008 | pass |
| crossed | sim+fast | 9 | 28 | [45, 45, 19, 9, 9, 27, 45] | 199 | 36 | 45 | 4191750 | pass |
| crossed | sim+fast | 10 | 31 | [52, 52, 22, 10, 10, 31, 52] | 229 | 42 | 52 | 7452224 | pass |
| crossed | sim+fast | 11 | 34 | [59, 59, 25, 11, 11, 35, 59] | 259 | 48 | 59 | 12322740 | pass |
| crossed | sim+fast | 12 | 37 | [66, 66, 28, 12, 12, 39, 66] | 289 | 54 | 66 | 19262232 | pass |

## Short words, where coincidences happen

| attack | word length | runs | outcome | |
|---|---|---|---|---|
| ex:five | n = 12 | 10000 | {"abort (Admissibility)": 1, "abort (Collision)": 33, "no failure": 9966} | table size other than the most frequent one: 137 |
| ex:five | n = 14 | 10000 | {"abort (Admissibility)": 1, "abort (Collision)": 3, "no failure": 9996} | table size other than the most frequent one: 27 |
| ex:five | n = 16 | 10000 | {"abort (Collision)": 3, "no failure": 9997} | table size other than the most frequent one: 13 |
| ex:five | n = 20 | 10000 | {"no failure": 10000} | table size other than the most frequent one: 1 |
| ex:five | n = 32 | 10000 | {"no failure": 10000} | table size other than the most frequent one: 0 |
