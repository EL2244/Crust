# Timings

All figures are measured, in thousands of core cycles for one input unless a line says cycles, with warm caches and calls back to back. A cell `a / b` gives P-384, then P-521. The programs are those of [code/c](../code/c/); [README.md](README.md) has the commands, and the [note's README](../README.md#cost) a summary by form. Each cell uses the fastest program for its function. The maps start from uniform bytes, RFC 9380 from the output of expand_message_xmd.

## Against RFC 9380 on every core

The column DERIVE holds the fastest of its forms. For affine output, RFC 9380 and the fourth-root map may fold the inversion into the power, which sends rare inputs to the identity.

Projective output:

<!-- table projective -->
| core | backend | DERIVE | fourth-root map | RFC 9380 | RFC 9380 over DERIVE |
| --- | --- | --- | --- | --- | --- |
| Cascade Lake | portable C | 48.2 / 67.5 | 44.5 / 63.0 | 69.2 / 121.0 | 1.44 / 1.79 |
| Ice Lake | portable C | 49.8 / 67.1 | 46.0 / 61.8 | 64.1 / 106.9 | 1.29 / 1.59 |
| Sapphire Rapids | portable C | 39.5 / 61.7 | 36.4 / 57.3 | 51.3 / 97.6 | 1.30 / 1.58 |
| Emerald Rapids | portable C | 39.2 / 61.7 | 36.2 / 57.6 | 51.2 / 97.9 | 1.30 / 1.59 |
| Granite Rapids | portable C | 40.2 / 61.2 | 37.1 / 57.2 | 50.8 / 96.7 | 1.26 / 1.58 |
| Zen 2 | portable C | 46.2 / 73.0 | 42.4 / 68.7 | 72.6 / 130.9 | 1.57 / 1.79 |
| Zen 3 | portable C | 48.7 / 66.5 | 45.7 / 62.9 | 66.8 / 113.6 | 1.37 / 1.71 |
| Zen 4 | portable C | 45.7 / 61.2 | 42.9 / 57.5 | 66.3 / 104.8 | 1.45 / 1.71 |
| Zen 5 | portable C | 38.4 / 50.5 | 36.7 / 46.6 | 53.9 / 82.7 | 1.40 / 1.64 |
| Neoverse N1 | portable C | 89.7 / 186.6 | 91.0 / 194.4 | 159.1 / 368.4 | 1.78 / 1.97 |
| Neoverse V1 | portable C | 41.2 / 62.8 | 38.7 / 60.3 | 60.9 / 102.5 | 1.48 / 1.63 |
| Neoverse V2 | portable C | 39.8 / 59.3 | 37.5 / 56.2 | 56.4 / 91.3 | 1.42 / 1.54 |
| Apple M2 | portable C | 35.2 / 45.9 | 31.4 / 40.7 | 41.0 / 64.9 | 1.16 / 1.42 |
| Apple M4 | portable C | 29.5 / 40.2 | 26.3 / 35.9 | 34.4 / 53.4 | 1.17 / 1.33 |
| Cascade Lake | ADX | 36.7 / 52.4 | 33.2 / 47.8 | 53.9 / 65.2 | 1.47 / 1.24 |
| Ice Lake | ADX | 39.0 / 45.8 | 35.7 / 43.6 | 53.9 / 54.8 | 1.38 / 1.19 |
| Sapphire Rapids | ADX | 35.4 / 47.9 | 33.2 / 44.4 | 50.5 / 57.4 | 1.43 / 1.20 |
| Emerald Rapids | ADX | 35.5 / 47.9 | 33.3 / 44.4 | 50.5 / 60.5 | 1.42 / 1.26 |
| Granite Rapids | ADX | 35.5 / 47.2 | 33.3 / 43.9 | 50.0 / 60.7 | 1.41 / 1.29 |
| Zen 2 | ADX | 42.0 / 58.2 | 39.0 / 58.3 | 67.1 / 69.3 | 1.60 / 1.19 |
| Zen 3 | ADX | 41.6 / 46.7 | 39.5 / 55.2 | 58.0 / 56.9 | 1.39 / 1.22 |
| Zen 4 | ADX | 37.2 / 43.7 | 35.2 / 55.6 | 57.1 / 53.3 | 1.53 / 1.22 |
| Zen 5 | ADX | 28.6 / 42.7 | 26.5 / 40.0 | 47.8 / 53.5 | 1.67 / 1.25 |
| Ice Lake | IFMA lanes | 20.0 / 23.7 | 23.6 / 28.7 | 24.2 / 29.9 | 1.21 / 1.26 |
| Sapphire Rapids | IFMA lanes | 19.5 / 24.8 | 23.0 / 29.1 | 23.5 / 30.1 | 1.20 / 1.21 |
| Emerald Rapids | IFMA lanes | 20.5 / 24.8 | 24.2 / 29.1 | 24.7 / 30.1 | 1.21 / 1.21 |
| Granite Rapids | IFMA lanes | 19.2 / 22.8 | 22.4 / 27.2 | 23.0 / 28.5 | 1.20 / 1.25 |
| Zen 4 | IFMA lanes | 20.0 / 42.7 | 23.9 / 48.2 | 24.5 / 49.9 | 1.23 / 1.17 |
| Zen 5 | IFMA lanes | 21.2 / 28.1 | 24.1 / 32.4 | 24.5 / 33.8 | 1.16 / 1.20 |
| Neoverse N1 | A64 | 85.2 / 181.6 | 87.6 / 185.3 | 154.8 / 359.7 | 1.82 / 1.98 |
| Neoverse V1 | A64 | 36.4 / 41.4 | 35.4 / 39.6 | 57.9 / 76.0 | 1.59 / 1.83 |
| Neoverse V2 | A64 | 35.3 / 35.2 | 34.1 / 32.9 | 52.8 / 63.6 | 1.50 / 1.81 |
| Apple M2 | A64 | 32.7 / 41.2 | 30.2 / 37.2 | 40.4 / 72.0 | 1.24 / 1.75 |
| Apple M4 | A64 | 27.3 / 28.9 | 25.4 / 25.6 | 33.9 / 49.1 | 1.24 / 1.70 |
<!-- end -->

Affine output:

<!-- table affine -->
| core | backend | DERIVE | fourth-root map | RFC 9380 | RFC 9380 over DERIVE |
| --- | --- | --- | --- | --- | --- |
| Cascade Lake | portable C | 49.0 / 71.1 | 48.1 / 69.1 | 70.1 / 122.7 | 1.43 / 1.73 |
| Ice Lake | portable C | 50.6 / 70.3 | 49.6 / 66.5 | 65.2 / 108.3 | 1.29 / 1.54 |
| Sapphire Rapids | portable C | 40.1 / 64.2 | 39.3 / 62.0 | 52.2 / 98.8 | 1.30 / 1.54 |
| Emerald Rapids | portable C | 39.8 / 64.3 | 39.0 / 62.2 | 51.9 / 99.1 | 1.31 / 1.54 |
| Granite Rapids | portable C | 40.8 / 63.7 | 40.0 / 61.5 | 51.5 / 98.0 | 1.26 / 1.54 |
| Zen 2 | portable C | 46.9 / 76.4 | 46.1 / 74.7 | 73.5 / 132.6 | 1.57 / 1.74 |
| Zen 3 | portable C | 49.6 / 69.6 | 49.4 / 68.2 | 67.6 / 115.0 | 1.36 / 1.65 |
| Zen 4 | portable C | 46.5 / 64.3 | 46.6 / 62.8 | 67.1 / 106.1 | 1.44 / 1.65 |
| Zen 5 | portable C | 39.5 / 52.9 | 40.8 / 50.8 | 54.9 / 83.8 | 1.39 / 1.58 |
| Neoverse N1 | portable C | 91.6 / 195.3 | 97.8 / 210.3 | 161.7 / 373.1 | 1.76 / 1.91 |
| Neoverse V1 | portable C | 41.7 / 65.8 | 41.5 / 65.3 | 61.6 / 104.0 | 1.48 / 1.58 |
| Neoverse V2 | portable C | 40.4 / 61.8 | 40.2 / 60.6 | 57.1 / 92.6 | 1.41 / 1.50 |
| Apple M2 | portable C | 35.8 / 47.8 | 33.8 / 44.1 | 41.7 / 65.9 | 1.16 / 1.38 |
| Apple M4 | portable C | 30.0 / 41.9 | 28.4 / 38.8 | 34.9 / 53.0 | 1.16 / 1.27 |
| Cascade Lake | ADX | 37.3 / 55.4 | 36.3 / 52.8 | 54.6 / 66.6 | 1.46 / 1.20 |
| Ice Lake | ADX | 39.6 / 51.3 | 38.8 / 48.6 | 54.7 / 56.1 | 1.38 / 1.09 |
| Sapphire Rapids | ADX | 36.0 / 50.6 | 36.0 / 48.6 | 51.3 / 59.1 | 1.43 / 1.17 |
| Emerald Rapids | ADX | 36.1 / 50.5 | 36.1 / 48.6 | 51.3 / 61.7 | 1.42 / 1.22 |
| Granite Rapids | ADX | 36.0 / 49.9 | 36.0 / 48.1 | 50.8 / 61.8 | 1.41 / 1.24 |
| Zen 2 | ADX | 42.6 / 64.5 | 43.1 / 64.1 | 67.6 / 70.8 | 1.59 / 1.10 |
| Zen 3 | ADX | 42.3 / 52.8 | 42.9 / 60.4 | 58.7 / 58.3 | 1.39 / 1.10 |
| Zen 4 | ADX | 37.9 / 49.3 | 38.5 / 60.1 | 58.0 / 54.5 | 1.53 / 1.11 |
| Zen 5 | ADX | 29.1 / 45.1 | 28.9 / 44.1 | 48.4 / 54.4 | 1.66 / 1.21 |
| Ice Lake | IFMA lanes | 21.1 / 26.3 | 26.8 / 32.5 | 25.0 / 31.2 | 1.19 / 1.19 |
| Sapphire Rapids | IFMA lanes | 20.5 / 27.0 | 25.7 / 32.4 | 24.5 / 31.3 | 1.19 / 1.16 |
| Emerald Rapids | IFMA lanes | 21.5 / 27.0 | 25.6 / 32.4 | 25.5 / 31.3 | 1.18 / 1.16 |
| Granite Rapids | IFMA lanes | 20.1 / 25.4 | 25.1 / 30.7 | 23.7 / 29.6 | 1.18 / 1.17 |
| Zen 4 | IFMA lanes | 21.2 / 45.9 | 27.3 / 52.7 | 25.5 / 51.3 | 1.20 / 1.12 |
| Zen 5 | IFMA lanes | 22.0 / 30.6 | 26.5 / 36.1 | 25.1 / 34.8 | 1.14 / 1.14 |
| Neoverse N1 | A64 | 87.1 / 188.5 | 94.2 / 197.2 | 157.2 / 363.1 | 1.80 / 1.93 |
| Neoverse V1 | A64 | 37.0 / 43.6 | 37.9 / 43.1 | 58.6 / 76.9 | 1.58 / 1.76 |
| Neoverse V2 | A64 | 35.9 / 37.4 | 36.6 / 36.4 | 53.5 / 64.5 | 1.49 / 1.72 |
| Apple M2 | A64 | 33.2 / 42.7 | 32.3 / 39.9 | 41.0 / 72.7 | 1.23 / 1.70 |
| Apple M4 | A64 | 27.8 / 30.1 | 27.3 / 27.9 | 34.4 / 49.7 | 1.24 / 1.65 |
<!-- end -->

RFC 9380 over DERIVE, with the fastest backend of each core for each:

<!-- table builds -->
| core | projective | affine |
| --- | --- | --- |
| Cascade Lake | 1.47 / 1.24 | 1.46 / 1.20 |
| Ice Lake | 1.21 / 1.26 | 1.19 / 1.19 |
| Sapphire Rapids | 1.20 / 1.21 | 1.19 / 1.16 |
| Emerald Rapids | 1.21 / 1.21 | 1.18 / 1.16 |
| Granite Rapids | 1.20 / 1.25 | 1.18 / 1.17 |
| Zen 2 | 1.60 / 1.19 | 1.59 / 1.10 |
| Zen 3 | 1.39 / 1.22 | 1.39 / 1.10 |
| Zen 4 | 1.23 / 1.17 | 1.20 / 1.12 |
| Zen 5 | 1.16 / 1.20 | 1.14 / 1.14 |
| Neoverse N1 | 1.82 / 1.98 | 1.80 / 1.93 |
| Neoverse V1 | 1.59 / 1.83 | 1.58 / 1.76 |
| Neoverse V2 | 1.50 / 1.81 | 1.49 / 1.72 |
| Apple M2 | 1.24 / 1.58 | 1.23 / 1.54 |
| Apple M4 | 1.24 / 1.70 | 1.24 / 1.65 |
<!-- end -->

## From a message

Inputs are a 32-byte message and a 24-byte tag, the output an affine point by the same choice of programs. DERIVE and the fourth-root map run after a single call of SHAKE256 on the tag and the message; RFC 9380 runs after expand_message_xmd with SHA-384 or SHA-512, whose first block is precomputed. The ratios' gain over the affine table is due to this choice of hash: one Keccak permutation versus four or five compressions. Both hashes are portable C, without the processors' hash instructions.

<!-- table message -->
| core | backend | DERIVE | fourth-root map | RFC 9380 | RFC 9380 over DERIVE |
| --- | --- | --- | --- | --- | --- |
| Cascade Lake | portable C | 50.9 / 73.0 | 50.0 / 71.0 | 75.8 / 130.1 | 1.49 / 1.78 |
| Ice Lake | portable C | 52.5 / 72.1 | 51.4 / 68.3 | 70.7 / 115.8 | 1.35 / 1.61 |
| Sapphire Rapids | portable C | 41.4 / 65.4 | 40.8 / 63.6 | 56.4 / 104.3 | 1.36 / 1.59 |
| Emerald Rapids | portable C | 41.1 / 65.5 | 40.4 / 63.7 | 56.1 / 104.8 | 1.36 / 1.60 |
| Granite Rapids | portable C | 42.1 / 64.9 | 41.3 / 62.9 | 55.6 / 103.6 | 1.32 / 1.60 |
| Zen 2 | portable C | 48.5 / 78.0 | 47.7 / 76.3 | 78.8 / 139.5 | 1.62 / 1.79 |
| Zen 3 | portable C | 51.0 / 71.0 | 50.8 / 69.6 | 72.7 / 121.5 | 1.43 / 1.71 |
| Zen 4 | portable C | 47.9 / 65.7 | 48.0 / 64.2 | 72.0 / 112.2 | 1.51 / 1.71 |
| Zen 5 | portable C | 40.7 / 54.2 | 42.0 / 52.1 | 59.2 / 88.7 | 1.45 / 1.64 |
| Neoverse N1 | portable C | 92.8 / 196.5 | 99.1 / 211.7 | 165.8 / 378.7 | 1.79 / 1.93 |
| Neoverse V1 | portable C | 42.6 / 66.8 | 42.4 / 66.5 | 65.0 / 108.3 | 1.52 / 1.62 |
| Neoverse V2 | portable C | 41.3 / 62.7 | 41.1 / 61.4 | 60.1 / 96.5 | 1.45 / 1.54 |
| Apple M2 | portable C | 36.6 / 48.6 | 34.5 / 44.8 | 45.5 / 70.6 | 1.24 / 1.45 |
| Apple M4 | portable C | 30.7 / 42.6 | 29.1 / 39.5 | 37.7 / 56.7 | 1.23 / 1.33 |
| Cascade Lake | ADX | 39.1 / 57.2 | 38.1 / 54.6 | 59.3 / 72.5 | 1.52 / 1.27 |
| Ice Lake | ADX | 41.3 / 53.0 | 40.5 / 50.3 | 59.4 / 62.0 | 1.44 / 1.17 |
| Sapphire Rapids | ADX | 37.5 / 51.9 | 37.3 / 49.9 | 54.6 / 65.6 | 1.46 / 1.26 |
| Emerald Rapids | ADX | 37.4 / 51.8 | 37.4 / 49.9 | 54.6 / 66.9 | 1.46 / 1.29 |
| Granite Rapids | ADX | 37.3 / 51.2 | 37.3 / 49.3 | 54.2 / 66.1 | 1.45 / 1.29 |
| Zen 2 | ADX | 44.1 / 66.1 | 44.6 / 65.7 | 72.2 / 76.5 | 1.64 / 1.16 |
| Zen 3 | ADX | 43.7 / 54.2 | 44.2 / 61.7 | 63.0 / 63.8 | 1.44 / 1.18 |
| Zen 4 | ADX | 39.2 / 50.6 | 39.8 / 61.5 | 61.9 / 59.5 | 1.58 / 1.18 |
| Zen 5 | ADX | 30.2 / 46.2 | 30.1 / 45.3 | 51.7 / 58.7 | 1.71 / 1.27 |
| Ice Lake | IFMA lanes | 22.7 / 27.9 | 28.5 / 34.2 | 29.6 / 37.2 | 1.30 / 1.33 |
| Sapphire Rapids | IFMA lanes | 21.9 / 28.4 | 27.3 / 33.8 | 27.5 / 35.6 | 1.25 / 1.25 |
| Emerald Rapids | IFMA lanes | 23.2 / 28.3 | 27.0 / 33.8 | 27.5 / 35.5 | 1.19 / 1.25 |
| Granite Rapids | IFMA lanes | 21.3 / 26.7 | 26.5 / 32.0 | 26.9 / 34.3 | 1.26 / 1.29 |
| Zen 4 | IFMA lanes | 22.5 / 47.2 | 28.6 / 54.1 | 29.4 / 56.3 | 1.31 / 1.19 |
| Zen 5 | IFMA lanes | 23.2 / 31.7 | 27.7 / 37.2 | 28.4 / 39.0 | 1.23 / 1.23 |
| Neoverse N1 | A64 | 88.4 / 189.7 | 95.5 / 198.4 | 161.5 / 368.6 | 1.83 / 1.94 |
| Neoverse V1 | A64 | 37.9 / 44.5 | 38.9 / 44.1 | 62.0 / 81.3 | 1.63 / 1.83 |
| Neoverse V2 | A64 | 36.8 / 38.2 | 37.5 / 37.3 | 56.5 / 68.4 | 1.54 / 1.79 |
| Apple M2 | A64 | 34.0 / 43.5 | 33.1 / 40.7 | 44.8 / 77.5 | 1.32 / 1.78 |
| Apple M4 | A64 | 28.5 / 30.9 | 28.0 / 28.5 | 37.3 / 53.4 | 1.31 / 1.73 |
<!-- end -->

## Method

The machines are shared, and the benchmark reads no cycle counter. A sample is one or more calls on different inputs, timed by the constant-rate clock and scaled by the faster of two chains of dependent additions, immediately before and after it, which must agree to within 2%. On x86-64 a sample is kept only if a probe of the program's own speed shows that no second thread shares the core ([note 000002](../../000002-fast-p521-p384/bench/README.md#shared-cores) explains the probe). The items are interleaved. A process reports the lower quartile of an item's samples and a table the median over processes; a process is kept if a control of 60,000 cycles reads at most 1% off and its probe within 8% of the lowest. On macOS the process is not pinned to a core. The programs for the maps first compare their results with the reference.

<!-- table spread -->
Across processes the readings of an item differ by 0.2% (median over the items) and by at most 3.7% for 95% of the items.
<!-- end -->

On Sapphire, Emerald and Granite Rapids, lines that use vector registers of 256 or 512 bits move in steps of 5 to 6%, between processes and between items, at times by several steps, while scalar maps stay within about 3%. Ratios that involve such lines are uncertain by about 10% there. On Ice Lake the P-384 powers in IFMA lanes take 4% less in some runs, in all maps alike.

The processor's modes for secrets (MXCSR, DIT) are set once per process; speculative store bypass stays enabled. A guarded call, which sets them and clears registers and stack, adds the time in the row `guard` of [results/](results/); the row `derive` is the public function with it. Rows in vector lanes are in cycles at the clock frequency that the vector instructions cause.

## The backends

All maps share the field code, the routines for powers and the inversion, which is a run of the division steps that also give the symbol. An inversion written only for that purpose is faster ([note 000002](../../000002-fast-p521-p384/writeup/07-inversion.md)); it would shorten the lines that invert but not projective output, forms C, C′, AC and D, nor the programs with the inversion inside the power. The backends differ in these:

| backend | one power | two powers |
|---|---|---|
| portable C | compiled C | in turns |
| ADX | scalar assembly | in turns (P-384), AVX2 lanes (P-521) |
| IFMA lanes | as a pair | lanes of 256 bits (P-384) or 512 bits (P-521) |
| A64 | scalar assembly | in turns (P-384), one after the other (P-521) |

Every map uses the same choice among these routines, which is not the best on every core.

- A P-521 root in IFMA lanes needs 40,500 cycles on Zen 4 and 21,500 on Ice Lake.
- On Zen 3 and Zen 4 a P-521 pair in AVX2 lanes runs faster than one scalar power (44,300 versus 47,800 cycles, and 41,500 versus 47,900), which leaves maps with one power trailing in the ADX rows. There form C, which `p521_derive` runs in the ADX build, is slower than RFC 9380; forms A and AC are the ones to take. In the IFMA build, available on Zen 4, every power runs as a pair.
- Running two P-521 powers in sequence on A64 produces the largest ratios among the assembly backends. A routine that fuses the two chains would narrow the gap from form A and RFC 9380 to the forms with one power on wide cores; on Apple's M2 the portable pair, taking turns, is already faster (57,000 versus 65,700 cycles).
- The IFMA build computes two symbols in vector lanes. Relative to the scalar pair of the ADX build, this gains a third on Ice Lake (8,700 versus 13,100 cycles for P-384) and loses a quarter on Zen 5 (10,400 versus 8,300).
- `sswu_hash_forward`, an affine program for RFC 9380 with the exponent (p + 1)/4, shares its first step with the other programs for RFC 9380 and so computes two products that it does not use, 0.2 to 0.5% of its time. One ratio rests on it, for P-521 from a message in portable C on Neoverse N1.
- Neoverse N1 has a slow 64-bit multiplier; on it the A64 powers barely beat portable C.

If a map's products are priced as they would be inside a power, their count understates what the map costs. On Ice Lake a P-521 squaring needs 70 cycles in a run but 107 in isolation; form B spends 2,500 cycles besides its root and symbol, 1,800 of them on its products, sums and tests one after the other.

## Machines

<!-- table machines -->
| core | processor | compiler | processes |
| --- | --- | --- | --- |
| Cascade Lake | Intel Xeon Platinum 8259CL | gcc 13.3 | 7 |
| Ice Lake | Intel Xeon Platinum 8375C | gcc 13.3 | 7 |
| Sapphire Rapids | Intel Xeon Platinum 8488C | gcc 13.3 | 6 to 7 |
| Emerald Rapids | Intel Xeon Platinum 8559C | gcc 13.3 | 7 |
| Granite Rapids | Intel Xeon 6975P-C | gcc 13.3 | 7 |
| Zen 2 | AMD EPYC 7R32 | gcc 13.3 | 7 |
| Zen 3 | AMD EPYC 7R43 | gcc 13.3 | 6 to 7 |
| Zen 4 | AMD EPYC 9R14 | gcc 13.3 | 7 |
| Zen 5 | AMD EPYC 9R45 | gcc 13.3 | 7 |
| Neoverse N1 | Neoverse-N1 | gcc 13.3 | 5 |
| Neoverse V1 | Neoverse-V1 | gcc 13.3 | 5 |
| Neoverse V2 | Neoverse-V2 | gcc 13.3 | 5 |
| Apple M2 | Apple M2 (Virtual) | clang 22.1 | 5 |
| Apple M4 | Apple M4 (Virtual) | clang 22.1 | 5 |
<!-- end -->

## All timings

[results/](results/) holds a file per core, with a row for every map, step and routine. The form `step` marks the parts of a map; `message` marks a map behind its hash. Names follow [maps.inc](../code/c/maps.inc). The `_x2` rows map two inputs in a call and are per input, the steps `pow2_*` and `symbol2` per pair.
