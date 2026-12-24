# Benchmark

[RESULTS.md](RESULTS.md) has the method and all timings.

    make CORE=icx                      # on Ice Lake; plain make elsewhere
    ./run.sh build out 2,3 7 5         # processors 2 and 3, seven processes of five rounds (on AArch64: 5 4)
    python3 collect.py icx out/raw.csv > results/icx.csv
    python3 table.py                   # fills the tables; --check compares
    ../figures/draw.sh                 # the figures that show timings

A new core needs a row in `results/machines.csv`. On a host that is never quiet, the variable `WINDOW` supplies the probe's reading on a quiet core (Granite Rapids ran with 595).

| file | content |
|---|---|
| `bench.c` | every map of `code/c`, the steps they consist of, and the maps from a message |
| `timer.h` | the clock, the probes of [note 000002](../../000002-fast-p521-p384/writeup/12-search-measure.md#probes) and the order of measurements |
| `hash.c` | SHAKE256, SHA-384, SHA-512 and expand_message_xmd in portable C |
| `digest.py` | what `bench.c` has to compute before it times anything, from `code/reference` |
| `results/` | one file for each core, and the machines |
