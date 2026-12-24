CC = gcc
ARCH = native
CFLAGS = -O2 -march=$(ARCH) -Wall -Wextra
OUT = build
SRC = main.c lottery.h trees.h sha256.h

$(OUT)/vrf: $(SRC)
	mkdir -p $(OUT) && $(CC) $(CFLAGS) main.c -o $@
test: $(OUT)/vrf
	$(OUT)/vrf test
	$(OUT)/vrf vectors > $(OUT)/vectors && python3 crosscheck.py < $(OUT)/vectors
bench:
	python3 bench.py
taint:
	mkdir -p $(OUT) && clang -O2 -g -march=$(ARCH) -DTAINT -fsanitize=memory -fno-sanitize-memory-param-retval main.c -o $(OUT)/taint
	bash ../../../code/taint/c.sh msan $(OUT)/taint output draw missed:gap missed:win
	$(CC) -O2 -gdwarf-4 -march=haswell -Wno-psabi -DTAINT -DMEMCHECK main.c -o $(OUT)/memcheck
	bash ../../../code/taint/c.sh valgrind $(OUT)/memcheck output draw gap win
.PHONY: test bench taint
