# make [BACKEND=portable|adx|ifma|a64] [CC=…] [OUT=build/BACKEND]   OUT/libderive.a, for both curves
# make test    the field layer, the guard, and every map on the cases of code/reference/cases.py
# SCHEDULE names the order of instructions for squarings in IFMA lanes: gnr (Granite Rapids) or icx (Ice Lake).
# CHECK=1 adds the checks of magnitudes and overlaps.
BACKEND ?= portable
OUT ?= build/$(BACKEND)
CFLAGS ?= -O2
SCHEDULE ?= gnr
# Optimisation at link time stays off whatever CFLAGS says: it would undo the guard's order and the step on loads.
upper = $(shell echo $1 | tr a-z A-Z)
FLAGS = -std=c99 -Wall -Wextra -fPIC -fomit-frame-pointer -fno-stack-protector -ffunction-sections -fdata-sections \
  -I. -DBACKEND_$(call upper,$(BACKEND)) -DSCHEDULE_$(call upper,$(SCHEDULE)) \
  $(if $(CHECK),-DFE_CHECK) $(FLAGS_$(BACKEND)) $(CFLAGS) -fno-lto

FLAGS_portable = -DSYMBOL_PORTABLE
FLAGS_adx = $(FIXED) -mavx2 -mbmi2 -mprefer-vector-width=128
FLAGS_ifma = $(FLAGS_adx) -DSYMBOL_LANES
FIELD_portable = portable.c
FIELD_adx = portable.c x86_64.S
FIELD_ifma = $(FIELD_adx)
FIELD_a64 = aarch64.S

ONCE = guard.c symbol.c $(FIELD_$(BACKEND))
TWICE = maps.c runs.c
OBJ = $(addprefix $(OUT)/,$(addsuffix .o,$(ONCE)) $(addsuffix .384.o,$(TWICE)) $(addsuffix .521.o,$(TWICE)))
CASES ?= build/cases
vpath % field

# On Ice Lake the time of a plain load can follow the word that was stored, and on Zen 3 and 4 time can follow secrets
# where a loaded word becomes an address (note 000002, chapter 13).  Compilers reload what they spill by plain loads.
# For adx and ifma each movl or movq from base plus constant to a register becomes a rotation by 0, which reads memory as
# an operand and keeps the flags, and each popq goes through xmm15, which gcc is told to leave
# alone and clang does not need where it restores registers.
# PLAIN_LOADS=1 and CHECK=1 leave this out.
FOLD = -e 's/^\tmov([ql])\t(-?[0-9]*\(%r[^i,)][^,)]*\)), (%[er][a-z0-9]+)/\trorx\1\t$$0, \2, \3/' \
  -e 's/^\tpopq\t(%r[a-z0-9]+)/\tvmovq\t(%rsp), %xmm15\n\tvmovq\t%xmm15, \1\n\tleaq\t8(%rsp), %rsp/'
FIXED := $(shell $(CC) -ffixed-xmm15 -E -x c /dev/null > /dev/null 2>&1 && echo -ffixed-xmm15)
folded = $(if $(PLAIN_LOADS)$(CHECK),,$(and $(filter adx ifma,$(BACKEND)),$(filter %.c,$<)))
compile = $(CC) $(FLAGS) $1 -MMD $(if $(folded),-MT $@ -MF $(@:.o=.d) -S -o $@.s $< && sed -Ei $(FOLD) $@.s && $(CC) -c -o $@ $@.s,-c -o $@ $<)

$(OUT)/libderive.a: $(OBJ)
	rm -f $@ && $(AR) rcs $@ $^
$(OUT)/%.384.o: % | $(OUT)
	$(call compile,-DCURVE=384)
$(OUT)/%.521.o: % | $(OUT)
	$(call compile,-DCURVE=521)
$(OUT)/%.o: % | $(OUT)
	$(call compile)
$(OUT) $(CASES):
	mkdir -p $@
-include $(OBJ:.o=.d)
# Objects are made anew when the compiler, a flag or this file changes.
$(OBJ) $(OUT)/symbol: $(OUT)/made-with Makefile
$(OUT)/made-with: force | $(OUT)
	@echo '$(CC) $(FLAGS) $(PLAIN_LOADS)' | cmp -s - $@ || echo '$(CC) $(FLAGS) $(PLAIN_LOADS)' > $@
$(CASES)/%.txt: $(wildcard ../reference/*.py ../../vectors/*.json) | $(CASES)
	python3 ../reference/cases.py $* > $@.new && mv $@.new $@

$(OUT)/run384 $(OUT)/run521: $(OUT)/run%: test/run.c $(OUT)/libderive.a
	$(CC) $(FLAGS) -DCURVE=$* -o $@ $^
$(OUT)/field384 $(OUT)/field521: $(OUT)/field%: test/field.c $(OUT)/libderive.a
	$(CC) $(FLAGS) -DCURVE=$* -o $@ $^
$(OUT)/fuzz384 $(OUT)/fuzz521: $(OUT)/fuzz%: test/fuzz.c $(OUT)/libderive.a
	$(CC) $(FLAGS) -DCURVE=$* -o $@ $^
$(OUT)/guard $(OUT)/count: $(OUT)/%: test/%.c $(OUT)/libderive.a
	$(CC) $(FLAGS) -o $@ $^
programs: $(addprefix $(OUT)/,field384 field521 run384 run521 $(if $(CHECK),,guard)) $(CASES)/384.txt $(CASES)/521.txt
test: programs
	$(OUT)/field384
	$(OUT)/field521
	$(if $(CHECK),,$(OUT)/guard)
	$(OUT)/run384 < $(CASES)/384.txt
	$(OUT)/run521 < $(CASES)/521.txt
# The symbol alone: test/symbol.c includes symbol.c and prints the state after each pass.
$(OUT)/symbol: test/symbol.c symbol.c symbol.h words.h | $(OUT)
	$(CC) $(FLAGS) -o $@ $<
test-symbol: $(OUT)/symbol
	python3 test/symbol.py check $<
	python3 test/symbol.py small
flags: # for programs in this folder that include the headers
	@echo $(FLAGS)
.PHONY: programs test flags test-symbol force
