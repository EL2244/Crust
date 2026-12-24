# make [CORE=…] [CC=…] [OUT=build]   OUT/BACKEND-CURVE for the backends of this architecture, and OUT/digest-CURVE
# CORE=icx takes the order of instructions for Ice Lake in the IFMA lanes.
SCHEDULE = $(if $(filter icx,$(CORE)),icx,gnr)
SRC = ../code/c
OUT ?= build
TARGET := $(shell $(CC) -dumpmachine)
, = ,
PRUNE = $(if $(findstring apple,$(TARGET)),-Wl$(,)-dead_strip,-Wl$(,)--gc-sections)
FLAGS = -O2 -std=gnu99 -Wall -fomit-frame-pointer -fno-stack-protector -I$(SRC)
ifneq ($(filter x86_64%,$(TARGET)),)
BACKENDS = portable adx ifma
else
BACKENDS = portable a64
endif

all: $(foreach b,$(BACKENDS),$(OUT)/$b-384 $(OUT)/$b-521) $(OUT)/digest-384 $(OUT)/digest-521

define backend
$(OUT)/lib/$1/libderive.a: force
	$(MAKE) -C $(SRC) BACKEND=$1 SCHEDULE=$(SCHEDULE) OUT=$(abspath $(OUT))/lib/$1
$(OUT)/$1-%: bench.c hash.c hash.h timer.h $(OUT)/lib/$1/libderive.a
	$(CC) $(FLAGS) $(filter -D% -m%,$(shell $(MAKE) -s -C $(SRC) BACKEND=$1 SCHEDULE=$(SCHEDULE) flags)) -DCURVE=$$* -o $$@ bench.c hash.c $(OUT)/lib/$1/libderive.a $(PRUNE)
endef
$(foreach b,$(BACKENDS),$(eval $(call backend,$b)))

$(OUT)/digest-%: force
	mkdir -p $(OUT) && python3 digest.py $* > $@
# The programs' own check, which covers hash.c against Python's hashlib, and a wrong digest, which it has to refuse.
test: $(foreach c,384 521,$(OUT)/portable-$c $(OUT)/digest-$c)
	for c in 384 521; do $(OUT)/portable-$$c 0 0 1 $$(cat $(OUT)/digest-$$c) > /dev/null && ! $(OUT)/portable-$$c 0 0 1 0 || exit 1; done
.PHONY: all force test
