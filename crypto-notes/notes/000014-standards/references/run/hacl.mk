# make -C HACL -f hacl.mk O=BUILT K=KARAMEL: extracts HACL*'s specifications to OCaml, without checking their proofs.
F=fstar.exe --include lib --include specs --include specs/lemmas --include specs/drbg --include $(K)/krmllib $(addprefix --include ,$(shell find vale/specs vale/code/lib vale/code/crypto vale/code/arch -type d)) --cache_dir $(O)/chk --odir $(O)/ml --already_cached Prims,FStar,LowStar --warn_error -241-247-272-274-285-288-328-331-332-337-361 --cmi
R=$(addprefix specs/Spec.,$(addsuffix .fst,Agile.HKDF Agile.HPKE SHA3 AES Ed25519 P256 K256 Blake2 Chacha20Poly1305 RSAPSS FFDHE Agile.Hash Agile.HMAC Agile.AEAD)) specs/drbg/Spec.HMAC_DRBG.fst
.DEFAULT_GOAL := all
all: $(O)/hacl.cmxa
$(O)/.depend:
	mkdir -p $(O)/chk $(O)/ml
	$(F) --dep full $(R) --extract '* -Prims -FStar -LowStar' --output_deps_to $@
include $(O)/.depend
%.checked:
	$(F) --admit_smt_queries true --cache_checked_modules $<
%.ml: | $(ALL_CHECKED_FILES)
	$(F) --codegen OCaml $(subst .checked,,$(notdir $<)) --extract_module $(basename $(subst .checked,,$(notdir $<)))
%.cmx:
	OCAMLPATH=$(shell fstar.exe --locate_ocaml):$$OCAMLPATH ocamlfind opt -w -a -package fstar.lib -I $(O)/ml -c $< -o $@
$(O)/hacl.cmxa: $(ALL_ML_FILES:.ml=.cmx)
	ocamlfind opt -a -o $@ $^
