#!/bin/sh
# Prints SymbolText.lean. The digest makes Lake read the C again when it changes. Fails unless the statements in
# assembly have as many instructions as the lists of Spec/SymbolAsm.lean (and fold has one), and unless the text for
# AArch64 is the same around either step.
set -e
cd "$(dirname "$0")/../../code/c"
python3 - <<'END'
import re, subprocess
text = re.sub(r"/\*.*?\*/", "", open("symbol.c").read(), flags=re.S)
templates = ["".join(re.findall(r'"(.*?)"', t)) for t in re.findall(r'asm(?:__)?[\s\w]*\(((?:\s*".*?")+)', text)]
assert [len(re.split(r"\\n|;", t)) for t in templates] == [16, 12, 12, 1], templates
def around(*flags):
    out = subprocess.run(["cc", "-E", "-P", "-nostdinc", "-I../../lean/Gen/include", "-U__x86_64__", "-D__aarch64__",
                          "-D__OPTIMIZE__", *flags, "symbol.c"], check=True, capture_output=True, text=True).stdout
    return re.subn(r"(void step\(regs \*w\) \{\n).*?\n\}\n", r"\1", out, flags=re.S)
assert around() == around("-DSYMBOL_PORTABLE") and around()[1] == 1
END
cat <<END
-- Written by symbol.sh.
import NistP.Edge.Include
/-! # code/c/symbol.c with the portable step, as note 000002's parser of C reads it
(digest $(cat symbol.c symbol.h words.h | sha256sum | cut -c1-16)) -/
namespace Symbol
open NistP.Edge

c_program text "gcc13 aarch64 optimised SYMBOL_PORTABLE !TRACE !SYMBOL_LANES !SYMBOL_H !WORDS_H !UNROLL"
  "../../code/c/symbol.c" "../../code/c/symbol.h" "../../code/c/words.h"

end Symbol
END
