-- Written by symbol.sh.
import NistP.Edge.Include
/-! # code/c/symbol.c with the portable step, as note 000002's parser of C reads it
(digest 1e862923d23d4dce) -/
namespace Symbol
open NistP.Edge

c_program text "gcc13 aarch64 optimised SYMBOL_PORTABLE !TRACE !SYMBOL_LANES !SYMBOL_H !WORDS_H !UNROLL"
  "../../code/c/symbol.c" "../../code/c/symbol.h" "../../code/c/words.h"

end Symbol
