-- Written by regen.sh.
import TCB.ReadC
/-! # P-384, portable: the maps as word functions (p384.c has the digest 4fe6291c8d21aa1c) -/
namespace HashToGroup.C384

c_unit code from "p384.c"
  leave ["fastp384_fe_mul_portable", "fastp384_fe_sqr_portable", "p384_run_sqr", "fastp384_fe_add_portable", "fastp384_fe_sub_portable", "fastp384_fe_tighten_portable", "fastp384_fe_is_zero_portable", "p384_is_square", "p384_is_square2", "p384_invert_is_square", "fastp384_fe_from_words_portable", "fastp384_words_from_bytes_portable", "fastp384_words_to_bytes_portable", "p384_pair_load", "p384_pair_store", "p384_pair_mul", "p384_pair_run_sqr"]
  counted []

end HashToGroup.C384
