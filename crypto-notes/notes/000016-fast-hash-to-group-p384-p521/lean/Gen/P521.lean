-- Written by regen.sh.
import TCB.ReadC
/-! # P-521, portable: the maps as word functions (p521.c has the digest cf5156b55fde5dd9) -/
namespace HashToGroup.C521

c_unit code from "p521.c"
  leave ["fastp521_fe_mul_portable", "fastp521_fe_sqr_portable", "p521_run_sqr", "fastp521_fe_add_portable", "fastp521_fe_sub_portable", "fastp521_fe_is_zero_portable", "fastp521_fe_to_words_portable", "p521_is_square", "p521_is_square2", "p521_invert_is_square", "fastp521_fe_from_words_portable", "fastp521_words_from_bytes_portable", "fastp521_words_to_bytes_portable", "p521_pair_load", "p521_pair_store", "p521_pair_mul", "p521_pair_run_sqr"]
  counted []

end HashToGroup.C521
