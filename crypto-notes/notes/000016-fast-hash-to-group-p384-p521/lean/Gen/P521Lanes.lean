-- Written by regen.sh.
import TCB.ReadC
/-! # P-521, ifma: the maps as word functions (p521Lanes.c has the digest 34678a770fa9033a) -/
namespace HashToGroup.C521Lanes

c_unit code from "p521Lanes.c"
  leave ["fastp521_fe_mul_x86", "fastp521_fe_sqr_x86", "p521_run_sqr", "fastp521_fe_add_x86", "fastp521_fe_sub_x86", "fastp521_fe_is_zero_x86", "fastp521_fe_to_words_x86", "p521_is_square", "p521_is_square2", "p521_invert_is_square", "fastp521_fe_from_words_x86", "fastp521_words_from_bytes_x86", "fastp521_words_to_bytes_x86", "p521_pair_load", "p521_pair_store", "p521_pair_mul", "p521_pair_run_sqr"]
  counted []

end HashToGroup.C521Lanes
