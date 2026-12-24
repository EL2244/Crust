-- Written by regen.sh.
import TCB.ReadC
/-! # P-384, ifma: the maps as word functions (p384Lanes.c has the digest 1efde79e01a60c80) -/
namespace HashToGroup.C384Lanes

c_unit code from "p384Lanes.c"
  leave ["fastp384_fe_mul_x86", "fastp384_fe_sqr_x86", "p384_run_sqr", "fastp384_fe_add_x86", "fastp384_fe_sub_x86", "fastp384_fe_tighten_x86", "fastp384_fe_is_zero_x86", "p384_is_square", "p384_is_square2", "p384_invert_is_square", "fastp384_fe_from_words_x86", "fastp384_words_from_bytes_x86", "fastp384_words_to_bytes_x86", "p384_pair_load", "p384_pair_store", "p384_pair_mul", "p384_pair_run_sqr"]
  counted []

end HashToGroup.C384Lanes
