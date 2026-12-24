-- Written by regen.sh.
import TCB.ReadC
/-! # P-384, portable: the runs under the maps as word functions (p384Runs.c has the digest 188e59dd533f9cad) -/
namespace HashToGroup.C384Runs

c_unit code from "p384Runs.c"
  leave ["fastp384_fe_sqr_portable", "fastp384_fe_tighten_portable", "fastp384_fe_mul_portable"]
  counted ["p384_run_sqr", "p384_pair_run_sqr"]

end HashToGroup.C384Runs
