-- Written by regen.sh.
import TCB.ReadC
/-! # P-521, portable: the runs under the maps as word functions (p521Runs.c has the digest 68b4ceab6f71dbed) -/
namespace HashToGroup.C521Runs

c_unit code from "p521Runs.c"
  leave ["fastp521_fe_sqr_portable", "fastp521_fe_tighten_portable", "fastp521_fe_mul_portable"]
  counted ["p521_run_sqr", "p521_pair_run_sqr"]

end HashToGroup.C521Runs
