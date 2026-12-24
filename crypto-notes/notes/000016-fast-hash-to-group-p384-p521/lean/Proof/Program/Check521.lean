import Gen.Programs
import Gen.P521
/-! # P-521: every function that consists of calls lifts to its program, with admitted magnitudes -/
namespace HashToGroup.Program

def info521 : List (Nat × Key × Sig) := prims shapes521 ++ Gen.entries521.map (·.sig)

theorem check521 : Gen.entries521.all (·.check (width 9 66 98 18) consts521 info521 C521.code) = true := by decide +kernel

theorem nodup521 : (info521.map (·.2.1)).Nodup := by decide +kernel

end HashToGroup.Program
