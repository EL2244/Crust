import Gen.Programs
import Gen.P384
/-! # P-384: every function that consists of calls lifts to its program, with admitted magnitudes -/
namespace HashToGroup.Program

def info384 : List (Nat × Key × Sig) := prims shapes384 ++ Gen.entries384.map (·.sig)

theorem check384 : Gen.entries384.all (·.check (width 6 48 72 12) consts384 info384 C384.code) = true := by decide +kernel

theorem nodup384 : (info384.map (·.2.1)).Nodup := by decide +kernel

end HashToGroup.Program
