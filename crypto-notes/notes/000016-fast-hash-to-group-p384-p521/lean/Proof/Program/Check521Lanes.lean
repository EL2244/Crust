import Gen.Programs
import Gen.P521Lanes
/-! # P-521 with powers in lanes: the same check -/
namespace HashToGroup.Program

def info521Lanes : List (Nat × Key × Sig) := prims shapes521Lanes ++ Gen.entries521Lanes.map (·.sig)

theorem check521Lanes : Gen.entries521Lanes.all (·.check (width 9 66 98 56) consts521 info521Lanes C521Lanes.code) = true := by
  decide +kernel

theorem nodup521Lanes : (info521Lanes.map (·.2.1)).Nodup := by decide +kernel

end HashToGroup.Program
