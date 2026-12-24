import Gen.Programs
import Gen.P384Lanes
/-! # P-384 with powers in lanes: the same check -/
namespace HashToGroup.Program

def info384Lanes : List (Nat × Key × Sig) := prims shapes384Lanes ++ Gen.entries384Lanes.map (·.sig)

theorem check384Lanes : Gen.entries384Lanes.all (·.check (width 6 48 72 16) consts384 info384Lanes C384Lanes.code) = true := by
  decide +kernel

theorem nodup384Lanes : (info384Lanes.map (·.2.1)).Nodup := by decide +kernel

end HashToGroup.Program
