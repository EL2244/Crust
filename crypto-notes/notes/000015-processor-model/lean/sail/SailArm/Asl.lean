import SailArm.Vec
/-! # ASL's Int(x, unsigned), as patch.py mends it -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

@[sail_spec] theorem asl_u {x : BitVec n} : asl_Int x true σ = .ok (x.toNat : Int) σ := rfl
@[sail_spec] theorem asl_s {x : BitVec n} (h : 0 < n) : asl_Int x false σ = .ok x.toInt σ := WP.eq (by sail_run; sail_rfl)

end SailArm
