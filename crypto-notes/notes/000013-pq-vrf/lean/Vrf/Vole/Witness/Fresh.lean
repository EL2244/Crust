import Vrf.Vole.Proof.Fresh
import Vrf.Vole.Witness.Hide
/-! # A fresh head: the premises hold together, and each is needed -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Fintype
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}

/-- Fresh coins, a 128-bit head and no constraint. -/
abbrev freshLean : LeanForm := { bare with co := .fresh }
/-- The premises of FreshZk hold with η = 1/(2^128 - 1), and a request is served. -/
theorem fresh_served : let U := freshLean.headed (St := Unit) (W := Unit) id (fun _ _ => True) (fun _ _ => 0) fun _ => ((), fun _ _ => ())
    ¬ freshLean.co.once ∧ U.Honest ∧ U.Padded ∧ U.Offset ∧ U.Spread (1 / (2 ^ 128 - 1)) ∧ U.rel () () := by
  obtain ⟨a, b, c, d⟩ := freshLean.headed_ok (St := Unit) (W := Unit) id (fun _ _ => True) (fun _ _ => 0) fun _ => ((), fun _ _ => ())
  exact ⟨id, a, b, c, by simpa using d, trivial, fun _ _ => ⟨nofun, fun _ _ => nofun⟩⟩
/-- A string that the request fixes has no spread, so the bound says nothing of it. -/
theorem fixed_not_spread {x w η} (h : R.Holds x w) (s : (Outer.leak R).Spread η) : 1 ≤ η := by
  have := s x w h x.2 (S.cut w)
  simp only [← mean_ind, Outer.leak, mean_pure', ind_pos, and_self, mul_one] at this
  exact ENNReal.one_le_ofReal.1 this
/-- With the offset zero the proof is not zero knowledge: one request and no query tell it from the simulator's. -/
theorem zero_not_zk {Z : Type} {V : Z → Type} (O : Ops R Z V) {short} (hT : O.T.Correct short) (hO : O.Plain) (F : Faker O)
    (hr : ∀ σ c o, Leaves (·.isSome) (O.T.regrow σ c o)) (ν once t) {x w} (hx : R.Holds x w) (h0 : S.cut w = 0) {T : Finset S.E}
    (ne : T.Nonempty) (hf : ∑ e ∈ T, S.f e = 0) :
    1 - F.stuck - 1 / 2 ^ card S.Mask ≤ (O.system F (Outer.leak R) once t).zk (Nizk.rom .closed ν) (compare O x w T) :=
  (offset_zero hT hO F hr ν once t hx h0 ne hf).trans (Nizk.System.slack_le_zk ..)
end Vrf.Vole.Witness
