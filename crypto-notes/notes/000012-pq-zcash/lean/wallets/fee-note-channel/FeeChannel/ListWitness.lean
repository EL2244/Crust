import FeeChannel.ChannelWitness
import FeeChannel.DeviceDuties
/-! What the examples on lists share: a digest, the true tables, and the witnesses of a scene. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def dgX (l : Lst) : Nat := mix 401 (mix 400 (l.1.flatMap fun y => [y.1, y.2]) :: l.2)
def tru (s : Sc) := fb.indexL kF.o kF.P 1 dgX s.ch.length (rows s.ch) []
theorem wit_of {s : Sc} {B t} (bo : bareOk kF s.toScn = true) (k : BT.ok kF t (calls kF B s.toScn) = true) : ∃ Z, Cx kF.o kF.P (calls kF B s.toScn) ∧
    (FF).Ok (· ∈ s.log) (calls kF B s.toScn) (leaves kF.o kF.P s.ch) (views kF.o kF.P s.ch) Z [] ∧ Z.map (fun y => (y.t, y.b)) = rows s.ch ∧
    B ⊆ calls kF B s.toScn ∧ ∃ u, Chain kF.o kF.P (HS kF) s.ch u := by
  obtain ⟨c, Z, zb, H, _⟩ := (bare_ex bo B).of_nc (BT.nc k)
  have := rows_eq (ch := s.ch.map (·, [])) (Fm := FF) (by simpa [viewsM, views, Fam.mb, Function.comp_def] using H.fam c) (by simpa [Function.comp_def] using zb)
  exact ⟨Z, c, H.fam c, by simpa [Function.comp_def] using this, fun _ m => mem_append_left _ (mem_append_right _ m), (bareOk_iff bo).1⟩
theorem some_getD {α} {x : Option α} {d} (h : x.isSome = true) : x = some (x.getD d) := by cases x; cases h; rfl
end LedgerRules.Safe.Demo
