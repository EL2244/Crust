import Vrf.Math.Rounds.Main
/-! # Cells of several points -/
noncomputable section
namespace Vrf.Rounds.Wit
open Classical Common Nizk Function
/-- One cell of two points, whose answers are their digests. -/
def couple : Game (Val (Z := Bool)) (Fin 32) := ⟨⟨fun _ v => some v, fun _ => ∅⟩, fun _ => [false, true], fun _ => False⟩
/-- The cell of two linked points meets the premises at c = 2. One call gives a clash with chance 1/32, which lies between the bounds
for c = 1 and c = 2. The premises on fresh cells hold for two new points beside a known one. -/
def Cells : Prop := (couple.Ok ν 0 (1 / 32) 0 2 ∧ marked couple [true] = 1 / 32 ∧
    bound 0 (1 / 32) 0 1 1 = 1 / 64 ∧ bound 0 (1 / 32) 0 2 1 = 1 / 16) ∧
  let e : Bool → Option Bool := some; let T : Table (Val (Z := Option Bool)) := update (fun _ => none) none (some 7)
  Injective e ∧ (∀ i, ν (e i) = unif (Val (e i))) ∧ (∀ z, z ∈ [some false, some true] ↔ ∃ i, e i = z) ∧ ∀ i, T (e i) = none
/-- The claims, applied to the small games for every player: fresh cells beside a known point, a chain of two messages, and soundness
beside simulated proofs. -/
def Applied : Prop := (let T : Table (Val (Z := Option Bool)) := update (fun _ => none) none (some 7)
    (reveal ν [some false, some true] T).map (fun T' i => T' (some i)) = (unif (Bool → Fin 32)).map (fun g i => some (g i)) ∧
    ∀ T' ∈ (reveal ν [some false, some true] T).support, T' none = some 7) ∧
  (∀ B, Law.Calls Sum.isRight B 1 → Leaves (·.2.length ≤ 2) B → oracle.Pr (aim.escapes B) ≤ 7 / 8) ∧
  (lottery false).SimSound ν (fun q _ m => (q + m) / 32) ∧ (lottery false).Extracts ν fun q _ m => (q + m) / 32
theorem cells : Cells := by
  refine ⟨⟨⟨fun _ d => le_of_eq ((congrArg _ (funext fun v => by simp [couple])).trans (chance_hit d)), fun _ => by simp [couple],
    fun z => by cases z <;> simp [couple], fun _ _ _ => List.Subset.refl _, fun _ => List.length_filter_le _ [_, _], id,
    fun _ _ _ _ _ _ => (chance_none _ fun _ _ h => h.1).le⟩, ?_, by norm_num [bound], by norm_num [bound]⟩,
    Option.some_injective _, fun _ => rfl, by rintro (_ | _ | _) <;> simp, by simp⟩
  rw [marked_one _ (by simp [couple]), chance_eq]
  refine (congrArg _ ((both _).trans (c := 32⁻¹) ?_)).trans (by simp)
  refine (mean_congr _ (g' := fun _ => _) fun a _ => ?_).trans (mean_const _ _)
  refine (congrArg _ (funext fun b => ind_congr ?_)).trans (hit a)
  simp [couple, Links.Clash, Links.Has, eq_comm]
theorem applied : Applied := by
  obtain ⟨a, b, c, d⟩ := cells.2
  obtain ⟨f, g⟩ := claim.2.2.2.1 _ _ _ ν some _ _ a b c d
  obtain ⟨ok, h, ap, -⟩ := proofs
  obtain ⟨s, e⟩ := claim.2.2.1 _ _ _ _ _ _ _ _ (lottery false) zero.game ν _ 0 0 1 0 0 1 0 ok (by norm_num) le_rfl (h false).1
  refine ⟨⟨by convert f, fun T' m => (g T' m none (by simp)).trans (by simp)⟩, fun B q l => (claim.2.2.2.2.1 _ _ _ _ _ _ _ aim _ _ B _ _ 1 2
    (by norm_num) (by norm_num) chains.1 chains.2.1 q l).trans (by norm_num [bound]), ?_, ?_⟩
  · convert (s (h false).2.1).2 using 4; simp [ap, bound, div_eq_mul_inv]
  · convert e (h false).2.2.1 using 4; simp [ap, bound, div_eq_mul_inv]
end Vrf.Rounds.Wit
