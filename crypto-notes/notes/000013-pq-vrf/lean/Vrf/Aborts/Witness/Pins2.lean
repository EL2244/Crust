import Vrf.Aborts.Witness.Small
/-! # Pins: the simulator's host, the rule on attempts, and the claim on 64 points -/
noncomputable section
namespace Vrf.Aborts.Witness
open Classical Common Qrom
open Vrf.Core (work)

/-- The newest programmed point answers, another point goes to the oracle, and an attempt adds its point and counts once. -/
def Hosts : Prop := ∀ (Z X Y Req Vd : Type) (V : Z → Type) (sim : Req → PMF (Vd × Option (X × Y))) x x' y l n r,
  host (V := V) sim (.hash x) ((x, y) :: l, n) = pure (y, (x, y) :: l, n) ∧
  (x' ≠ x → host (V := V) sim (.hash x') ([(x, y)], n) = (·, [(x, y)], n) <$> call (R := Two V fun _ => Y) (.inr x')) ∧
  host (V := V) sim (.attempt r) (l, n) = (fun e => (e.1, e.2.toList ++ l, n + 1)) <$> sample (sim r)
/-- The rule binds each attempt, also after other calls. -/
def Later : Prop := ∀ (P : Unit → Prop), Only P early ↔ P ()
/-- The claim on 64 points, for each player with one attempt and `h` classical calls. -/
def Small : Prop := ∀ (p : Play (Option (Fin 64))) F G (h : ℕ) η, 0 ≤ η → Fits p F G h η →
  let gap := |realOf p F - simOf p Option.isSome G|
  let base := η * attempts .closed (pure ()) (fun _ => p) (G.joint point Option.isSome)
  gap ≤ base + 3 * √((work 0 0 h + 1) * 3 / 64) ∧ gap ≤ base + (h + 1) * 3 / 64

theorem only_and {P P' : Unit → Prop} (h : ∀ r, P r → P' r) : ∀ p : Play (Option (Fin 64)), Only P p → Only P' p
  | .ret _, _ => trivial
  | .draw _ k, u => fun b => only_and h (k b) (u b)
  | .ask _ k, u => ⟨fun r e => h r (u.1 r e), fun a => only_and h (k a) (u.2 a)⟩
theorem pins : Hosts ∧ Later ∧ (Aborts.Claim → Small) := by
  refine ⟨fun _ _ _ _ _ _ _ x x' _ _ _ _ => ⟨by simp [host]; rfl, fun ne => by simp [host, ne.symm], rfl⟩,
    fun P => ⟨fun u => (u.2 true).1 () rfl, fun u => ⟨nofun, fun _ => ⟨fun _ _ => u, fun _ => trivial⟩⟩⟩, fun c p F G h η η0 fit => ?_⟩
  have := c _ _ _ _ _ _ _ _ point Option.isSome .closed (pure ()) (fun _ => p) F G (G.joint point Option.isSome) (fun _ => True)
    (fun _ => 1 / 64) (1 / 64) 0 η {none} 0 0 h 1 met.1 met.2.1 (fun _ => by convert fit.1 using 2 <;> rename_i c <;> cases c <;> rfl)
    (fun _ => by convert fit.2.1 using 2; rename_i c; cases c <;> rfl) (by norm_num) le_rfl η0
    (by simp) fun _ _ => only_and (fun r u => ⟨u.1, u.2.1, u.2.2, rfl⟩) p fit.2.2
  simp only [not_true, Set.ofPred_false, Core.mass, MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_add, Finset.card_singleton,
    Nat.cast_one, Nat.cast_zero, mul_one, forall_const] at this
  exact ⟨this.1.trans_eq (by congr 3; ring), this.2.trans_eq (by congr 1; ring)⟩
end Vrf.Aborts.Witness
