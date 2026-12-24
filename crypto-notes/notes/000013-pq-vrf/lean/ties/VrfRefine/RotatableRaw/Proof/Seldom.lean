import VrfRefine.RotatableRaw.Proof.Turns
/-! # Few oracles stall -/
noncomputable section
namespace VrfRefine.RotatableRaw
open Classical Vrf.Transparency.Bytes Common Rotatable Rotatable.Play Vrf.Vole MeasureTheory
open Vrf.Core (anyOf)
variable {cap L : ℕ}

/-- An event that a program decides has one chance over tables and over oracles. -/
theorem event (hL : cap ≤ 8 * L) {E : Table cap → Prop} {p : Run cap Prop} (n : NoDraw p) (v : ∀ g, val g p ↔ E g) :
    Raw.Mean (fun _ => unif _) (fun G : Oracle L => if E (table cap G) then 1 else 0) ((uniform cap).real {g | E g}) := by
  have e (g) : (Env.fixed g).Pr p = if E g then 1 else 0 := by
    rw [Env.Pr, Env.law_fixed, fixed_eq_val g n, PMF.pure_apply]
    by_cases c : E g <;> simp [v, c]
  have M := (Vrf.Core.Proof.means Pt (Ans cap)).2 (law cap) p
  have s : NullMeasurableSet {g | E g} (uniform cap) := by
    have := M.1.aemeasurable.nullMeasurable (measurableSet_singleton (1 : ℝ))
    rwa [show _ ⁻¹' _ = {g | E g} from Set.ext fun g => by simp [e]] at this
  have := integral_indicator₀ (f := fun _ => (1 : ℝ)) s
  rw [setIntegral_const, smul_eq_mul, mul_one] at this
  have m := mean_of hL (Vrf.Core.right p) fun G => (e _).symm.trans (by rw [freeze_right])
  rw [Raw.Proof.ideal_right, M.2, funext e] at m
  exact this ▸ m
theorem decided (a b : ℕ) (T : Fin (2 ^ cap) → Prop) :
    ∃ p : Run cap Prop, NoDraw p ∧ ∀ g, val g p ↔ ∃ h < a, ∀ i < b, ¬ T (g (.last h i)) :=
  ⟨anyOf (.range a) fun h => Not <$> anyOf (.range b) fun i => T <$> call (Pt.last h i),
    noDraw_anyOf (fun _ => noDraw_map _ (noDraw_anyOf (fun _ => noDraw_map _ (noDraw_call _)) _)) _, fun g => by
    simp only [val_anyOf, val_map, List.mem_range, not_exists, not_and]; rfl⟩
theorem seldom (h : Rotatable.Seldom) : Seldom := fun cap _ hc hL =>
  have ⟨_, n, v⟩ := decided (cap := cap) (2 ^ 256) (2 ^ 32) fun v => let x := field v.val 0 137
    field x 128 9 = 0 ∧ x % 2 ^ 121 ≠ 0 ∧ (copath (bits spotNo x)).length ≤ 106
  ⟨_, h cap hc, event hL (E := Stalls) n v⟩
end VrfRefine.RotatableRaw
