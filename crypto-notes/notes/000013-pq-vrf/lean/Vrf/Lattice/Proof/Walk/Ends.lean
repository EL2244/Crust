import Vrf.Lattice.Proof.Walk.Space
/-! # Lemma 5 for the scheme's states -/
noncomputable section
namespace Vrf.Lattice.Walk
open Classical Common Vrf.Core Vrf.Streams Streams Finset
open scoped ENNReal
variable {P : Params}

set_option linter.deprecated false in
theorem chanceOf_true {r : ℝ} (h : r ≤ 1) : chanceOf r true = .ofReal r := by
  rw [chanceOf, PMF.bernoulli_apply, cond_true, min_eq_right (by simpa using h)]; rfl
theorem mean_chanceOf (r : ℝ) (g : Bool → ℝ≥0∞) : mean (chanceOf r) g = chanceOf r true * g true + chanceOf r false * g false := by
  rw [mean, tsum_fintype]; simp
variable (P) in
/-- The chance that an end is kept. -/
def keep (y : State P) : ℝ := 1 / ((2 * evenShare P) ^ P.T * P.μ ^ #{j | Odd (y.1 j)})
theorem keep_le (h : Fits P) (y : State P) : keep P y ≤ 1 :=
  div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [half_le h])) (one_le_pow₀ one_le_μ))
    (by have := half_le h; have := one_le_μ (P := P); positivity)
theorem ends_eq : ends P = (withLaw P (wide P)).bind fun y => (chanceOf (keep P y)).map fun k => if k then some y else none := rfl
theorem ends_some (h : Fits P) (y : State P) : ends P (some y) = withLaw P (wide P) y * .ofReal (keep P y) := by
  rw [← mean_ind_eq, ends_eq, mean_bind, mean, tsum_eq_single y, mean_map, mean_chanceOf, chanceOf_true (keep_le h y)]
  · simp [ind]
  · intro y' e
    simp [ind, e]
theorem ends_apply (h : Fits P) (y : State P) :
    ends P (some y) = .ofReal (weight P y / (2 ^ P.T * P.μ ^ #{j | Odd (y.1 j)} * (space h).evenMass)) := by
  have := half_le h
  have := one_le_μ (P := P)
  have := weight_pos y
  have := (space h).evenMass_pos
  rw [ends_some h, (start_eq h).2, ← ENNReal.ofReal_mul (by positivity), keep, mul_pow]
  congr 1; field_simp

theorem attempt_eq (h : Fits P) {S : Secrets P} (s : S.Short P.a) : (space h).attempt (move S) S.norm P.μ =
    (ends P).map (Option.map fun y => (fun j => decide (Odd (y.1 j)), y)) := Math.Edges.option_ext fun ⟨bits, y⟩ => by
  rw [(Math.Edges.ends _ _ _ _ _ _ _ (moves h s)).1, ← mean_ind_eq, mean_map]
  split_ifs with e
  · rw [mean_congr _ fun a _ => ind_congr (p' := a = some y) ?_, mean_ind_eq, ends_apply h]; · rfl
    cases a with
    | none => simp
    | some a => simpa using fun c => by subst c; exact e.symm
  · refine ((mean_ind_eq_zero _ _).2 fun a _ c => e ?_).symm
    cases a with
    | none => simp at c
    | some a => obtain ⟨d, rfl⟩ := Prod.mk.inj (Option.some.inj c); exact d.symm

theorem walkEnds (h : Fits P) : WalkEnds P := ⟨fun y => by
  have := one_le_μ (P := P)
  have := weight_pos y
  have := (space h).evenMass_pos
  rw [ends_apply h, ENNReal.toReal_ofReal (by positivity)]; rfl, fun S s => ext_mean fun g => by
  have a (σ : P.Stream) := congrArg (mean · fun e => g (e.map fun x => (x.2, overBits σ x.1))) (attempt_eq h s)
  simp only [Math.Edges.Space.attempt, mean_bind', mean_pure', mean_map, (start_eq h).1, Option.map_map, Bool.xor_false] at a ⊢
  rw [mean_comm (ends P)]
  refine (mean_congr _ fun y _ => (bitsSwap _ P.T).mean_fill _).trans ((mean_comm ..).trans (mean_congr _ fun σ _ => ?_))
  refine Eq.trans (mean_congr _ fun y _ => mean_congr _ fun c _ => ?_) (a σ)
  have : (fun j => decide (challenge (overBits σ c) j ≠ 0)) = c := funext fun j => by
    rw [challenge_over h.bits]; cases c j <;> simp
  change mean (exactWalk S (challenge (overBits σ c)) y) _ = _
  rw [exactWalk, this]; rfl⟩

theorem fits {P : Params} (h : P.Sized) (μ : P.logμ ≤ 8) : Fits P :=
  ⟨h.table.1, h.table.2.1, μ, by have := h.tests; have := h.stream; omega⟩
theorem fits_sets : Fits cat1 ∧ Fits cat3 ∧ Fits cat5 ∧ Fits tight := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> norm_num [cat1, cat3, cat5, tight]
end Vrf.Lattice.Walk
