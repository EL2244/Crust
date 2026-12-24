import Forrelation.Score.Surplus

/-!
# The score falls whichever way a bit points (Lemma 3.3)

While a bit is free, the choice of points at which to prescribe values can favour either half of the cube. So the score is at
least a lopsided average of the scores of the halves, leaning either way. The surplus is then a budget that pays for the
absolute effect of every bit. This file is the warm-up for `TwoBits`, and nothing else depends on it.
-/

noncomputable section
namespace Forrelation
open Finset

variable {K : Type} [Field K] {n d : ℕ} {q : ℝ}

/-- `w(r) ≥ w₀(r) + w₁(r - 1)`. A function of degree `r` can be any such function on the favoured half, and a multiple of the
indicator of the other half then adds any function of degree `r - 1` there. -/
theorem hilbert_halves_le (P : (Fin (n + 1) → Bool) → K) (i : Fin (n + 1)) (a : Bool) (r : ℕ) :
    hilbert (fun x => P (i.insertNth a x)) r + (if r = 0 then 0 else hilbert (fun x => P (i.insertNth (!a) x)) (r - 1)) ≤
      hilbert P r := by
  let restrict (a : Bool) := LinearMap.funLeft K K (i.insertNth (α := fun _ => Bool) a)
  have lift {v : (Fin n → Bool) → K} {r : ℕ} (low : HasCubeDegreeLE v r) :
      HasCubeDegreeLE (fun x : Fin (n + 1) → Bool => v fun j => x (i.succAbove j)) r :=
    HasDegreeLEIn.comp_affine low fun j => hasCubeDegreeLE_bit (i.succAbove j)
  refine le_of_le_of_eq (add_le_add (Submodule.finrank_mono ?_) ?_) (Submodule.finrank_map_add_finrank_inf_ker (restrict a) _)
  · rintro _ ⟨v, low, rfl⟩
    exact ⟨_, ⟨_, lift low, rfl⟩, funext fun x => by simp [restrict]⟩
  · rcases r with _ | r
    · exact Nat.zero_le _
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le (restrict !a) _)
    rintro _ ⟨v, low, rfl⟩
    refine ⟨_, ⟨⟨_, (lift low).mul (hasCubeDegreeLE_comp_apply (fun c => if c = a then 0 else 1) i), rfl⟩, ?_⟩, ?_⟩ <;>
      exact funext fun x => by simp [restrict]

theorem lopsided_le_score (q_pos : 0 < q) (q_lt : q < 1) (P : (Fin (n + 1) → Bool) → K) (i : Fin (n + 1)) (a : Bool) :
    (score q (fun x => P (i.insertNth a x)) + q * score q fun x => P (i.insertNth (!a) x)) / (1 + q) ≤ score q P := by
  have series {n : ℕ} (P : (Fin n → Bool) → K) := (summable_hilbert q_pos q_lt P).hasSum
  have shifted (P : (Fin n → Bool) → K) :
      HasSum (fun r => q ^ r * (if r = 0 then 0 else hilbert P (r - 1) : ℕ)) (q * ∑' r, q ^ r * hilbert P r) :=
    (hasSum_nat_add_iff' 1).1 (by simpa [pow_succ', mul_assoc] using (series P).mul_left q)
  have le := hasSum_le (fun r => by
    rw [← mul_add, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hilbert_halves_le P i a r)) (by positivity))
    ((series fun x => P (i.insertNth a x)).add (shifted fun x => P (i.insertNth (!a) x))) (series P)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left le (div_nonneg (sub_pos.2 q_lt).le (by positivity)))
  simp only [score, pow_succ]
  field_simp

/-- **Lemma 3.3.** -/
theorem fixing_a_bit_costs : FixingABitCosts := by
  intro K _ n P i q q_pos q_lt s
  have lean (a : Bool) : (s a + q * s !a) / (1 + q) ≤ score q P := lopsided_le_score q_pos q_lt P i a
  rcases abs_choice (s false - s true) with e | e <;> rw [e]
  · exact le_of_eq_of_le (by rw [Bool.not_false]; field_simp; ring) (lean false)
  · exact le_of_eq_of_le (by rw [Bool.not_true]; field_simp; ring) (lean true)

/-- Fix the bits one after another. Each uses up surplus in proportion to its effect on the score, which is within
`d (1 - q)` of its effect on the probability. -/
theorem effects_le_surplus (q_pos : 0 < q) (q_lt : q < 1) {P : (Fin n → Bool) → K} (hP : HasCubeDegreeLE P d) :
    (1 - q) / (1 + q) * (∑ i, |(unif _).ex fun x => accepts P x * bitSign (x i)| - n * (d * (1 - q))) ≤
      score q P - (unif _).ex (accepts P) := by
  have surplus {n : ℕ} {P : (Fin n → Bool) → K} (hP : HasCubeDegreeLE P d) :=
    pr_ne_zero (unif _) P ▸ surplus_is_small K n d P q q_pos q_lt hP
  induction n with
  | zero => simpa using (surplus hP).1
  | succ n ih =>
    let P' (a : Bool) (x : Fin n → Bool) := P (Fin.cons a x)
    have low (a : Bool) : HasCubeDegreeLE (P' a) d :=
      HasDegreeLEIn.comp_affine hP (Fin.cases (HasDegreeLEIn.const (if a then 1 else 0)) hasCubeDegreeLE_bit)
    have halves (φ : (Fin (n + 1) → Bool) → ℝ) :
        (unif _).ex φ = ((unif _).ex (fun x => φ (Fin.cons false x)) + (unif _).ex fun x => φ (Fin.cons true x)) / 2 :=
      (congrArg (·.ex id) (law_finCons φ)).trans (ex_unif_bool _)
    have restricted (a : Bool) (x : Fin n → Bool) : accepts P (Fin.cons a x) = accepts (P' a) x := rfl
    have first : |(unif _).ex fun x => accepts P x * bitSign (x 0)| ≤
        |score q (P' false) - score q (P' true)| / 2 + d * (1 - q) := by
      simp only [halves, restricted, Fin.cons_zero, Law.ex_mul_const, bitSign_false, bitSign_true]
      obtain ⟨_, _⟩ := surplus (low false)
      obtain ⟨_, _⟩ := surplus (low true)
      have := abs_le.1 (le_refl |score q (P' false) - score q (P' true)|)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have others : ∑ i : Fin n, |(unif _).ex fun x => accepts P x * bitSign (x i.succ)| ≤
        (∑ i, |(unif _).ex fun x => accepts (P' false) x * bitSign (x i)| +
          ∑ i, |(unif _).ex fun x => accepts (P' true) x * bitSign (x i)|) / 2 := by
      simp only [halves, restricted, Fin.cons_succ, ← sum_add_distrib, sum_div, abs_div, abs_two]
      gcongr
      exact abs_add_le _ _
    have cost := fixing_a_bit_costs K n P 0 q q_pos q_lt
    simp only [Fin.insertNth_zero'] at cost
    have rate : 0 ≤ (1 - q) / (1 + q) := div_nonneg (sub_pos.2 q_lt).le (by positivity)
    rw [Fin.sum_univ_succ, halves (accepts P), Nat.cast_succ]
    simp only [restricted]
    linarith [ih (low false), ih (low true), mul_le_mul_of_nonneg_left (add_le_add first others) rate]

/-- The bound at level one follows as `q → 1`. -/
theorem level_one_bound : LevelOneBound := by
  intro K _ n d P hP
  have effects : Cube.levelL1 (accepts P) 1 = ∑ i, |(unif _).ex fun x => accepts P x * bitSign (x i)| := by
    simp [Cube.levelL1, powersetCard_one, Cube.coeff, Cube.chi]
  refine effects.trans_le (le_of_forall_pos_le_add fun ε pos => ?_)
  obtain ⟨δ, δ_pos, δ_lt, small⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ n * (d * δ) ≤ ε := by
    have : (0 : ℝ) ≤ n * d := by positivity
    refine ⟨ε / (n * d + ε + 1), by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_⟩
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_pos pos pos]
  have budget := (effects_le_surplus (sub_pos.2 δ_lt) (sub_lt_self 1 δ_pos) hP).trans
    (pr_ne_zero (unif _) P ▸ surplus_is_small K n d P _ (sub_pos.2 δ_lt) (sub_lt_self 1 δ_pos) hP).2
  rw [sub_sub_cancel, div_mul_eq_mul_div, div_le_iff₀ (by linarith), mul_right_comm, mul_comm δ] at budget
  linarith [le_of_mul_le_mul_right budget δ_pos, mul_nonneg d.cast_nonneg δ_pos.le]

end Forrelation
