import WorstCaseCodes.Reduction.Martingale
import WorstCaseCodes.Reduction.Notions

/-!
# Reading one bit of the error (Lemma 3.10, Steps 4 and 5)

A recipe is *steady* if its second moment is noticeable and hardly grows with the next layer. The unknown error `y` is used
as that layer. For a typical `y`, the readings with and without it agree more often than not, while flipping `y i` flips the
second reading and leaves the first alone. So the majority of many comparisons is a partial detector.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset Matrix

variable {h : ℕ} {P : Params h}

namespace Params

theorem one_div_precision : (1 / P.precision : ℝ) = P.α ^ 2 * P.ω ^ h / 16 := by
  simp only [precision, α, ω, Nat.cast_mul, Nat.cast_pow, _root_.one_div_pow]
  ring

theorem samples_pos : 0 < P.samples := Nat.succ_pos _

namespace InRange
variable (hP : P.InRange)
include hP

theorem J_pos : 0 < P.J := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) hP.N_pos

theorem layers_mono {l l' : Fin (h + 1)} (le : l ≤ l') : P.layers l ≤ P.layers l' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP.N_pos le)

theorem J_le_layers (l : Fin (h + 1)) : P.J ≤ P.layers l := Nat.le_mul_of_pos_right _ (Nat.pow_pos hP.N_pos)

theorem nonempty_choice : Nonempty P.Choice :=
  ⟨0, ⟨0, hP.m_pos⟩, ⟨0, hP.n_pos⟩, ⟨0, hP.J_pos⟩, ⟨0, hP.J_pos.trans_le (hP.J_le_layers _)⟩⟩

theorem precision_pos : 0 < P.precision := by have := hP.A_pos; have := hP.N_pos; unfold precision; positivity

theorem ω_pow_le {l l' : ℕ} (le : l ≤ l') : P.ω ^ l' ≤ P.ω ^ l :=
  pow_le_pow_of_le_one hP.ω_pos.le (by linarith [hP.ω_small]) le

/-- There are enough samples for a vote to follow a bias of `α² / 16`. -/
theorem pr_majority_le {μ : Law F2} (biased : P.α ^ 2 / 16 ≤ bias μ) :
    (majority fun _ : Fin P.samples => μ).pr (· = 1) ≤ P.ω ^ h := by
  have := hP.α_pos
  have := hP.ω_pos
  have := hP.n_pos
  have := hP.nonempty_choice
  have enough : P.precision ^ 2 ≤ P.samples := by
    have := Nat.le_mul_of_pos_left (P.precision ^ 2)
      (Nat.mul_pos (by positivity : 0 < 3 * P.n * (P.rounds + 1)) (Fintype.card_pos (α := P.Choice)))
    unfold samples
    omega
  have pos : (0 : ℝ) < P.precision := Nat.cast_pos.2 hP.precision_pos
  calc _ ≤ 1 / (P.samples * (P.α ^ 2 / 16) ^ 2) := pr_majority_eq_one_le μ samples_pos (by positivity) biased
    _ ≤ 1 / ((P.precision : ℝ) ^ 2 * (P.α ^ 2 / 16) ^ 2) := by gcongr; exact_mod_cast enough
    _ = (1 / P.precision) ^ 2 / (P.α ^ 2 / 16) ^ 2 := by field_simp
    _ = P.ω ^ (h * 2) := by rw [one_div_precision, pow_mul]; field_simp
    _ ≤ P.ω ^ h := hP.ω_pow_le (by omega)

/-- The error seldom meets a given light word. -/
theorem pr_dotProduct_le {e : Str P.n} (light : hammingNorm e ≤ 2 * P.w) : (P.noise.pr fun y => y ⬝ᵥ e ≠ 0) ≤ P.ω :=
  calc _ ≤ P.noise.pr fun y => ∃ i ∈ ({i | e i ≠ 0} : Finset _), y i = 1 := Law.pr_mono _ fun y meets => by
        obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero meets
        exact ⟨i, by simpa using right_ne_zero_of_mul hi, F2.eq_one_of_ne_zero (left_ne_zero_of_mul hi)⟩
    _ ≤ hammingNorm e * P.η := Law.pr_exists_mem_le_card_mul _ _ fun i _ => (hP.pr_noise_apply i).le
    _ ≤ P.ω := (mul_le_mul_of_nonneg_right light P.η_nonneg).trans hP.sparse

end InRange

/-- The decoder tests whether a word is light in whole numbers. -/
theorem light_iff (e : Str P.n) : hammingNorm e ≤ 2 * P.w ↔ hammingNorm e * grid P.n P.m P.T ≤ 2 * P.rate * P.n := by
  rw [show 2 * P.w = 2 * P.rate * P.n / grid P.n P.m P.T by rw [w, η, rateOf]; ring, le_div_iff₀ (Nat.cast_pos.2 P.grid_pos)]
  norm_cast

end Params

namespace Recipe
variable (R : Recipe P) (solver : Solver P.k P.m)

/-- The martingale of Lemma 3.9 for this recipe. Its function `D` is the bias of the probe. -/
def layered : Layered (Str P.n) where
  Y := R.inside
  Y' := R.outside
  J := P.J
  J' := R.J'
  D z := R.remainder.ex fun v => bias (R.probe solver (P.sumOf R.e (z + v)))

/-- The inequalities (3.8), with the slack `c`. A failure gives them with `c = 1`, and sampling confirms them with
`c = 3`. -/
structure Steady (c : ℝ) : Prop where
  usable : R.Usable
  signal : P.α ^ 2 ≤ c * (R.layered solver).V R.p R.q
  inside : (R.layered solver).V (R.p + 1) R.q ≤ (1 + c * P.ω) * (R.layered solver).V R.p R.q
  outside : (R.layered solver).V (R.p + 1) (R.q + 1) ≤ (1 + c * P.ω ^ (R.level.val + 1)) * (R.layered solver).V (R.p + 1) R.q

theorem Usable.level_lt {R : Recipe P} (usable : R.Usable) : R.level.val < h := Fin.val_lt_last usable.2.2.1

/-! ## What the samples measure -/

/-- An error that misses the practice error can be added to a sum through `G y` alone. -/
theorem bias_reading (p q : ℕ) {y : Str P.n} (misses : y ⬝ᵥ R.e = 0) (z : Str P.n) :
    bias (R.reading solver p q (P.G *ᵥ y) z) = (R.layered solver).M p q (z + y) := by
  rw [reading, bias_bind, add_ex]
  refine Law.ex_congr _ fun v => Law.ex_congr _ fun v' => congrArg (fun row => bias (R.probe solver row)) ?_
  rw [show z + y + v + v' = z + (v + v') + y by abel]
  simp only [Params.sumOf, Prod.mk_add_mk, mulVec_add _ _ y, add_dotProduct _ y, misses]

theorem bias_reading_zero (p q : ℕ) (z : Str P.n) : bias (R.reading solver p q 0 z) = (R.layered solver).M p q z := by
  simpa using R.bias_reading solver p q (zero_dotProduct R.e) z

theorem bias_agreement (p q : ℕ) : bias (R.agreement solver p q) = (R.layered solver).V p q := by
  simp only [agreement, bias_bind, bias_add, bias_reading_zero, ← sq]
  rfl

theorem bias_comparison {y : Str P.n} (misses : y ⬝ᵥ R.e = 0) :
    bias (R.comparison solver (P.G *ᵥ y)) = (R.layered solver).T R.p R.q y := by
  simp only [comparison, bias_bind, bias_add, bias_reading_zero, R.bias_reading solver _ _ misses]
  rfl

/-! ## Step 4: the partial detector is odd -/

/-- Adding the position to the sum is the same as flipping the probe's own coin. -/
theorem probe_flip (z : P.Row) : R.probe solver (z + (fun a => P.G a R.i, 0)) = (R.probe solver z).map (· + 1) := by
  have cancel : ∀ x g c : F2, x + g + (c + 1) * g = x + c * g := by decide
  have same (c : F2) : z + (fun a => P.G a R.i, 0) + (fun a => (c + 1) * P.G a R.i, 0) = z + (fun a => c * P.G a R.i, 0) :=
    Prod.ext (funext fun _ => cancel ..) (add_zero _)
  have flip_coin (f : F2 → Law F2) : (unif F2).bind f = (unif F2).bind fun c => f (c + 1) := by
    rw [← law_bind (· + 1), law_add_right]
  rw [probe, probe, flip_coin, Law.bind_map]
  refine Law.bind_congr _ fun c => ?_
  rw [same, Law.map_map]
  exact Law.map_congr _ fun b => (add_assoc b c 1).symm

theorem oddAt_detect : P.OddAt (R.detect solver) R.i := fun u => by
  have reading (p q z) : R.reading solver p q (u + fun a => P.G a R.i) z = (R.reading solver p q u z).map (· + 1) := by
    simp only [reading, Law.bind_map, ← probe_flip, add_assoc, Prod.mk_add_mk, add_zero]
  have comparison : R.comparison solver (u + fun a => P.G a R.i) = (R.comparison solver u).map (· + 1) :=
    Law.ext' fun φ => by simp only [comparison, reading, Law.ex_bind, Law.ex_map, add_ex, add_assoc]
  rw [detect, comparison, majority_flip (M := P.samples) ⟨_, rfl⟩, detect]

/-! ## Step 5: its two kinds of mistakes -/

/-- The part of a word that lies in the weak spot. -/
def weakPart (y : Str P.n) : Str P.n := fun i => if i ∈ R.weak then y i else 0

/-- The error is a layer inside the weak spot plus an independent layer outside. -/
theorem pr_noise_eq (E : Str P.n → Str P.n → Prop) :
    (P.noise.pr fun y => E (R.weakPart y) y) = (R.inside.prod R.outside).pr fun y => E y.1 (y.1 + y.2) := by
  have split : P.noise = R.inside + R.outside := by
    rw [inside, outside, pi_add]
    exact congrArg Law.pi (funext fun i => by split_ifs <;> simp)
  rw [split]
  refine (R.inside.prod R.outside).pr_congr_support (E := fun y => E (R.weakPart (y.1 + y.2)) (y.1 + y.2)) fun y hy => ?_
  simp only [Law.mem_support_prod, inside, outside, Law.mem_support_pi] at hy
  suffices R.weakPart (y.1 + y.2) = y.1 by rw [this]
  funext i
  by_cases hi : i ∈ R.weak
  · simpa [weakPart, hi, zero_def] using hy.2 i
  · simpa [weakPart, hi, zero_def, eq_comm] using hy.1 i

/-- Markov's inequality for the square of a difference. -/
private theorem pr_drop_le {Ω : Type} (μ : Law Ω) (f g : Ω → ℝ) {x bound : ℝ} (hx : 0 < x)
    (moment : (μ.ex fun a => (f a - g a) ^ 2) ≤ bound * x ^ 2) : (μ.pr fun a => f a < g a - x) ≤ bound :=
  calc _ ≤ μ.pr fun a => x ^ 2 ≤ (f a - g a) ^ 2 := μ.pr_mono fun a drop => by nlinarith
    _ ≤ bound := (μ.pr_ge_le (fun _ => sq_nonneg _) (pow_pos hx 2)).trans ((div_le_iff₀ (pow_pos hx 2)).2 moment)

variable {R solver}

theorem Steady.V_pos (steady : R.Steady solver 3) (hP : P.InRange) : 0 < (R.layered solver).V R.p R.q := by
  linarith [steady.signal, pow_pos hP.α_pos 2]

/-- The errors in the weak spot halve the correlation with probability `O(ω)`. -/
theorem Steady.pr_inside_le (steady : R.Steady solver 3) (hP : P.InRange) :
    letI L := R.layered solver
    (P.noise.pr fun y => L.T₁ R.p R.q (R.weakPart y) < L.V R.p R.q - L.V R.p R.q / 2) ≤ 12 * P.ω := by
  have pos := steady.V_pos hP
  refine (R.pr_noise_eq fun y _ => (R.layered solver).T₁ R.p R.q y < _).trans_le (pr_drop_le _ _ _ (half_pos pos) ?_)
  simp only [Law.ex_prod, Law.ex_const]
  refine ((R.layered solver).ex_sq_T₁_sub_le R.p.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left steady.inside pos.le]

/-- The errors outside, which are one layer among many more, spoil it only with probability `O(ωˡ⁺¹)`. -/
theorem Steady.pr_outside_le (steady : R.Steady solver 3) (hP : P.InRange) :
    letI L := R.layered solver
    (P.noise.pr fun y => L.T R.p R.q y < L.T₁ R.p R.q (R.weakPart y) - L.V R.p R.q / 4) ≤ 50 * P.ω ^ (R.level.val + 1) := by
  have pos := steady.V_pos hP
  refine (R.pr_noise_eq fun y' y => (R.layered solver).T R.p R.q y < (R.layered solver).T₁ R.p R.q y' - _).trans_le
    (pr_drop_le _ _ _ (by positivity) (((R.layered solver).ex_sq_T_sub_le steady.usable.2.2.2).trans ?_))
  have next : (R.layered solver).V (R.p + 1) R.q ≤ 50 / 48 * (R.layered solver).V R.p R.q :=
    steady.inside.trans (mul_le_mul_of_nonneg_right (by linarith [hP.ω_small]) pos.le)
  linarith [mul_le_mul_of_nonneg_left steady.outside pos.le,
    mul_le_mul_of_nonneg_left next (mul_pos pos (pow_pos hP.ω_pos (R.level.val + 1))).le]

/-- **A steady recipe gives a partial detector** for the next level of its position. -/
theorem Steady.isPartialDetector (steady : R.Steady solver 3) (hP : P.InRange) (covers : ∀ i ∉ R.weak, R.e i = 0) :
    P.IsPartialDetector (R.detect solver) R.weak R.i (R.level.val + 1) := by
  let L := R.layered solver
  let E (y : Str P.n) := y ⬝ᵥ R.e ≠ 0 ∨ L.T₁ R.p R.q (R.weakPart y) < L.V R.p R.q - L.V R.p R.q / 2
  refine ⟨R.oddAt_detect solver, E, fun y y' agree => ?_, ?_, ?_⟩
  · have part : R.weakPart y = R.weakPart y' := funext fun i => ite_congr rfl (agree i) fun _ => rfl
    have product : y ⬝ᵥ R.e = y' ⬝ᵥ R.e := sum_congr rfl fun i _ => by
      by_cases hi : i ∈ R.weak
      · rw [agree i hi]
      · rw [covers i hi, mul_zero, mul_zero]
    simp only [E, part, product]
  · refine (Law.pr_or_le _ _ _).trans ((add_le_add (hP.pr_dotProduct_le ((Params.light_iff _).2 steady.usable.1))
      (steady.pr_inside_le hP)).trans_eq (by ring))
  · have typical (y : Str P.n) (kept : ¬L.T R.p R.q y < L.T₁ R.p R.q (R.weakPart y) - L.V R.p R.q / 4) :
        ((R.detect solver (P.G *ᵥ y)).pr fun b => b = 1 ∧ ¬E y) ≤ P.ω ^ h := by
      by_cases hE : E y
      · simpa only [hE, not_true, and_false, Law.pr_false] using (pow_pos hP.ω_pos h).le
      obtain ⟨misses, inside⟩ := not_or.1 hE
      refine (Law.pr_mono _ fun _ => And.left).trans (hP.pr_majority_le ?_)
      rw [R.bias_comparison solver (not_not.1 misses)]
      linarith [steady.signal, steady.V_pos hP]
    refine (P.noise.ex_le_add_pr (pow_pos hP.ω_pos h).le (fun _ => Law.pr_le_one _ _) typical).trans ?_
    linarith [steady.pr_outside_le hP, hP.ω_pow_le (l := R.level.val + 1) steady.usable.level_lt]

end Recipe
end WorstCaseCodes
