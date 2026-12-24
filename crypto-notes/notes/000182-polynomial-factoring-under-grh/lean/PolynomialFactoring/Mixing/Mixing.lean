import PolynomialFactoring.Mixing.Spectrum

/-!
# Mixing (Corollary 11.5)

As in an expander, small eigenvalues make two large sets that are defined from independent parameters intersect like
random sets.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B C D : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] [Coding Ω D] {M : Coloring Ω}
  [M.Short 200 A] [M.Short 200 B] [M.Short 200 C] [M.Short 200 D]

local notation "ν" => grain Ω
local notation "K" => slack Ω

section
variable {X P Q : Finset A}

variable (X P) in
/-- The indicator of a subset `P` of `X`, minus its mean on `X`. -/
def deviation (z : A) : ℝ := (if z ∈ P then 1 else 0) - if z ∈ X then (#P / #X : ℝ) else 0

theorem deviation_eq_zero (sub : P ⊆ X) {z : A} (outside : z ∉ X) : deviation X P z = 0 := by
  rw [deviation, ite_eq_right outside, ite_eq_right fun h => outside (sub h), sub_self]

theorem sum_deviation (sub : Q ⊆ X) : ∑ z ∈ Q, deviation X P z = #(Q ∩ P) - #Q * (#P / #X : ℝ) := by
  simp only [deviation, sum_sub_distrib, sum_ite_mem, inter_eq_left.2 sub, sum_const, nsmul_eq_mul, mul_one]

variable [Fintype A]

theorem sum_univ_deviation (pos : (0 : ℝ) < #X) : ∑ z, deviation X P z = 0 := by
  simp only [deviation, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  linarith only [div_mul_cancel₀ (#P : ℝ) pos.ne']

theorem sum_deviation_sq_le (pos : (0 : ℝ) < #X) (sub : P ⊆ X) : ∑ z, deviation X P z ^ 2 ≤ #P := by
  have square (z : A) :
      deviation X P z ^ 2 = (if z ∈ P then deviation X P z else 0) - (#P / #X : ℝ) * deviation X P z := by
    by_cases inside : z ∈ X
    · rw [deviation, ite_eq_left inside]
      split_ifs <;> ring
    · simp [deviation_eq_zero sub inside]
  rw [sum_congr rfl fun z _ => square z, sum_sub_distrib, ← mul_sum, sum_univ_deviation pos, sum_ite_mem, univ_inter,
    sum_deviation sub, inter_self, mul_zero, sub_zero]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) P.card) (div_nonneg (Nat.cast_nonneg P.card) pos.le)]
end

/-- The intersection has the expected size, up to about `n ^ (5/6)`. -/
theorem card_inter_sub_le [Fintype A] (deep : 2 * rounds Ω ≤ M.depth) {x : A} {base : B} {b : C} {c : D} {Q : Finset A}
    (hQ : M.Invariant (base, c) (· ∈ Q)) (sub : Q ⊆ M.tp x base) (one : M.rk x base = 1)
    (independent : M.rk b (base, c) = M.rk b base) :
    |#(Q ∩ M.tp x (base, b)) - #Q * (#(M.tp x (base, b)) / #(M.tp x base) : ℝ)| ≤ ν ^ 52 := by
  have := @Fintype.ofFinite C (Coding.finite Ω C)
  have := M.grain_pos
  have := M.slack_pos
  have := M.size_pos
  have pos := M.card_tp_pos x base
  -- The deviations of the conjugates of the first set are an invariant family, which has small norm.
  let P (t : C) : Finset A := {z | M.Same (x, base, b) (z, base, t)}
  let f (t : C) (z : A) : ℝ := deviation (M.tp x base) (P t) z
  have hf : M.Invariant base fun p : C × A => f p.1 p.2 := by
    simp only [f, deviation, P]
    invariant [invariant_same_as (M := M) (x, base, b)]
  have inside (t : C) : P t ⊆ M.tp x base := fun z hz => mem_tp.2 (by rearrange (mem_filter.1 hz).2)
  have norm := norm_le_of_balanced deep hf (o := x) (fun t _ => deviation_eq_zero (inside t))
    (fun _ => sum_univ_deviation pos) fun z => if z ∈ Q then 1 else 0
  have few {S : Finset A} (h : S ⊆ M.tp x base) : #S ≤ ν ^ 61 :=
    (Nat.cast_le.2 (card_le_card h)).trans (card_tp_le_grain_pow one)
  have trace : ∑ t, ∑ z, f t z ^ 2 ≤ K * size Ω ^ M.rk b base * ν ^ 61 := by
    have sizes : M.Invariant base fun t => (#(P t) : ℝ) := by
      simp only [P]
      invariant [invariant_same_as (M := M) (x, base, b)]
    have empty (t : C) (h : t ∉ M.tp b base) : P t = ∅ :=
      eq_empty_of_forall_notMem fun z hz => h (mem_tp.2 (by rearrange (mem_filter.1 hz).2))
    refine (sum_le_sum fun t _ => sum_deviation_sq_le pos (inside t)).trans ?_
    rw [sizes.sum_eq_card_mul (a := b) fun t h => by simp [empty t h]]
    exact mul_le_mul (card_le_of_rk_le fun _ h => (mem_tp.1 h).rk_eq.ge) (few (inside b)) (Nat.cast_nonneg _)
      (by positivity)
  have length : ∑ z, (if z ∈ Q then 1 else 0 : ℝ) ^ 2 ≤ ν ^ 61 := le_of_eq_of_le (by simp) (few sub)
  have total := mul_le_mul trace length (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  -- The bound on the average over the conjugates holds for the generic one.
  have error : M.Invariant (base, c) fun t => (∑ z, f t z * if z ∈ Q then 1 else 0) ^ 2 := by invariant
  have markov := error.markov (S := univ) (by invariant) (fun _ _ => sq_nonneg _) (mem_univ b)
  have value : ∑ z ∈ Q, deviation (M.tp x base) (M.tp x (base, b)) z = ∑ z, f b z * if z ∈ Q then 1 else 0 := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    rfl
  rw [← sum_deviation sub, value]
  rw [independent] at markov
  have power := pow_pos M.size_pos (M.rk b base)
  generalize size Ω ^ M.rk b base = N at markov total power
  have absorb : 2 * K ^ 2 ≤ ν ^ 2 := by linarith only [M.slack_pow_le_grain 2, M.mul_grain_pow_le 1 2, M.grain_pos]
  refine abs_le_of_sq_le_sq (le_of_mul_le_mul_right ?_ (mul_pos power (pow_pos M.grain_pos 20))) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right markov (pow_pos M.grain_pos 20).le,
    mul_le_mul_of_nonneg_left norm M.slack_pos.le, mul_le_mul_of_nonneg_left total M.slack_pos.le,
    mul_le_mul_of_nonneg_right absorb (by positivity : 0 ≤ N * ν ^ 122)]

/-- **Corollary 11.5 (Mixing).** Inside a type of rank one, two types of rank one over independent parameters meet in a
set of rank one. -/
theorem mixing (deep : 2 * rounds Ω ≤ M.depth) {x y : A} {base : B} {b : C} {c : D}
    (same : M.Same (x, base) (y, base)) (one : M.rk x base = 1) (hx : M.rk x (base, b) = 1) (hy : M.rk y (base, c) = 1)
    (independent : M.rk b (base, c) = M.rk b base) :
    ∃ z, M.Same (x, base, b) (z, base, b) ∧ M.Same (y, base, c) (z, base, c) ∧ M.rk z (base, b, c) = 1 := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  have := M.grain_pos
  have error := (_root_.abs_le.1 (card_inter_sub_le deep (invariant_tp y (base, c))
    (fun z hz => mem_tp.2 (same.trans (by rearrange mem_tp.1 hz))) one independent)).1
  have expected : ν ^ 57 ≤ #(M.tp y (base, c)) * (#(M.tp x (base, b)) / #(M.tp x base) : ℝ) := by
    rw [← mul_div_assoc, le_div_iff₀ (M.card_tp_pos x base)]
    linarith only [mul_le_mul (grain_pow_le_card_tp hy) (grain_pow_le_card_tp hx) (by positivity) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (card_tp_le_grain_pow one) (pow_pos this 57).le]
  obtain ⟨z, both, generic⟩ := M.exists_lt_rk (base, b, c) (k := 0) (S := M.tp y (base, c) ∩ M.tp x (base, b)) (by
    linarith only [error, expected, M.slack_le_grain, this, M.mul_grain_pow_le 1 52, M.mul_grain_pow_le 52 57])
  have left := mem_tp.1 (mem_inter.1 both).2
  exact ⟨z, left, mem_tp.1 (mem_inter.1 both).1, by ranks only [generic, left.rk_eq.symm.trans hx]⟩

end PolynomialFactoring.Coloring
