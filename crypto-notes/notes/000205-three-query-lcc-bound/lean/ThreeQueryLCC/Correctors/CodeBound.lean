import ThreeQueryLCC.Definitions
import ThreeQueryLCC.Correctors.Tame
import ThreeQueryLCC.FixedVectors.Theorem
import Shared.LinearAlgebra.Logb

/-!
# Applying the theorem on fixed vectors to a code (Lemma 8.4)

If each codeword is close to a fixed vector of a tame matrix, and these matrices form a quadratic family, then the code
is small. Tameness gives the bounds on norms that Theorem 7.2 asks for, and the distance of the code keeps the fixed
vectors apart.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Matrix Real
open Finset hiding card
open Fintype (card)

variable {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq A]

/-- The hypothesis of Lemma 8.4. The states of the quadratic family have dimension at most `exp L`. -/
def HasFixedVectors (δ ε L : ℝ) (C : Set (ι → A)) : Prop :=
  ∃ (R : C → Matrix (ι × A) (ι × A) ℝ) (Z : C → ι × A → ℝ), IsQuadratic R L 1 ∧
    ∀ x, IsTame δ (exp (8 * ε)) (R x) ∧ SizeLE (Z x) (1 / 2) ∧ R x *ᵥ (indicator x.1 - Z x) = indicator x.1 - Z x

/-- Subtracting vectors of size `1 / 2` leaves a trace of each position at which two words differ. -/
theorem hammingDist_le (x y : ι → A) {Z Z' : ι × A → ℝ} (hZ : SizeLE Z (1 / 2)) (hZ' : SizeLE Z' (1 / 2)) :
    hammingDist x y ≤ card A * l2Norm (indicator x - Z - (indicator y - Z')) ^ 2 := by
  set d := indicator x - Z - (indicator y - Z') with hd
  rw [l2Norm_sq_real, Fintype.sum_prod_type, Finset.mul_sum, hammingDist, card_filter, Nat.cast_sum]
  refine sum_le_sum fun p _ => ?_
  split_ifs with ne
  · have entry (a : A) : indicator x (p, a) + indicator y (p, a) ≤ |d (p, a)| + |(Z - Z') (p, a)| := by
      refine le_trans ?_ (abs_add_le _ _)
      rw [show d (p, a) + (Z - Z') (p, a) = indicator x (p, a) - indicator y (p, a) by simp [hd]; ring]
      by_cases e : x p = a <;> by_cases e' : y p = a <;> simp_all [indicator]
    have two : 1 + 1 ≤ ∑ a, |d (p, a)| + ∑ a, |(Z - Z') (p, a)| := by
      simpa [sum_add_distrib, indicator] using sum_le_sum fun a (_ : a ∈ univ) => entry a
    have one : 1 ≤ ∑ a, |d (p, a)| := by linarith [hZ.sub hZ' p]
    simpa using (one_le_pow₀ (n := 2) one).trans sq_sum_le_card_mul_sum_sq
  · simpa using mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun a _ => sq_nonneg (d (p, a)))

theorem half_le_log {n : ℝ} (hn : 2 ≤ n) : 1 / 2 ≤ log n := half_lt_log_two.le.trans (log_le_log two_pos hn)

theorem log_mul_le {c n : ℝ} (hc : 1 ≤ c) (hn : 2 ≤ n) : log (c * n) ≤ 2 * c * log n := by
  rw [log_mul (by positivity) (by positivity)]
  nlinarith [half_le_log hn, log_le_sub_one_of_pos (show 0 < c by positivity)]

omit [DecidableEq A] in
theorem two_le_card_div [Nontrivial A] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 2 ≤ card A / δ :=
  (Nat.ofNat_le_cast.2 Fintype.one_lt_card).trans (le_div_self (Nat.cast_nonneg _) hδ hδ1)

/-- The parameters with which we apply Theorem 7.2 are polynomial in `ν exp (ε ν)`. -/
theorem parameters_le : ∃ k : ℕ, ∀ {ν ε : ℝ} {s : ℕ}, 2 ≤ ν → 0 ≤ ε → s ≤ 512 * ν →
    2 * s * (exp (8 * ε) ^ (44 * s) * ν) / (1 / (2 * ν)) ≤ (ν * exp (ε * ν)) ^ k := by
  obtain ⟨k, hk⟩ := exists_nat_ge (44 * 512 * 8 : ℝ)
  refine ⟨k, fun {ν ε s} hν hε hs => ?_⟩
  calc _ = 4 * s * ν ^ 2 * exp (44 * s * 8 * ε) := by rw [← exp_nat_mul]; push_cast; field_simp; ring_nf
    _ ≤ 4 * (512 * ν) * ν ^ 2 * exp (44 * (512 * ν) * 8 * ε) := by gcongr
    _ = 2 ^ 11 * ν ^ 3 * exp (44 * 512 * 8 * (ε * ν)) := by ring_nf
    _ ≤ ν ^ 11 * ν ^ 3 * exp (k * (ε * ν)) := by gcongr
    _ ≤ _ := by
      rw [mul_pow, ← exp_nat_mul, ← pow_add]
      gcongr
      exacts [by linarith, by exact_mod_cast le_trans (by norm_num : (11 + 3 : ℝ) ≤ _) hk]

/-- **Lemma 8.4.** Here `card A / δ` is the paper's `ν`. -/
theorem HasFixedVectors.bits_le : ∃ K : ℕ,
    ∀ {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ} {δ ε L : ℝ} {C : Set (Fin n → A)},
      2 ≤ n → 0 < δ → δ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 4 → Code.DistanceAtLeast C (δ * n) → HasFixedVectors δ ε L C →
      bits C ≤ (card A / δ * exp (ε * (card A / δ))) ^ K * (log n * (log n + L)) := by
  obtain ⟨K, few⟩ := few_fixed_vectors
  obtain ⟨k, parameters⟩ := parameters_le
  refine ⟨k * K + 7, fun {A _ _ _ n δ ε L C} hn hδ hδ1 hε hε4 distance ⟨R, Z, quadratic, h⟩ => ?_⟩
  choose tame small fixed using h
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let := Fintype.ofFinite C
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have hA : (1 : ℝ) ≤ card A := Nat.one_le_cast.2 Fintype.card_pos
  have hν := two_le_card_div (A := A) hδ hδ1
  have hAν : card A ≤ card A / δ := le_div_self (Nat.cast_nonneg _) hδ hδ1
  have frobenius (x) := (tame x).frobeniusNorm_sq_le hδ (exp_pos _).le
  have powers (x) := (tame x).opNorm_pow_le hδ hδ1 (exp_pos _).le
  set ν := card A / δ with ν_eq
  have θ_le : exp (8 * ε) ≤ 2 ^ 4 := by
    rw [← le_log_iff_exp_le (by norm_num), Real.log_pow]
    push_cast
    linarith [half_lt_log_two]
  have short (x : C) : l2Norm ((2 * √n)⁻¹ • (indicator x.1 - Z x)) ≤ 1 := by
    rw [l2Norm_real_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    have := ((sizeLE_indicator x.1).sub (small x)).l2Norm_le
    rw [Fintype.card_fin] at this
    linarith [sqrt_nonneg n]
  have apart (x y : C) (ne : x ≠ y) :
      1 / (2 * ν) ≤ l2Norm ((2 * √n)⁻¹ • (indicator x.1 - Z x) - (2 * √n)⁻¹ • (indicator y.1 - Z y)) := by
    have far := (distance x x.2 y y.2 (Subtype.val_injective.ne ne)).trans (hammingDist_le x.1 y.1 (small x) (small y))
    refine le_of_sq_le_sq ?_ (l2Norm_nonneg _)
    rw [← smul_sub, l2Norm_real_smul, mul_pow, sq_abs, inv_pow, mul_pow, sq_sqrt n.cast_nonneg]
    calc (1 / (2 * ν)) ^ 2 = 1 / (4 * ν) / ν := by field_simp; norm_num
      _ ≤ 1 / (4 * ν) := div_le_self (by positivity) (by linarith)
      _ = (2 ^ 2 * n : ℝ)⁻¹ * (δ * n / card A) := by rw [ν_eq]; field_simp; norm_num
      _ ≤ _ := by gcongr; exact (div_le_iff₀' (by positivity)).2 far
  have bound := few (s := ⌈256 * ν⌉₊) (Λ := exp (8 * ε) ^ (44 * ⌈256 * ν⌉₊) * ν) (Nat.ceil_pos.2 (by positivity))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_exp (by positivity))) (by linarith)) (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) quadratic
    (fun x => (frobenius x).trans (le_trans (by grw [θ_le]; norm_num) (Nat.le_ceil _)))
    (fun x j hj => (powers x j).trans (by gcongr; exact one_le_exp (by positivity)))
    (fun x => by rw [mulVec_smul, fixed]) short apart
  have dimension : log (2 * card (Fin n × A)) ≤ 4 * ν * log n :=
    calc _ = log (2 * card A * n) := by rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring_nf
      _ ≤ 2 * (2 * ν) * log n := (log_mul_le (by linarith) hn').trans (by gcongr)
      _ = _ := by ring
  have nonneg : 0 ≤ log (2 * card (Fin n × A)) := by exact_mod_cast log_natCast_nonneg (2 * card (Fin n × A))
  have hL := quadratic.nonneg
  have hW : ν ≤ ν * exp (ε * ν) := le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
  calc bits C ≤ log (card C) / (1 / 2) := by
        rw [bits, Nat.card_eq_fintype_card, logb]
        exact div_le_div_of_nonneg_left (log_natCast_nonneg _) (by norm_num) half_lt_log_two.le
    _ ≤ ((ν * exp (ε * ν)) ^ k) ^ K * (4 * ν * log n * (4 * ν * log n + 4 * ν * L)) / (1 / 2) := by
        grw [bound]
        gcongr ?_ ^ K * (?_ * (?_ + ?_)) / _
        · exact parameters hν hε (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 256 * ν by positivity)])
        · exact le_mul_of_one_le_left hL (by linarith)
    _ = (ν * exp (ε * ν)) ^ (k * K) * (2 ^ 5 * ν ^ 2) * (log n * (log n + L)) := by rw [pow_mul]; ring
    _ ≤ _ := by
        rw [pow_add, pow_add _ 5 2]
        gcongr
        exact hν.trans hW

end ThreeQueryLCC.Correctors
