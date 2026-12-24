import RefutingSat.Dense.Tests.Layers
import RefutingSat.Spectral.Parities

/-! # Certifying that a random layer expands

The spectral test is applied to `n` times the adjacency matrix, minus its mean. -/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Finset Matrix Spectral

variable {n N : ℕ} [NeZero n] {J : Type} [Fintype J]

theorem card_equation_le : Fintype.card (Fin n × Fin n × F2) ≤ 8 * n ^ 3 := by
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  nlinarith [Nat.mul_le_mul_left (n * n) (NeZero.pos n), Nat.zero_le (n ^ 3)]

theorem len_equation_le : len (Fin n × Fin n × F2) ≤ 8 * n ^ 3 := by
  have := len_fin_le n
  have := Nat.le_self_pow three_ne_zero n
  have := NeZero.pos n
  rw [len_prod, len_prod, len_F2]
  omega

/-- The row that one equation contributes. -/
def centeredRow (third : Bool) (e : Fin n × Fin n × F2) (k : Fin n) : ℝ := n * indicator (neighbor third e = k) - 1

/-- The same row as a matrix, for an equation in the place `ρ`. -/
def centeredMatrix (third : Bool) (ρ : Fin n × J) (e : Fin n × Fin n × F2) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i k => if ρ.1 = i then centeredRow third e k else 0

/-- The trace method applies to these matrices. -/
theorem scattered_centeredMatrix (third : Bool) :
    Scattered (centeredMatrix (n := n) (J := J) third) (2 * n) (Fintype.card J) ∧
      Scattered (fun ρ e => (centeredMatrix (n := n) (J := J) third ρ e)ᵀ) (2 * n) (Fintype.card J) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have bound (e) (k : Fin n) : |centeredRow third e k| ≤ n * indicator (neighbor third e = k) + 1 := by
    have := mul_nonneg n_pos.le (indicator_nonneg (neighbor third e = k))
    rw [centeredRow, abs_le]
    constructor <;> linarith
  have mean (k : Fin n) : ((unif _).ex fun e => n * indicator (neighbor third e = k)) = 1 := by
    rw [Law.ex_const_mul, ex_indicator, pr_unif_comp (law_neighbor third) (· = k), pr_unif_eq, Fintype.card_fin]
    field_simp
  have row (e) : ∑ k : Fin n, |centeredRow third e k| ≤ 2 * n :=
    (sum_le_sum fun k _ => bound e k).trans_eq (by simp [sum_add_distrib, indicator_eq, two_mul])
  have centered (ρ : Fin n × J) (i k) : ((unif _).ex fun e => centeredMatrix third ρ e i k) = 0 := by
    by_cases h : ρ.1 = i
    · simp only [centeredMatrix, of_apply, ite_eq_left h, centeredRow, Law.ex_sub, mean, Law.ex_const, sub_self]
    · simp [centeredMatrix, h]
  have column_eq (ρ : Fin n × J) (e k) : ∑ i, |centeredMatrix third ρ e i k| = |centeredRow third e k| := by
    simp [centeredMatrix, apply_ite abs]
  have row_le (ρ : Fin n × J) (e i) : ∑ k, |centeredMatrix third ρ e i k| ≤ if ρ.1 = i then (2 * n : ℝ) else 0 := by
    by_cases h : ρ.1 = i <;> simp [centeredMatrix, h, row]
  refine ⟨⟨centered, fun ρ e k => ?_, fun k => ?_⟩, fun ρ k i => centered ρ i k, fun ρ e i => ?_, fun i => ?_⟩
  · rw [column_eq]
    exact (single_le_sum (f := fun k => |centeredRow third e k|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans (row e)
  · simp only [column_eq]
    refine (sum_le_card_nsmul _ _ _ fun _ _ => Law.ex_mono _ (bound · k)).trans_eq ?_
    simp only [Law.ex_add, mean, Law.ex_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  · exact (row_le ρ e i).trans (by split_ifs <;> linarith)
  · refine (sum_le_sum fun ρ _ => Law.ex_le_const _ (row_le ρ · i)).trans_eq ?_
    rw [Fintype.sum_prod_type, sum_comm]
    simp [mul_comm]

/-- The test for the condition (Spectrum). Most layers pass it, and a layer that passes expands. -/
theorem exists_expansion_test [Nonempty J] {θ γ δ : ℝ} (sparse : Fintype.card J ≤ n) (θ_pos : 0 < θ)
    (root : 2 * n ≤ δ * θ ^ 5) (many : 400 * θ ≤ γ ^ 2 * Fintype.card J) (room : (8 * n ^ 3) ^ 11 ≤ N) (third : Bool) :
    ∃ Test : Layer (Fin n) J → Prop, Easy N 3 Test ∧ (unif _).pr (¬Test ·) ≤ δ ∧ ∀ L, Test L → L.Mixes γ third := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have d_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have cube := Nat.le_self_pow three_ne_zero n
  have tab : Tabulated (centeredMatrix (n := n) (J := J) third) (2 * n) (8 * n ^ 3) := by
    refine ⟨fun ρ e i k => ?_, le_trans ?_ card_equation_le, card_equation_le, len_equation_le,
      by exact_mod_cast by omega⟩
    · simp only [centeredMatrix, centeredRow, of_apply, indicator]
      split_ifs
      exacts [⟨n - 1, by simp⟩, ⟨-1, by simp⟩, ⟨0, by simp⟩]
    · simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
      exact Nat.mul_le_mul_left n (by omega)
  obtain ⟨Test, easy, likely, sound⟩ := exists_norm_test (t := 5) (δ := δ) (scattered_centeredMatrix third).1
    (scattered_centeredMatrix third).2 tab (by positivity) (Nat.one_le_cast.2 Fintype.card_pos) θ_pos (by omega)
    (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega) room
  refine ⟨Test, easy, likely, fun L passes f => ?_⟩
  have entry (a) : ((∑ ρ, centeredMatrix third ρ (L ρ)) *ᵥ f) a =
      n * Fintype.card J * (((unif J).ex fun j => f (neighbor third (L (a, j)))) - (unif _).ex f) := by
    rw [sum_mulVec, Finset.sum_apply]
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single a fun b ne => by simp [centeredMatrix, ne]]
    have row (e) : ∑ k, centeredRow third e k * f k = n * f (neighbor third e) - ∑ k, f k := by
      simp [centeredRow, sub_mul, indicator_eq]
    simp only [centeredMatrix, of_apply, ite_true, row]
    simp only [sum_eq_card_mul_ex_unif, Law.ex_sub, Law.ex_const_mul, Law.ex_const, Fintype.card_fin]
    ring
  have norm := (l2Norm_mulVec_sq_le _ f).trans (mul_le_mul_of_nonneg_right (sound L passes) (sq_nonneg _))
  simp only [l2Norm_sq_real, entry, mul_pow (n * Fintype.card J : ℝ), ← mul_sum] at norm
  rw [ex_unif (Fin n), ex_unif (Fin n) fun a => f a ^ 2, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_of_mul_le_mul_left (norm.trans ?_) (by positivity)) (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left many (by positivity : 0 ≤ n ^ 2 * Fintype.card J * ∑ a, f a ^ 2)
  push_cast
  linarith

end RefutingSat.Dense
