import RealLDC.Hypergraph.Orthogonal
import RealLDC.Hypergraph.Targets
import RealLDC.Statements

/-!
# Proof of the theorem on hypergraphs (Section 9)

Cut the edges into blocks, shrink the common directions, and estimate in two ways how much of a target lies in the
components of its edge. Pythagoras says that it is usually at least a quarter. For the orthogonal targets of a code, Bessel
says that it is small, unless the components have about as many directions as a block has edges.
-/

noncomputable section

namespace RealLDC

open Finset Matrix Real
open scoped BigOperators ComplexOrder MatrixOrder

variable {𝔽 V E : Type} [RCLike 𝔽] [Fintype V] [Fintype E] {k q D ℓ : ℕ} {μ Δ κ b : ℝ}

/-- Inequality (9.3). If the components are nearly orthogonal, and half of a unit vector lies in their sum, then the
amounts that lie in each add up to a quarter. -/
theorem quarter_le_sum_quad {S : Finset (Fin q) → Mat 𝔽 k} (hS : ∀ I, (S I).PosSemidef)
    (orthogonal : ∑ I, ∑ J, overlap S I J ≤ 1 / 4) {x : EuclideanSpace 𝔽 (Fin k)} (unit : ‖x‖ = 1)
    (half : ∀ M : Mat 𝔽 k, M.PosDef → ∑ i, S {i} ≤ M → quad M⁻¹ x ≤ 1 / 2) : 1 / 4 ≤ ∑ I, quad (Y S I) x := by
  have singles : ∑ i, S {i} ≤ 1 + ∑ I, S I := by
    rw [← sum_image (f := S) fun i _ j _ e => singleton_injective e]
    exact le_add_of_nonneg_of_le zero_le_one (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun I _ _ => (hS I).nonneg)
  have amount := quad_mono (one_sub_inv_le_sum_Y hS orthogonal) x
  rw [quad_sub, quad_one, unit, quad_smul, quad_sum] at amount
  linarith [half _ (PosDef.one.add_posSemidef (posSemidef_sum _ fun I _ => hS I)) singles]

/-- **Theorem 4.1,** for any parameters that meet the needs of the lemmas. -/
theorem TargetHypergraph.bound [Nonempty E] (H : TargetHypergraph 𝔽 V E k q D μ) (hμ : 0 ≤ μ)
    (hΔ : 1 < Δ) (hq : 10 * q ≤ √√Δ) (degree : Δ * Fintype.card V ≤ Fintype.card E)
    (hκ : q * κ * (2 ^ q * log (Fintype.card E)) ≤ log Δ / 40) (long : LongEnough κ (Fintype.card E) ℓ)
    (hb : 1 ≤ b) (hb' : 64 * 4 ^ q * (q * D) ≤ b) :
    7 / 40 ≤ (μ + 1 / √Δ) * (q * D * allowed b ℓ q) := by
  obtain ⟨v, hv⟩ := H.exists_listing
  -- Cut the edges into blocks that expand (Lemma 5.1).
  obtain ⟨P, nested, large, expands⟩ := exists_partitions v long.pos.le (by linarith [long.small]) hΔ hq degree hκ
  -- Starting from the subspaces at the vertices, shrink the common directions (Lemma 7.1).
  obtain ⟨W, psd, rank, half⟩ := H.exists_vertex_matrices hv
  obtain ⟨S, single, h⟩ := exists_shrinking nested.mono (allowed_pos (ℓ := ℓ) hb) allowed_one (allowed_mono hb)
    (fun i σ => psd (v i σ)) (fun i => (nested.vertex i).comp W) fun i σ => rank (v i σ)
  -- By the walk (Lemma 6.1), the components of most edges are nearly orthogonal.
  have orthogonal := h.pr_nearly_orthogonal nested.mono expands long hb (by positivity) hb'
  -- The amount of a target in the component of `I`, counted only if the blocks of its edge are large.
  let amount (I σ) := if ∀ i, √Δ ≤ #(block (P {i}) σ) then quad (Y (S σ) I) (H.target σ) else 0
  have hY (I σ) := posSemidef_Y (h.posSemidef σ) I
  have root : 0 < √Δ := sqrt_pos.2 (by linarith)
  -- Pythagoras (Lemma 8.1) bounds it from below.
  have lower : (ℙ σ : E, (∀ i, √Δ ≤ #(block (P {i}) σ)) ∧ ∑ I, ∑ J, overlap (S σ) I J ≤ 1 / 4) ≤
      𝔼 σ, 4 * ∑ I, amount I σ := by
    rw [← ex_unif_eq_expect]
    refine Law.pr_le_ex _ (fun σ => mul_nonneg (by norm_num) (sum_nonneg fun I _ => ?_)) fun σ good => ?_
    · exact ite_nonneg (quad_nonneg (hY I σ) _) le_rfl
    · have := quarter_le_sum_quad (h.posSemidef σ) good.2 (H.norm_target σ) (by simpa only [single] using half σ)
      simp only [amount, ite_eq_left good.1]
      linarith
  -- Bessel bounds it from above.
  have upper (I) : 𝔼 σ, amount I σ ≤ (μ + 1 / √Δ) * 𝔼 σ, tr (Y (S σ) I) := by
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [amount, Y, T, h.empty, quad]
    refine (expect_le_expect fun σ _ => ?_).trans (H.expect_quad_target_le hμ (fun σ => (hv σ _).2 ⟨i, rfl⟩)
      (nested.vertex i) (hY I) ((h.const_Y nested.mono I).mono (nested.mono (singleton_subset_iff.2 hi))) root)
    by_cases all : ∀ i, √Δ ≤ #(block (P {i}) σ)
    · exact (ite_eq_left all).trans_le (ite_eq_left (all i)).ge
    · exact (ite_eq_right all).trans_le (ite_nonneg (quad_nonneg (hY I σ) _) le_rfl)
  rw [← mul_expect, expect_sum_comm] at lower
  calc (7 / 40 : ℝ) ≤ ∑ I, 𝔼 σ, amount I σ := by linarith [(Law.le_pr_and _ _ _).trans lower]
    _ ≤ (μ + 1 / √Δ) * ∑ I, 𝔼 σ, tr (Y (S σ) I) := (sum_le_sum fun I _ => upper I).trans (Finset.mul_sum _ _ _).ge
    _ ≤ _ := mul_le_mul_of_nonneg_left h.total (by positivity)

/-! ## The paper's parameters -/

/-- If the degree is too small for (5.1), the theorem holds anyway. -/
private theorem sqrt_le_of_small_degree (hq : 2 ≤ q) (hD : 1 ≤ D) (small : √√Δ < 10 * q) : √Δ ≤ 64 * q * 4 ^ q * D := by
  have pow : 2 * q ≤ 4 ^ q := by simpa [pow_mul] using (Nat.lt_two_pow_self (n := 2 * q)).le
  have : (10 * q) ^ 2 ≤ 64 * q * 4 ^ q * D :=
    le_trans (by nlinarith only [pow, hq]) (Nat.le_mul_of_pos_right _ hD)
  exact ((sqrt_le_left (by positivity)).1 small.le).trans (by exact_mod_cast this)

private theorem longEnough_ceil {N : ℝ} (hq : 2 ≤ q) (hN : 4 ≤ N) (hΔ : 1 < Δ) (le : Δ ≤ N)
    (hκ : κ = 1 / (40 * q * 2 ^ q) * (logb 2 Δ / logb 2 N)) : LongEnough κ N ⌈10 / κ * logb 2 (logb 2 N / κ)⌉₊ := by
  have const : (320 : ℝ) ≤ 40 * q * 2 ^ q := by
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 40 hq) (Nat.pow_le_pow_right two_pos hq)
  have logN : 0 < logb 2 N := by linarith [two_le_logb hN]
  have ratio := div_pos (logb_pos one_lt_two hΔ) logN
  refine ⟨hκ ▸ mul_pos (one_div_pos.2 (by linarith)) ratio, ?_, hN, Nat.le_ceil _⟩
  rw [hκ, ← mul_one (1 / 320)]
  exact mul_le_mul (one_div_le_one_div_of_le (by norm_num) const)
    ((div_le_one logN).2 (logb_two_le_logb_two (by linarith) le)) ratio.le (by norm_num)

/-- **Theorem 4.1.** -/
theorem hypergraph_bound : HypergraphBound := by
  intro 𝔽 _ V E _ _ k q D μ Δ H N κ ℓ b hq hD hμ hN hΔ degree
  have q0 : 0 < q := by omega
  have hb : 1 ≤ b := by simp only [b]; exact_mod_cast (show 0 < 64 * q * 4 ^ q * D by positivity)
  have root : 0 < √Δ := sqrt_pos.2 (by linarith)
  rcases lt_or_ge √√Δ (10 * q) with small | large
  · exact le_add_of_nonneg_of_le hμ (one_div_le_one_div_of_le root
      ((sqrt_le_of_small_degree hq hD small).trans (le_self_pow₀ hb (by positivity))))
  have : Nonempty E := Fintype.card_pos_iff.1 (Nat.cast_pos.1 (show 0 < N by linarith))
  have hV : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun zero => by
    rw [zero, Nat.cast_zero, div_zero] at degree; linarith)
  have hκ : q * κ * (2 ^ q * log N) = log Δ / 40 := by
    have := log_pos (show 1 < N by linarith)
    have := log_two_pos
    simp only [κ, ← log_div_log]
    field_simp
  have long : LongEnough κ N ℓ := longEnough_ceil hq hN hΔ (degree.trans (div_le_self (by linarith) hV)) rfl
  have bound := H.bound hμ hΔ large ((le_div_iff₀ (by linarith)).1 degree) hκ.le long hb (le_of_eq (by simp only [b]; ring))
  have slack : 64 * (q * D) ≤ b := by
    linarith [show b = 4 ^ q * (64 * (q * D)) by simp only [b]; ring,
      le_mul_of_one_le_left (show (0 : ℝ) ≤ 64 * (q * D) by positivity) (one_le_pow₀ (n := q) (show (1 : ℝ) ≤ 4 by norm_num))]
  have hA := allowed_pos (ℓ := ℓ) hb q
  rw [← mul_allowed, div_le_iff₀ (mul_pos (by linarith) hA)]
  linarith [mul_le_mul_of_nonneg_left slack (show 0 ≤ (μ + 1 / √Δ) * allowed b ℓ q by positivity)]

end RealLDC
