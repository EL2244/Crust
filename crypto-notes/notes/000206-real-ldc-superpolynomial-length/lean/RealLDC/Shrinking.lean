import RealLDC.Shrinking.Flow
import RealLDC.Shrinking.Minimum

/-!
# Shrinking the common directions (Section 7)

At a minimum of `Ψ`, no direction has a large share in a block, or we would shrink it further. Every direction that has
been shrunk has the full share, or we would shrink it less. The shares are passed up from the single queries like a
flow, so few directions have been shrunk.
-/

noncomputable section

namespace RealLDC

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder

variable {𝔽 E : Type} [RCLike 𝔽] [Fintype E] {k q : ℕ} {P : Finset (Fin q) → Setoid E}
  {α : Finset (Fin q) → ℝ} {S₀ S : E → Finset (Fin q) → Mat 𝔽 k} {I K : Finset (Fin q)}

namespace MinimizesΨ

/-- One term of (7.4): nothing is gained by shrinking a direction `x` further in the block of `σ`. -/
theorem avg_Y_le (h : MinimizesΨ P α S₀ S) (mono : Monotone P) (hα : ∀ I, 0 < α I) (hK : 2 ≤ #K) (hI : I ⊂ K) (σ : E) :
    avg (P K) (fun τ => Y (S τ) I) σ ≤ (α K / α I) • (T (S σ) K)⁻¹ := by
  classical
  have hY (I τ) := posSemidef_Y (h.posSemidef τ) I
  refine le_of_quad_le (posSemidef_avg (hY I) _ _).isHermitian
    ((posDef_T (h.posSemidef σ) K).inv.isHermitian.real_smul _) fun x => ?_
  let Z (τ : E) : Mat 𝔽 k := if τ ∈ block (P K) σ then vecMulVec x (star x) else 0
  have hZ (τ) : (Z τ).PosSemidef := by simp only [Z]; split_ifs; exacts [posSemidef_vecMulVec_self_star x, .zero]
  have cZ : ConstOnBlocks (P K) Z := fun τ τ' e => if_congr
    (by simpa using ⟨Setoid.trans' _ (Setoid.symm' _ e), Setoid.trans' _ e⟩) rfl rfl
  have test (F : E → Mat 𝔽 k) : 𝔼 τ, tr (F τ * Z τ) = #(block (P K) σ) / Fintype.card E * quad (avg (P K) F σ) x := by
    have := (card_block_pos (P K) σ).ne'
    simp only [Z, mul_ite, mul_zero, apply_ite tr, tr_zero, ← quad_eq_tr, Fintype.expect_eq_sum_div_card,
      Fintype.sum_ite_mem, avg_eq_smul_sum, quad_smul, quad_sum]
    field_simp
  have order := (single_le_sum (f := fun I => α I * 𝔼 τ, tr (Y (S τ) I * Z τ))
    (fun I _ => mul_nonneg (hα I).le (expect_nonneg fun τ _ => tr_mul_nonneg (hY I τ) (hZ τ)))
    (mem_filter.2 ⟨mem_univ I, hI⟩)).trans
    (h.first_order hK (fun τ => (hZ τ).isHermitian) cZ fun τ t ht => (h.posSemidef τ K).add ((hZ τ).smul ht.1.le))
  rw [test, test, ((h.const_T mono K).comp (·⁻¹)).avg_eq, mul_left_comm (α I), mul_left_comm (α K)] at order
  rw [quad_smul, div_mul_eq_mul_div, le_div_iff₀' (hα I)]
  exact le_of_mul_le_mul_left order (div_pos (card_block_pos _ _) ((card_block_pos (P K) σ).trans_le (card_block_le _ _)))

/-- Half of equation (7.5): nothing is gained by scaling the matrix of `K` down. -/
theorem count_le (h : MinimizesΨ P α S₀ S) (hK : 2 ≤ #K) :
    α K * 𝔼 σ, tr (B (S σ) K * Y (S σ) K) ≤ ∑ I with I ⊂ K, α I * 𝔼 σ, tr (Y (S σ) I * S σ K) := by
  have order := h.first_order hK (Z := fun σ => -S σ K) (fun σ => (h.posSemidef σ K).isHermitian.neg)
    ((h.const K).comp (-·)) fun σ t ht => by
      simpa [sub_eq_add_neg, add_smul] using (h.posSemidef σ K).smul (sub_nonneg.2 ht.2.le)
  simpa only [mul_neg, tr_neg, expect_neg_distrib, sum_neg_distrib, neg_le_neg_iff, B_mul_Y (h.posSemidef _),
    tr_mul_comm (T _ K)⁻¹] using order

/-- The weighted numbers of directions are a flow, which enters only where `S₀` is not zero. -/
theorem isFlow (h : MinimizesΨ P α S₀ S) (hα : ∀ I, 0 < α I) :
    IsFlow (φ := fun I K => α I * 𝔼 σ, tr (Y (S σ) I * S σ K))
      (enters := fun I => α I * 𝔼 σ, ((S₀ σ I).rank : ℝ))
      (through := fun I => α I * 𝔼 σ, tr (B (S σ) I * Y (S σ) I))
      (absorbed := fun I => α I * 𝔼 σ, tr (Y (S σ) I)) := by
  have weighted (I) {f : E → ℝ} (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ α I * 𝔼 σ, f σ :=
    mul_nonneg (hα I).le (expect_nonneg fun σ _ => hf σ)
  have nonneg (I K) := weighted I fun σ => tr_mul_nonneg (posSemidef_Y (h.posSemidef σ) I) (h.posSemidef σ K)
  have enters (I) := weighted I fun σ => Nat.cast_nonneg (S₀ σ I).rank
  refine ⟨nonneg, enters, fun I => weighted I fun σ => tr_nonneg (posSemidef_Y (h.posSemidef σ) I), fun K => ?_, fun I => ?_⟩
  · rcases le_or_gt #K 1 with hK | hK
    · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => ?_) (hα K).le)
        (sum_nonneg fun I _ => nonneg I K)
      exact h.given σ K hK ▸ tr_B_mul_Y_le_rank (h.posSemidef σ) K
    · exact le_add_of_nonneg_of_le (enters K) (h.count_le hK)
  · simp only [B, add_mul, one_mul, Finset.sum_mul, tr_add, tr_sum, expect_add_distrib, expect_sum_comm, mul_add,
      Finset.mul_sum, tr_mul_comm (Y _ I)]

end MinimizesΨ

/-- The conclusions of Lemma 7.1. A set of `s` queries may have `d * A s` directions. -/
structure IsShrinking (P : Finset (Fin q) → Setoid E) (A : ℕ → ℝ) (d : ℝ) (S : E → Finset (Fin q) → Mat 𝔽 k) : Prop
    extends IsBlockwise P S where
  empty : ∀ σ, S σ ∅ = 0
  /-- (a) No common direction is left. -/
  spread : ∀ I K, 2 ≤ #K → I ⊂ K → ∀ σ, avg (P K) (fun τ => Y (S τ) I) σ ≤ (A #I / A #K) • (T (S σ) K)⁻¹
  /-- (b) Each component is small. -/
  dimension : ∀ I, 𝔼 σ, tr (B (S σ) I * Y (S σ) I) ≤ d * A #I
  /-- (c) So is their total. -/
  total : ∑ I, 𝔼 σ, tr (Y (S σ) I) ≤ d * A q

/-- **Lemma 7.1,** for any positive nondecreasing sequence with `A 1 = 1`. If the matrices of the single queries have rank
at most `D`, then those of the larger sets can be chosen so that no common direction is left and the components are small. -/
theorem exists_shrinking [Nonempty E] (mono : Monotone P) {A : ℕ → ℝ} (pos : ∀ s, 0 < A s) (one : A 1 = 1) (hA : Monotone A)
    {S₁ : Fin q → E → Mat 𝔽 k} (psd : ∀ i σ, (S₁ i σ).PosSemidef) (const : ∀ i, ConstOnBlocks (P {i}) (S₁ i))
    {D : ℕ} (rank : ∀ i σ, (S₁ i σ).rank ≤ D) :
    ∃ S, (∀ σ i, S σ {i} = S₁ i σ) ∧ IsShrinking P A (q * D) S := by
  -- Start with the given matrices, and zero for all other sets.
  let S₀ (σ : E) (I : Finset (Fin q)) := ∑ i, if I = {i} then S₁ i σ else 0
  have h₀ : IsBlockwise P S₀ :=
    ⟨fun σ I => posSemidef_sum _ fun i _ => by split_ifs; exacts [psd i σ, .zero],
      fun I σ τ e => sum_congr rfl fun i _ => ite_congr rfl (fun hI => const i (hI ▸ e)) fun _ => rfl⟩
  have hα (I : Finset (Fin q)) : 0 < (A #I)⁻¹ := inv_pos.2 (pos _)
  obtain ⟨S, h⟩ := exists_minimizesΨ hα h₀
  have enters : ∑ I, (A #I)⁻¹ * 𝔼 σ, ((S₀ σ I).rank : ℝ) ≤ q * D :=
    calc _ ≤ ∑ I : Finset (Fin q), ∑ i, if I = {i} then (D : ℝ) else 0 := sum_le_sum fun I _ => by
          by_cases hI : ∃ i, I = {i}
          · obtain ⟨i, rfl⟩ := hI
            simpa [S₀, one] using expect_le univ_nonempty fun σ _ => (Nat.cast_le (α := ℝ)).2 (rank i σ)
          · simp [S₀, not_exists.1 hI]
      _ = _ := by rw [sum_comm]; simp
  refine ⟨S, fun σ i => by simp [h.given σ {i}, S₀], h.toIsBlockwise, fun σ => (h.given σ ∅ (by simp)).trans (by simp [S₀]),
    fun I K hK hI σ => ?_, fun I => ?_, ?_⟩
  · simpa only [inv_div_inv] using h.avg_Y_le mono hα hK hI σ
  · exact (inv_mul_le_iff₀' (pos _)).1 (((h.isFlow hα).through_le I).trans enters)
  · refine (inv_mul_le_iff₀' (pos _)).1 (le_trans ?_ ((h.isFlow hα).sum_absorbed_le.trans enters))
    rw [Finset.mul_sum]
    exact sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (inv_anti₀ (pos _) (hA (by simpa using card_le_univ I)))
      (expect_nonneg fun σ _ => tr_nonneg (posSemidef_Y (h.posSemidef σ) I))

end RealLDC
