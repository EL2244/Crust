import SearchToDecision.Codes.Generators
import SearchToDecision.Codes.FullRank
import Shared.Algebra.Counting.RandomMatrix

/-!
# Random codes and random matrices

A uniform matrix of full rank generates a uniform code, because all codes of one dimension have the same number of bases.
-/

noncomputable section
namespace SearchToDecision
open Matrix LinearCode
open Fintype (card)

/-- Two laws that are both flat on an event agree when conditioned on it. -/
theorem cond_eq_cond_of_flat {α : Type} [Finite α] {μ ν : Law α} {E : α → Prop} (hμ : 0 < μ.pr E) (hν : 0 < ν.pr E)
    (flatμ : ∀ a b, E a → E b → μ.mass a = μ.mass b) (flatν : ∀ a b, E a → E b → ν.mass a = ν.mass b) : μ.cond E = ν.cond E := by
  classical
  have := Fintype.ofFinite α
  have share {μ : Law α} (pos : 0 < μ.pr E) (flat : ∀ a b, E a → E b → μ.mass a = μ.mass b) {a : α} (ha : E a) :
      μ.mass a / μ.pr E = ((Finset.univ.filter E).card : ℝ)⁻¹ := by
    rw [μ.pr_eq_sum, Finset.sum_congr rfl fun b hb => flat b a (Finset.mem_filter.1 hb).2 ha, Finset.sum_const,
      nsmul_eq_mul] at pos ⊢
    exact div_mul_cancel_right₀ (right_ne_zero_of_mul pos.ne') _
  refine Law.ext_mass fun a => ?_
  rw [Law.mass_cond hμ, Law.mass_cond hν]
  split
  · next ha => rw [share hμ flatμ ha, share hν flatν ha]
  · rfl

variable {F : Type} [Field F] [Fintype F] {n k k' : ℕ}

omit [Fintype F] in
theorem exists_rank_eq (le : k ≤ n) : ∃ Y : Matrix (Fin k) (Fin n) F, Y.rank = k := by
  obtain ⟨rows, rank⟩ := exists_rows_rank_eq (A := (1 : Matrix (Fin n) (Fin n) F)) (r := k) (by simpa using le)
  exact ⟨_, rank⟩

theorem pr_dim_pos (le : k ≤ n) : 0 < ℙ[C : LinearCode F (Fin n), dim C = k] :=
  let ⟨Y, rank⟩ := exists_rank_eq (F := F) le
  pr_unif_pos ⟨ofGenerator Y, (dim_ofGenerator_eq_rank Y).trans rank⟩

theorem dim_of_mem_randomCode (le : k ≤ n) {C : LinearCode F (Fin n)} (mem : C ∈ (randomCode F n k).support) : dim C = k :=
  ((Law.mem_support_cond (pr_dim_pos le)).1 mem).2

theorem pr_generates_le {C C' : LinearCode F (Fin n)} (hC : dim C = k) (hC' : dim C' = k) :
    ℙ[Y : Matrix (Fin k) (Fin n) F, ofGenerator Y = C] ≤ ℙ[Y : Matrix (Fin k) (Fin n) F, ofGenerator Y = C'] := by
  obtain ⟨G, rfl, -⟩ := C.exists_generator hC
  obtain ⟨G', rfl, -⟩ := C'.exists_generator hC'
  rw [dim_ofGenerator_eq_rank] at hC hC'
  -- An invertible column operation takes one code to the other.
  obtain ⟨S, hS, moves⟩ := exists_unit_mul_eq (P := Gᵀ) (P' := G'ᵀ) (by simpa using hC) (by simpa using hC')
  replace moves : G * Sᵀ = G' := by simpa using congrArg transpose moves
  have unit : IsUnit Sᵀ := (isUnit_transpose S).2 hS
  calc _ ≤ ℙ[Y : Matrix (Fin k) (Fin n) F, ofGenerator (Y * Sᵀ) = ofGenerator G'] := Law.pr_mono _ fun Y same => by
        obtain ⟨U, hU, rfl⟩ := exists_unit_of_ofGenerator_eq (by simpa using hC) same
        rw [Matrix.mul_assoc, moves, ofGenerator_unit_mul hU]
    _ = _ := by
        classical
        simp only [Law.pr_eq]
        exact mean_mul_unit unit fun Y : Matrix (Fin k) (Fin n) F => if ofGenerator Y = ofGenerator G' then 1 else 0

theorem randomCode_eq (le : k ≤ n) :
    randomCode F n k = ((unif (Matrix (Fin k) (Fin n) F)).cond fun Y => Y.rank = k).map ofGenerator := by
  classical
  obtain ⟨G, rank⟩ := exists_rank_eq (F := F) le
  rw [← dim_ofGenerator_eq_rank] at rank
  simp only [← dim_ofGenerator_eq_rank]
  rw [← Law.cond_map _ ofGenerator fun C => dim C = k]
  exact cond_eq_cond_of_flat (pr_dim_pos le)
    (pr_unif_pos (E := fun Y : Matrix (Fin k) (Fin n) F => dim (ofGenerator Y) = k) ⟨G, rank⟩)
    (fun C C' _ _ => by rw [mass_unif', mass_unif'])
    fun C C' hC hC' => le_antisymm (pr_generates_le hC hC') (pr_generates_le hC' hC)

theorem mean_if_full_rank (le : k ≤ n) (φ : LinearCode F (Fin n) → ℝ) :
    𝔼 Y : Matrix (Fin k) (Fin n) F, (if Y.rank = k then φ (ofGenerator Y) else 0) =
      ℙ[Y : Matrix (Fin k) (Fin n) F, Y.rank = k] * (randomCode F n k).ex φ := by
  rw [randomCode_eq le, Law.ex_map, Law.pr_mul_ex_cond]

variable (F n k) in
theorem le_pr_full_rank : 1 - (card F : ℝ) ^ k / (card F : ℝ) ^ n ≤ ℙ[Y : Matrix (Fin k) (Fin n) F, Y.rank = k] := by
  have rare := pr_rank_ne_card_height_le (m := Fin k) (n := Fin n) (K := F)
  simp only [Fintype.card_fin, ne_eq, Law.pr_not] at rare
  exact sub_le_comm.1 rare

variable (F) in
theorem half_le_pr_full_rank (lt : k < n) : 1 / 2 ≤ ℙ[Y : Matrix (Fin k) (Fin n) F, Y.rank = k] := by
  have two : (2 : ℝ) ≤ card F := Nat.ofNat_le_cast.2 Fintype.one_lt_card
  have gap : (card F : ℝ) ^ k * 2 ≤ (card F : ℝ) ^ n :=
    le_trans (by rw [pow_succ]; gcongr) (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ n from lt))
  have rare : (card F : ℝ) ^ k / (card F : ℝ) ^ n ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  linarith [le_pr_full_rank F n k]

/-- A bijection that takes the codes of dimension `k` to those of dimension `k'` takes a uniform code to a uniform code. -/
theorem randomCode_map {e : LinearCode F (Fin n) → LinearCode F (Fin n)} (injective : e.Injective)
    (dimension : ∀ C, dim (e C) = k' ↔ dim C = k) : (randomCode F n k).map e = randomCode F n k' := by
  have moved := (unif _).cond_map e fun C => dim C = k'
  rw [unif_map, law_bijective (Finite.injective_iff_bijective.1 injective)] at moved
  simp only [randomCode, moved, dimension]

theorem ex_randomCode_image (g : MonomialMap F (Fin n)) (φ : LinearCode F (Fin n) → ℝ) :
    ((randomCode F n k).ex fun C => φ (g.image C)) = (randomCode F n k).ex φ :=
  congrArg (Law.ex · φ) (randomCode_map g.image_injective fun C => by rw [g.dim_image])

theorem ex_equivalentCodes (φ : LinearCode F (Fin n) × LinearCode F (Fin n) → ℝ) :
    (equivalentCodes F n k).ex φ = (randomCode F n k).ex fun C => 𝔼 g : MonomialMap F (Fin n), φ (C, g.image C) := rfl

theorem advantage_le_one (D : Input F n k → Bool) : advantage D ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (Law.pr_nonneg ..) (Law.pr_le_one ..) (Law.pr_nonneg ..) (Law.pr_le_one ..)

end SearchToDecision
