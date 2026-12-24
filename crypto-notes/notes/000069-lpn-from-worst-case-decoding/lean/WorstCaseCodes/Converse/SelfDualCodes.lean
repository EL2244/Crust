import Shared.Algebra.Codes.Dual
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Subspaces
import WorstCaseCodes.Definitions

/-!
# Self-dual codes

Two textbook facts. Reordering the positions of a code keeps it self-dual and keeps its distance. And there are at most
`∏ (2ⁱ + 1)` self-dual codes of length `2ℓ + 2`, with `i = 1, …, ℓ`, as one sees by building a basis word by word.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset LinearCode

open Classical in
/-- The codes of length `n` that are their own duals. -/
def selfDualCodes (n : ℕ) : Finset (BinaryCode n) := {C | C.dual = C}

variable {n ℓ : ℕ}

@[simp] theorem mem_selfDualCodes {C : BinaryCode n} : C ∈ selfDualCodes n ↔ C.dual = C := by simp [selfDualCodes]

theorem selfOrthogonal_of_selfDual {C : BinaryCode n} (h : C.dual = C) : SelfOrthogonal C :=
  fun c hc _ hc' => h.ge hc' c hc

/-! ## Reordering the positions -/

section Reordering
variable {ι κ : Type} {C : LinearCode F2 ι} (σ : κ ≃ ι)

theorem comp_mem_restrict {x : ι → F2} : x ∘ σ ∈ C.restrict σ ↔ x ∈ C :=
  mem_restrict.trans ⟨fun ⟨_, hc, eq⟩ => σ.surjective.injective_comp_right eq ▸ hc, fun hx => ⟨x, hx, rfl⟩⟩

theorem restrict_equiv_injective : Function.Injective fun C : LinearCode F2 ι => C.restrict σ :=
  fun C C' (eq : C.restrict σ = C'.restrict σ) => Submodule.ext fun x => by
    rw [← comp_mem_restrict σ, eq, comp_mem_restrict]

variable [Fintype ι] [Fintype κ]

theorem dual_restrict_equiv : (C.restrict σ).dual = C.dual.restrict σ := Submodule.ext fun y => by
  obtain ⟨x, rfl⟩ : ∃ x : ι → F2, x ∘ σ = y := ⟨y ∘ σ.symm, by ext; simp⟩
  rw [comp_mem_restrict, mem_dual, mem_dual]
  simp only [mem_restrict, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, comp_equiv_dotProduct_comp_equiv]

theorem distance_restrict_equiv {d : ℝ} (h : C.DistanceAtLeast d) : (C.restrict σ).DistanceAtLeast d := fun y hy ne => by
  obtain ⟨c, hc, rfl⟩ := mem_restrict.1 hy
  rw [hammingNorm_comp_equiv]
  exact h c hc fun zero => ne (zero ▸ rfl)

end Reordering

/-! ## Counting -/

private theorem dotProduct_self_eq (v : Str n) : v ⬝ᵥ v = 1 ⬝ᵥ v := by simp [dotProduct, F2.mul_self]

private theorem dim_of_selfDual {C : BinaryCode (2 * ℓ + 2)} (h : C.dual = C) : C.dim = ℓ + 1 := by
  have total := C.dim_add_dim_dual
  rw [h, Fintype.card_fin] at total
  omega

/-- A self-orthogonal code that contains the word of all ones can be extended by any word of its dual. -/
private theorem sup_span_le_dual {W : BinaryCode n} (h : W ≤ W.dual) (ones : 1 ∈ W) {v : Str n} (hv : v ∈ W.dual) :
    W ⊔ Submodule.span F2 {v} ≤ dual (W ⊔ Submodule.span F2 {v}) := by
  have line : Submodule.span F2 {v} ≤ W.dual := (Submodule.span_singleton_le_iff_mem ..).2 hv
  have isotropic : v ∈ dual (Submodule.span F2 {v}) := by simpa [mem_dual_span, dotProduct_self_eq] using hv 1 ones
  rw [dual_sup]
  exact sup_le (le_inf h (le_dual_comm.1 line)) (le_inf line ((Submodule.span_singleton_le_iff_mem ..).2 isotropic))

open Classical in
private theorem card_new_words {W C : BinaryCode n} (le : W ≤ C) :
    (#{v : Str n | v ∈ C ∧ v ∉ W} : ℝ) = 2 ^ C.dim - 2 ^ W.dim := by
  have words (V : BinaryCode n) : #{v : Str n | v ∈ V} = 2 ^ V.dim := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact V.natCard_eq
  have split : #{v : Str n | v ∈ C ∧ v ∉ W} + #{v : Str n | v ∈ W} = #{v : Str n | v ∈ C} := by
    simp only [card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by by_cases hv : v ∈ W <;> simp [hv, @le v]
  rw [words, words] at split
  exact eq_sub_of_add_eq (by exact_mod_cast split)

open Classical in
/-- The number of ways to complete a code `W` that lacks `c` dimensions. Count the pairs of a completion and a new word. -/
private theorem card_completions_le (c : ℕ) (W : BinaryCode (2 * ℓ + 2)) (h : W ≤ W.dual) (ones : 1 ∈ W)
    (lacks : W.dim + c = ℓ + 1) : (#{C ∈ selfDualCodes (2 * ℓ + 2) | W ≤ C} : ℝ) ≤ ∏ i ∈ range c, (2 ^ (i + 1) + 1) := by
  induction c generalizing W with
  | zero =>
    have only : ∀ C ∈ {C ∈ selfDualCodes (2 * ℓ + 2) | W ≤ C}, W = C := fun C hC => by
      rw [mem_filter, mem_selfDualCodes] at hC
      exact Submodule.eq_of_le_of_finrank_eq hC.2 (lacks.trans (dim_of_selfDual hC.1).symm)
    simpa using card_le_one.2 fun C hC C' hC' => (only C hC).symm.trans (only C' hC')
  | succ c ih =>
    set completions := {C ∈ selfDualCodes (2 * ℓ + 2) | W ≤ C}
    set new : Finset (Str (2 * ℓ + 2)) := {v | v ∈ W.dual ∧ v ∉ W}
    have byCode : ∀ C ∈ completions, (#{v ∈ new | v ∈ C} : ℝ) = 2 ^ W.dim * (2 ^ (c + 1) - 1) := fun C hC => by
      rw [mem_filter, mem_selfDualCodes] at hC
      have inside : C ≤ W.dual := hC.1.ge.trans (dual_le_dual hC.2)
      have same : {v ∈ new | v ∈ C} = ({v | v ∈ C ∧ v ∉ W} : Finset _) := Finset.ext fun v => by
        simp only [new, mem_filter, mem_univ, true_and]
        exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨inside hv.1, hv.2⟩, hv.1⟩⟩
      rw [same, card_new_words hC.2, dim_of_selfDual hC.1, ← lacks]
      ring
    have byWord : ∀ v ∈ new, (#{C ∈ completions | v ∈ C} : ℝ) ≤ ∏ i ∈ range c, (2 ^ (i + 1) + 1) := fun v hv => by
      obtain ⟨orthogonal, fresh⟩ := (mem_filter.1 hv).2
      have larger : dim (W ⊔ Submodule.span F2 {v}) = W.dim + 1 := Submodule.finrank_sup_span_singleton fresh
      refine le_trans (Nat.cast_le.2 (card_le_card fun C hC => ?_))
        (ih _ (sup_span_le_dual h ones orthogonal) (Submodule.mem_sup_left ones) (by omega))
      simp only [completions, mem_filter] at hC ⊢
      exact ⟨hC.1.1, sup_le hC.1.2 ((Submodule.span_singleton_le_iff_mem ..).2 hC.2)⟩
    have choices : (#new : ℝ) = 2 ^ W.dim * (2 ^ (c + 1) - 1) * (2 ^ (c + 1) + 1) := by
      have dimension : W.dual.dim = W.dim + (c + 1) + (c + 1) := by rw [dim_dual, Fintype.card_fin]; omega
      rw [card_new_words h, dimension]
      ring
    have count := card_nsmul_le_card_nsmul (fun (C : BinaryCode _) v => v ∈ C) (fun C hC => (byCode C hC).ge) byWord
    rw [nsmul_eq_mul, nsmul_eq_mul, choices] at count
    have pos : (0 : ℝ) < 2 ^ W.dim * (2 ^ (c + 1) - 1) :=
      mul_pos (by positivity) (sub_pos.2 (one_lt_pow₀ one_lt_two c.succ_ne_zero))
    exact le_of_mul_le_mul_right (count.trans_eq (by rw [prod_range_succ]; ring)) pos

/-- The mass formula of MacWilliams and Sloane, as an upper bound. -/
theorem card_selfDualCodes_le (ℓ : ℕ) : (#(selfDualCodes (2 * ℓ + 2)) : ℝ) ≤ ∏ i ∈ range ℓ, (2 ^ (i + 1) + 1) := by
  classical
  have spans {C : BinaryCode (2 * ℓ + 2)} (ones : 1 ∈ C) : Submodule.span F2 {1} ≤ C :=
    (Submodule.span_singleton_le_iff_mem ..).2 ones
  have even : (1 : Str (2 * ℓ + 2)) ⬝ᵥ 1 = 0 := by simp [dotProduct, show (2 : F2) = 0 from rfl]
  have line : dim (Submodule.span F2 {(1 : Str (2 * ℓ + 2))}) = 1 :=
    finrank_span_singleton fun zero => one_ne_zero (congrFun zero 0)
  refine le_trans (Nat.cast_le.2 (card_le_card fun C hC => mem_filter.2 ⟨hC, spans ?_⟩)) (card_completions_le ℓ _
    (spans (mem_dual_span.2 fun _ hc => hc ▸ even)) (Submodule.subset_span rfl) (by omega))
  rw [mem_selfDualCodes] at hC
  exact hC.le fun c hc => by rw [dotProduct_comm, ← dotProduct_self_eq, selfOrthogonal_of_selfDual hC c hc c hc]

end WorstCaseCodes
