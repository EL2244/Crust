import EKEM.Correctness.Spread

/-! # What a code with few zeros does not contain -/

noncomputable section
namespace EKEM
open Module Finset

variable {A A' S S' : Finset (Fin n)} {C U U' : Submodule F Word} {c c' : Word}

/-- The set `S` consists of whole quarters. -/
def Whole (A A' S : Finset (Fin n)) : Prop := ∀ i j, (j ∈ A ↔ i ∈ A) → (j ∈ A' ↔ i ∈ A') → (j ∈ S ↔ i ∈ S)

theorem Whole.compl (h : Whole A A' S) : Whole A A' Sᶜ := fun i j a b => by simp [h i j a b]

theorem Whole.subset (h : Whole A A' S) {i : Fin n} (hi : i ∈ S) : quarterOf A A' i ⊆ S := fun j hj =>
  (h i j (mem_filter.1 hj).2.1 (mem_filter.1 hj).2.2).2 hi

/-- New words that vanish on the quarters of `S` add `#S` zeros. -/
theorem zeroCount_add_le (le : U ≤ U') (new : ∀ i ∈ S, ∃ v ∈ U', v ∉ U ∧ v ∈ vanishing (quarterOf A A' i)) :
    zeroCount A A' U + #S ≤ zeroCount A A' U' := by
  have card : #S = ∑ i, if i ∈ S then 1 else 0 := by simp
  rw [card, zeroCount, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hi
  · obtain ⟨v, hv, out, zero⟩ := new i hi
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_inf_right _ le) fun eq => out (eq.ge ⟨hv, zero⟩).1)
  · exact Submodule.finrank_mono (inf_le_inf_right _ le)

theorem zeroCount_sup (whole : Whole A A' S) (zero : c ∈ vanishing S) (new : c ∉ U) :
    zeroCount A A' U + #S ≤ zeroCount A A' (U ⊔ F ∙ c) :=
  zeroCount_add_le le_sup_left fun _ hi =>
    ⟨c, Submodule.mem_sup_right (Submodule.mem_span_singleton_self c), new, vanishing_anti (whole.subset hi) zero⟩

/-- A codeword that vanishes on two quarters, and whose second block stands for a message. -/
def OnHalf (A A' : Finset (Fin n)) (C : Submodule F Word) (c : Word) : Prop :=
  c ∈ C ⊓ messageWords ∧ ∃ S, Whole A A' S ∧ #S = half ∧ c ∈ vanishing S

/-- Each dimension of such words has `half` zeros. -/
theorem OnHalf.span_pair (h : OnHalf A A' C c) (h' : OnHalf A A' C c') :
    (F ∙ c) ⊔ (F ∙ c') ≤ C ⊓ messageWords ∧ finrank F ↥((F ∙ c) ⊔ F ∙ c') ≤ 2 ∧
      half * finrank F ↥((F ∙ c) ⊔ F ∙ c') ≤ zeroCount A A' ((F ∙ c) ⊔ F ∙ c') := by
  let P (d : ℕ) (U : Submodule F Word) := U ≤ C ⊓ messageWords ∧ finrank F U ≤ d ∧ half * finrank F U ≤ zeroCount A A' U
  have step {d U c} (hU : P d U) (h : OnHalf A A' C c) : P (d + 1) (U ⊔ F ∙ c) := by
    by_cases old : c ∈ U
    · rw [sup_of_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 old)]
      exact ⟨hU.1, Nat.le_succ_of_le hU.2.1, hU.2.2⟩
    obtain ⟨mem, S, whole, card, zero⟩ := h
    refine ⟨sup_le hU.1 ((Submodule.span_singleton_le_iff_mem _ _).2 mem), ?_⟩
    have := zeroCount_sup whole zero old
    have := hU.2
    rw [Submodule.finrank_sup_span_singleton old, Nat.mul_succ]
    omega
  have := step (step (d := 0) (U := ⊥) ⟨bot_le, by simp⟩ h) h'
  rwa [bot_sup_eq] at this

namespace Spread
variable (h : Spread A A' C)
include h

/-- No codeword vanishes on three quarters. This is (10.1). -/
theorem eq_zero (hc : c ∈ C) (message : c ∈ messageWords) (whole : Whole A A' S) (large : half + 500 ≤ #S)
    (zero : c ∈ vanishing S) : c = 0 := by
  by_contra ne
  have many := zeroCount_sup (U := ⊥) whole zero ne
  have few := h (F ∙ c) ((Submodule.span_singleton_le_iff_mem _ _).2 hc)
    ((Submodule.span_singleton_le_iff_mem _ _).2 message)
  rw [bot_sup_eq] at many
  rw [finrank_span_singleton ne] at few
  have := κ_eq
  omega

/-- The first block is injective on the span of two codewords that each vanish on a half. This is (10.2). -/
theorem eq_zero_of_block (hc : OnHalf A A' C c) (hc' : OnHalf A A' C c') {v : Word} (hv : v ∈ (F ∙ c) ⊔ F ∙ c')
    (zero : block₁ v = 0) : v = 0 := by
  obtain ⟨le, small, many⟩ := hc.span_pair hc'
  generalize (F ∙ c) ⊔ (F ∙ c') = U at *
  have few := h U (le.trans inf_le_left) (le.trans inf_le_right) (by omega)
  have none : finrank F ↥(U ⊓ LinearMap.ker firstBlock) = 0 := by
    generalize finrank F ↥(U ⊓ LinearMap.ker firstBlock) = z, finrank F U = d, zeroCount A A' U = count at *
    rw [G_eq, κ_eq, half_eq] at few
    rw [half_eq] at many
    omega
  exact (Submodule.finrank_eq_zero.1 none).le ⟨hv, zero⟩

end Spread
end EKEM
