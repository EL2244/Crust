import Tanner.Rate

/-!
# On a group, the rate is hereditary

A linear code of dimension `k` takes all possible values on some `k` positions. If the positions form a group and left
translation preserves the code, then every translate of that set will do, and on average a translate contains its share
of any given set.
-/

namespace Tanner
open Finset LinearCode

variable {F Ω : Type} [Field F] [Fintype Ω]

/-- Double counting: each of the permutations `σ y` takes exactly `|I|` points into `I`. -/
theorem sum_card_filter_mem [DecidableEq Ω] {Y : Type} (σ : Y → Equiv.Perm Ω) (S : Finset Y) (I : Finset Ω) :
    ∑ a, #{y ∈ S | σ y a ∈ I} = #S * #I := by
  simp only [card_filter]
  rw [sum_comm, sum_congr rfl fun y _ => Equiv.sum_comp (σ y) fun a => if a ∈ I then 1 else 0]
  simp

theorem exists_information_set (C : LinearCode F Ω) : ∃ I : Finset Ω, TakesAllValues C I ∧ C.dim ≤ #I := by
  classical
  obtain ⟨I, all, largest⟩ := exists_max_image {I : Finset Ω | TakesAllValues C I} card
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun _ => ⟨0, C.zero_mem, by simp⟩⟩⟩
  simp only [mem_filter, mem_univ, true_and] at all largest
  -- A codeword that vanished on I but not at ω would let us add ω to I.
  have trivial : C.vanishingOn I = ⊥ := (Submodule.eq_bot_iff _).2 fun c ⟨hc, zero⟩ => funext fun ω => by
    by_contra ne
    have := largest (insert ω I) fun φ => by
      obtain ⟨f, hf, agree⟩ := all φ
      refine ⟨f + ((φ ω - f ω) / c ω) • c, C.add_mem hf (C.smul_mem _ hc), fun x hx => ?_⟩
      obtain rfl | hx := mem_insert.1 hx
      · simp [div_mul_cancel₀ _ ne]
      · simp [zero x hx, agree x hx]
    rw [card_insert_of_notMem fun mem => ne (zero ω mem)] at this
    omega
  have := C.dim_le_dim_vanishingOn_add I
  rw [trivial, dim.eq_1 ⊥, finrank_bot, zero_add] at this
  exact ⟨I, all, this⟩

omit [Fintype Ω] in
theorem TakesAllValues.card_le_dim_restrict {C : LinearCode F Ω} {I S : Finset Ω} (h : TakesAllValues C I)
    (sub : I ⊆ S) : #I ≤ (C.restrict (Subtype.val : S → Ω)).dim := by
  have twice : C.restrict (Subtype.val : I → Ω) =
      (C.restrict (Subtype.val : S → Ω)).restrict fun ω : I => ⟨ω, sub ω.2⟩ := by
    simp only [LinearCode.restrict, ← Submodule.map_comp]
    rfl
  rw [← h.dim_restrict, twice]
  exact Submodule.finrank_map_le ..

theorem hasHereditaryRate_of_invariant [Group Ω] {C : LinearCode F Ω}
    (invariant : ∀ f ∈ C, ∀ a, (fun g => f (a * g)) ∈ C) {γ : ℝ} (rate : γ ≤ C.rate) : HasHereditaryRate C γ := by
  classical
  intro S
  obtain ⟨I, all, large⟩ := exists_information_set C
  have translate (a : Ω) : #{g ∈ S | Equiv.mulRight g a ∈ I} ≤ (C.restrict (Subtype.val : S → Ω)).dim := by
    refine TakesAllValues.card_le_dim_restrict (fun φ => ?_) (filter_subset ..)
    obtain ⟨f, hf, agree⟩ := all fun g => φ (a⁻¹ * g)
    exact ⟨_, invariant f hf a, fun g hg => by simpa using agree _ (mem_filter.1 hg).2⟩
  have average := sum_le_sum fun a (_ : a ∈ univ) => translate a
  rw [sum_card_filter_mem, sum_const, card_univ, smul_eq_mul] at average
  refine (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _)).trans ?_
  rw [LinearCode.rate, div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos), mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left _ large).trans average

end Tanner
