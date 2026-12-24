import ConcreteGap.Halves.Turns
import ConcreteGap.Halves.Strategies

/-!
# A circuit that forgets its inputs needs no cut

A box passes on only its strategy, however many inputs it has. If the boxes with more inputs than their capacity
forget enough for the last stage, we let them take the last turn. All earlier turns go to the other inputs, and
nothing at all is sent in them.
-/

noncomputable section
namespace ConcreteGap.Boxes
open Complexity Finset Classical

variable {X A T : Type} [Fintype X] {N : Network X} (B : Boxes N)

/-- The turns, when the boxes in `H` have `a` inputs and the capacity `k` in all. -/
theorem hasTurns_of_heavy [Fintype A] [Fintype T] {name : X → A ⊕ T} (injective : Set.InjOn name N.inputs) {K : ℕ}
    (hK : 2 ≤ K) {H : Finset X} (output : B.box N.output ∉ H) {a k : ℕ} (ha : a = ∑ b ∈ H, B.graph.inputs b)
    (hk : k = ∑ b ∈ H, B.graph.capacity b) {δ E : ℕ → ℝ}
    (hδ : ∀ j < K, δ j ≤ 1) (early : ∀ j < K, E j ≤ (1 - δ j) * (Fintype.card T - a))
    (last : E (K - 1) ≤ (1 - δ (K - 1)) * (a - Fintype.card A) - k) : N.HasTurns name K δ E := by
  let names : Finset (A ⊕ T) := image name {v ∈ N.inputs | B.box v ∈ H}
  have named {v} (input : v ∈ N.inputs) : name v ∈ names ↔ B.box v ∈ H := by
    refine ⟨fun h => ?_, fun h => mem_image_of_mem _ (mem_filter.2 ⟨input, h⟩)⟩
    obtain ⟨u, hu, same⟩ := mem_image.1 h
    exact injective (mem_filter.1 hu).1 input same ▸ (mem_filter.1 hu).2
  have count : (a : ℝ) = #names.toLeft + #names.toRight := by
    rw [← Nat.cast_add, card_toLeft_add_card_toRight, card_image_of_injOn (injective.mono (coe_subset.2 (filter_subset _ _))),
      ← sum_card_fiberwise_eq_card_filter, ha]
    rfl
  refine ⟨fun j => if j = K - 1 then names.toRight else names.toRightᶜ, fun j => if j = K - 1 then k else 0,
    fun j hj => ?_, fun P => ?_⟩
  · have factor := sub_nonneg.2 (hδ j hj)
    dsimp only
    split_ifs with final
    · subst final
      rw [count] at last
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_univ names.toLeft)) factor]
    · have := early j hj
      rw [count] at this
      rw [card_compl, Nat.cast_sub (card_le_univ _)]
      linarith [mul_nonneg factor (Nat.cast_nonneg #names.toLeft)]
  obtain ⟨code, short, faithful⟩ := exists_numbering fun (x : X → F2) (b : H) => B.strategy P b x
  have blind (σ t) {e : T → F2} (he : ∀ i ∉ names.toRightᶜ, e i = 0) :
      code (Sum.elim σ (t + e) ∘ name) = code (Sum.elim σ t ∘ name) := by
    refine (faithful _ _).2 (funext fun b => strategy_congr fun v input box => ?_)
    have mem := (named input).2 (box ▸ b.2)
    rcases h : name v with i | i
    · simp [h]
    · simp [h, he i (by simpa [h] using mem)]
  have not_first : ¬0 = K - 1 := by omega
  refine ⟨fun j σ t => if j = K - 1 then code (Sum.elim σ t ∘ name) else 0, fun j _ σ t => ?_,
    fun σ σ' t d h => ⟨h.1, by simp only [not_first, ite_false]⟩, fun j hj σ t e d he hd => ⟨hd.1, ?_⟩, fun σ t d h => ?_⟩
  · split_ifs
    · have : code (Sum.elim σ t ∘ name) + 1 ≤ 2 ^ k := by
        refine (short _).trans ((Set.ncard_le_card _).trans ?_)
        rw [Nat.card_pi, hk, ← prod_pow_eq_pow_sum, ← prod_coe_sort H]
        gcongr with b
        exact B.card_strategies_le b
      rw [Real.rpow_natCast]
      exact_mod_cast this
    · simp
  · have support := he.1
    have unchanged := hd.2
    rw [ite_eq_right (by omega)] at support
    simpa only [add_right_comm t e d, blind _ _ support] using unchanged
  · simp only [Unnoticed, ite_true] at h
    refine output_congr output (fun v input light => ?_) fun b hb => congrFun ((faithful _ _).1 h.2) ⟨b, hb⟩
    have notMem := mt (named input).1 light
    rcases hv : name v with i | i
    · simp [hv]
    · simp [hv, h.1 i (by simpa [hv] using notMem)]

/-- If more than `s` inputs are redundant, some boxes other than that of the output forget nearly `s` of their inputs, and
at least a fifth. -/
theorem exists_heavy {s : ℝ} (hs : 0 ≤ s) (many : s < ∑ v, (B.graph.redundancy v : ℝ)) :
    ∃ (H : Finset X) (r : ℕ), B.box N.output ∉ H ∧ ∑ b ∈ H, B.graph.inputs b = r + ∑ b ∈ H, B.graph.capacity b ∧
      ∑ b ∈ H, B.graph.capacity b ≤ 4 * r ∧ r ≤ s ∧ s ≤ r + 20 := by
  have small (v) : (B.graph.redundancy v : ℝ) ≤ 20 := by
    have : IsBox _ _ _ (B.graph.inputs v) := B.valid.isBox v
    exact_mod_cast (by grind [IsBox, BoxGraph.redundancy] : B.graph.redundancy v ≤ 20)
  -- Take as many redundant boxes as fit.
  obtain ⟨H, hH, most⟩ := exists_max_image
    {H : Finset X | B.box N.output ∉ H ∧ (∀ b ∈ H, B.graph.redundancy b ≠ 0) ∧ ∑ b ∈ H, (B.graph.redundancy b : ℝ) ≤ s}
    card ⟨∅, by simpa using hs⟩
  obtain ⟨output, heavy, fits⟩ := (mem_filter.1 hH).2
  refine ⟨H, ∑ b ∈ H, B.graph.redundancy b, output, ?_, ?_, by rwa [Nat.cast_sum], ?_⟩
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun b hb => by have := heavy b hb; unfold BoxGraph.redundancy at *; omega
  · rw [mul_sum]
    exact sum_le_sum fun b hb => by have := heavy b hb; unfold BoxGraph.capacity; split_ifs <;> omega
  rw [Nat.cast_sum]
  by_contra! room
  have rest (v) (hv : v ∉ insert (B.box N.output) H) : B.graph.redundancy v = 0 := by
    by_contra redundant
    have new : v ∉ H := by grind
    have := most (insert v H) (mem_filter.2 ⟨mem_univ _, by grind, by grind, by rw [sum_insert new]; linarith [small v]⟩)
    rw [card_insert_of_notMem new] at this
    omega
  rw [← sum_subset (subset_univ (insert (B.box N.output) H)) fun v _ hv => by simp [rest v hv], sum_insert output] at many
  linarith [small (B.box N.output)]

end ConcreteGap.Boxes
