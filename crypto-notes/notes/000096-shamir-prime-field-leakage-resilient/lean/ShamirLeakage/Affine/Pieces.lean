import ShamirLeakage.Affine.Counting
import ShamirLeakage.Affine.Dilates
import ShamirLeakage.Affine.Quadruples

/-!
# Cutting the graphs into pieces with few differences (Lemma 15.3, Step 1)

Every dense part of a party's graph has many additive quadruples, so by the Balog–Szemerédi–Gowers theorem it contains a
piece with few differences. Removing such pieces one by one leaves a sparse remainder. A typical word meets the
remainder at few parties, and by the pigeonhole principle many words use the same piece at each of the others.
-/

namespace ShamirLeakage.Affine

open Finset Pointwise

variable {p : ℕ} [Fact p.Prime] {d E K σ κ : ℕ}

/-- A dense part of the graph of a top coefficient contains a piece. -/
theorem exists_piece {A : Set (ZMod p)} {top : ZMod p → ZMod p} (h : IsTopCoefficient d (2⁻¹ ^ E) A top)
    (hκ : κ = 2 * (σ * (2 ^ E) ^ 2) ^ 4) (large : d * κ ^ 2 ^ d < p) {Γ : Finset (ZMod p × ZMod p)}
    (graph : ↑Γ ⊆ A.graphOn top) (dense : p ≤ σ * #Γ) : ∃ Γ' ⊆ Γ, IsPiece (2 ^ 14 * σ * κ ^ 6) Γ' := by
  have hp := (Fact.out : p.Prime).pos
  have hσ : 0 < σ := Nat.pos_of_mul_pos_right (hp.trans_le dense)
  have pos : 0 < κ := by rw [hκ]; positivity
  have injective := Set.fst_injOn_graph.mono graph
  have many : p ^ 3 ≤ κ * #(additiveQuadruples Γ) := by
    have upper := many_quadruples h (by positivity) (equidistributed pos large) (by positivity) graph
    have density : 1 / (σ : ℝ) ≤ #Γ / p := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact_mod_cast dense
    have lower : 2 * (κ : ℝ)⁻¹ ≤ (#Γ / p * (2⁻¹ ^ E) ^ 2) ^ 4 :=
      calc _ = (1 / (σ : ℝ) * (2⁻¹ ^ E) ^ 2) ^ 4 := by rw [hκ, inv_pow]; push_cast; field_simp
        _ ≤ _ := by grw [density]
    have : 1 / (κ : ℝ) ≤ #(additiveQuadruples Γ) / p ^ 3 := by rw [one_div]; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at this
    exact_mod_cast this
  obtain ⟨Γ', sub, size, few⟩ := balog_szemeredi_gowers (card_pos.1 (Nat.pos_of_mul_pos_left (hp.trans_le dense)))
    ((Nat.pow_le_pow_left (card_graph_le injective) 3).trans many)
  have room : 2 ^ 12 * κ ^ 5 * (σ * #Γ) ≤ 2 ^ 14 * σ * κ ^ 6 * #Γ' :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left σ size)).trans_eq (by ring)
  exact ⟨Γ', sub, injective.mono (coe_subset.2 sub),
    (dense.trans (Nat.le_mul_of_pos_left _ (by positivity))).trans room,
    (few.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hσ))).trans room⟩

/-- At most `K` pieces cover all but `p / σ` points of `Γ`. -/
def NearlyCovered (K σ : ℕ) (Γ : Finset (ZMod p × ZMod p)) : Prop :=
  ∃ 𝓟 : Finset (Finset (ZMod p × ZMod p)), #𝓟 ≤ K ∧ (∀ P ∈ 𝓟, IsPiece K P) ∧ σ * #(Γ \ 𝓟.biUnion id) ≤ p

/-- Pieces can be removed for as long as what remains is dense. -/
theorem nearlyCovered_of_pieces {Γ₀ : Finset (ZMod p × ZMod p)} (size : #Γ₀ ≤ p)
    (h : ∀ Γ ⊆ Γ₀, p ≤ σ * #Γ → ∃ P ⊆ Γ, IsPiece K P) : NearlyCovered K σ Γ₀ := by
  have greedy (Γ) (sub : Γ ⊆ Γ₀) : ∃ 𝓟 : Finset (Finset (ZMod p × ZMod p)),
      #𝓟 * p ≤ K * #Γ ∧ (∀ P ∈ 𝓟, IsPiece K P) ∧ σ * #(Γ \ 𝓟.biUnion id) ≤ p := by
    induction Γ using Finset.strongInduction with | H Γ ih =>
    obtain sparse | dense := le_total (σ * #Γ) p
    · exact ⟨∅, by simpa using sparse⟩
    obtain ⟨P, hP, piece⟩ := h Γ sub dense
    obtain ⟨𝓟, few, pieces, rest⟩ := ih (Γ \ P) (sdiff_ssubset hP piece.nonempty) (sdiff_subset.trans sub)
    refine ⟨insert P 𝓟, ?_, (forall_mem_insert _ _ _).2 ⟨piece, pieces⟩, ?_⟩
    · rw [← card_sdiff_add_card_eq_card hP]
      linarith [Nat.mul_le_mul_right p (card_insert_le P 𝓟), piece.dense]
    · exact (Nat.mul_le_mul_left σ (card_le_card fun γ hγ => by simpa [and_assoc] using hγ)).trans rest
  obtain ⟨𝓟, few, rest⟩ := greedy Γ₀ Subset.rfl
  exact ⟨𝓟, Nat.le_of_mul_le_mul_right (few.trans (Nat.mul_le_mul_left K size)) (Fact.out : p.Prime).pos, rest⟩

/-- The graph of a top coefficient is nearly covered by pieces. -/
theorem nearlyCovered_of_top {A : Set (ZMod p)} {top : ZMod p → ZMod p} (h : IsTopCoefficient d (2⁻¹ ^ E) A top)
    (hκ : κ = 2 * (σ * (2 ^ E) ^ 2) ^ 4) (large : d * κ ^ 2 ^ d < p) {Γ : Finset (ZMod p × ZMod p)}
    (graph : ↑Γ ⊆ A.graphOn top) : NearlyCovered (2 ^ 14 * σ * κ ^ 6) σ Γ :=
  nearlyCovered_of_pieces (card_graph_le (Set.fst_injOn_graph.mono graph)) fun _ sub =>
    exists_piece h hκ large ((coe_subset.2 sub).trans graph)

/-- On a large subset of `G`, all but `s` of the parties keep to one piece each. -/
theorem exists_common_pieces {ι H : Type*} [DecidableEq ι] [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
    {word : H →ₗ[ZMod p] ι → ZMod p} {J : Finset ι} {s : ℕ} (independent : IndependentEntries word J (s + 1))
    {G : Finset H} {top : H → ι → ZMod p} (covered : ∀ i ∈ J, NearlyCovered K σ (G.image fun h => (word h i, top h i)))
    (dense : 2 * (2 ^ #J * Fintype.card H) ≤ σ ^ (s + 1) * #G) :
    ∃ G' ⊆ G, ∃ T : Finset ι, #T ≤ s ∧ #G ≤ 2 * ((K + 1) ^ #J * #G') ∧
      ∀ i ∈ J \ T, ∃ P, IsPiece K P ∧ ∀ h ∈ G', (word h i, top h i) ∈ P := by
  classical
  choose! 𝓟 few pieces sparse using covered
  -- Label each entry by a piece that contains it, or by the empty set if there is none.
  have labels (h i) : ∃ P, P ∈ 𝓟 i ∧ (word h i, top h i) ∈ P ∨ P = ∅ ∧ (word h i, top h i) ∉ (𝓟 i).biUnion id := by
    by_cases mem : (word h i, top h i) ∈ (𝓟 i).biUnion id
    exacts [(mem_biUnion.1 mem).imp fun _ => .inl, ⟨∅, .inr ⟨rfl, mem⟩⟩]
  choose label hlabel using labels
  have unlabelled (T) (hT : T ∈ J.powersetCard (s + 1)) :
      σ ^ (s + 1) * #{h ∈ G | ∀ i ∈ T, label h i = ∅} ≤ Fintype.card H := by
    rw [mem_powersetCard] at hT
    rw [← hT.2]
    refine pow_mul_card_le_of_confined (by simp) (independent T hT.1 hT.2)
      (fun i => ((G.image fun h => (word h i, top h i)) \ (𝓟 i).biUnion id).image Prod.fst)
      (fun i hi => (Nat.mul_le_mul_left σ card_image_le).trans ((sparse i (hT.1 hi)).trans (ZMod.card p).ge))
      fun h hh i hi =>
        mem_image.2 ⟨(word h i, top h i), mem_sdiff.2 ⟨mem_image.2 ⟨h, (mem_filter.1 hh).1, rfl⟩, ?_⟩, rfl⟩
    exact ((hlabel h i).resolve_left (by simp [(mem_filter.1 hh).2 i hi])).2
  have atypical : σ ^ (s + 1) * #{h ∈ G | ¬#{i ∈ J | label h i = ∅} ≤ s} ≤ 2 ^ #J * Fintype.card H :=
    calc _ ≤ σ ^ (s + 1) * ∑ T ∈ J.powersetCard (s + 1), #{h ∈ G | ∀ i ∈ T, label h i = ∅} := by
          refine Nat.mul_le_mul_left _ (le_trans (card_le_card fun h hh => ?_) card_biUnion_le)
          obtain ⟨T, sub, size⟩ := exists_subset_card_eq (Nat.add_one_le_of_lt (not_le.1 (mem_filter.1 hh).2))
          exact mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨sub.trans (filter_subset _ _), size⟩,
            mem_filter.2 ⟨(mem_filter.1 hh).1, fun i hi => (mem_filter.1 (sub hi)).2⟩⟩
      _ ≤ _ := by
        grw [Finset.mul_sum, sum_le_card_nsmul _ _ _ unlabelled, card_powersetCard, smul_eq_mul, Nat.choose_le_two_pow]
  have pos : 0 < σ ^ (s + 1) * #G := lt_of_lt_of_le (by have := Fintype.card_pos (α := H); positivity) dense
  have typical : #G ≤ 2 * #{h ∈ G | #{i ∈ J | label h i = ∅} ≤ s} := by
    have split := card_filter_add_card_filter_not (s := G) fun h => #{i ∈ J | label h i = ∅} ≤ s
    exact Nat.le_of_mul_le_mul_left (by rw [← split] at dense ⊢; linarith) (Nat.pos_of_mul_pos_right pos)
  obtain ⟨G', sub, size, constant⟩ :=
    exists_constant_labels {h ∈ G | #{i ∈ J | label h i = ∅} ≤ s} label (J := J) (n := K + 1) fun i hi =>
      (card_le_card (t := insert ∅ (𝓟 i)) (image_subset_iff.2 fun h _ =>
        mem_insert.2 ((hlabel h i).symm.imp And.left And.left))).trans
          ((card_insert_le _ _).trans (Nat.succ_le_succ (few i hi)))
  have large := typical.trans (Nat.mul_le_mul_left 2 size)
  obtain ⟨h₀, mem⟩ : G'.Nonempty :=
    card_pos.1 (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left ((Nat.pos_of_mul_pos_left pos).trans_le large)))
  refine ⟨G', sub.trans (filter_subset _ _), _, (mem_filter.1 (sub mem)).2, large, fun i hi => ?_⟩
  obtain ⟨hJ, out⟩ := mem_sdiff.1 hi
  obtain ⟨P, same⟩ := constant i hJ
  have labelled (h) (hh : h ∈ G') : P ∈ 𝓟 i ∧ (word h i, top h i) ∈ P :=
    (same h hh ▸ hlabel h i).resolve_right fun empty => out (mem_filter.2 ⟨hJ, (same h₀ mem).trans empty.1⟩)
  exact ⟨P, pieces i hJ P (labelled h₀ mem).1, fun h hh => (labelled h hh).2⟩

end ShamirLeakage.Affine
