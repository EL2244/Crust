import Foundations.Bits.Affine

/-! The definition of parity branching programs with affine labels, and basic constructions on sets of nodes.
Size counts the nodes other than the source. -/

noncomputable section

namespace Pke

open Submodule

/-- The functions available to a new node: sums of products of a node of `N` with a label from `L`. -/
def nextNodes {X : Type} (L N : Set (X → F2)) : Submodule F2 (X → F2) :=
  span F2 {h | ∃ p ∈ N, ∃ l ∈ L, h = p * l}

/-- `Nodes L n N` says that `N` consists of the functions at the source and at `n` more nodes, where each added
node is a sum of products of an earlier node with a label from `L`. -/
inductive Nodes {X : Type} (L : Set (X → F2)) : ℕ → Set (X → F2) → Prop
  | start : Nodes L 0 {1}
  | node {n : ℕ} {N : Set (X → F2)} {g : X → F2} : Nodes L n N → g ∈ nextNodes L N → Nodes L (n + 1) (insert g N)

section General
variable {X Y : Type} {L N M : Set (X → F2)} {n m : ℕ} {p g l : X → F2}

theorem mul_mem_nextNodes (hp : p ∈ span F2 N) (hl : l ∈ span F2 L) : p * l ∈ nextNodes L N := by
  induction hp, hl using span_induction₂ with
  | mem_mem p l hp hl => exact subset_span ⟨p, hp, l, hl, rfl⟩
  | zero_left => simp
  | zero_right => simp
  | add_left p q l _ _ _ hp hq => rw [add_mul]; exact add_mem hp hq
  | add_right p l k _ _ _ hl hk => rw [mul_add]; exact add_mem hl hk
  | smul_left c p l _ _ h => rw [smul_mul_assoc]; exact smul_mem _ c h
  | smul_right c p l _ _ h => rw [mul_smul_comm]; exact smul_mem _ c h

/-- If a linear map takes every product of a node and a label into a subspace, it takes every possible new
node into that subspace. -/
theorem map_mem_of_mem_nextNodes (φ : (X → F2) →ₗ[F2] (Y → F2)) {W : Submodule F2 (Y → F2)}
    (h : ∀ p ∈ N, ∀ l ∈ L, φ (p * l) ∈ W) (hg : g ∈ nextNodes L N) : φ g ∈ W := by
  refine (span_le (p := W.comap φ)).2 ?_ hg
  rintro _ ⟨p, hp, l, hl, rfl⟩
  exact h p hp l hl

theorem nextNodes_mono (h : N ⊆ span F2 M) : nextNodes L N ≤ nextNodes L M := fun _ hg =>
  map_mem_of_mem_nextNodes LinearMap.id (fun _ hp _ hl => mul_mem_nextNodes (h hp) (subset_span hl)) hg

theorem Nodes.one_mem (h : Nodes L n N) : 1 ∈ N := by
  induction h with
  | start => rfl
  | node _ _ ih => exact Set.mem_insert_of_mem _ ih

/-- Appending a second program whose source is replaced by a sum `p` of nodes of the first program. -/
theorem Nodes.append (hN : Nodes L n N) (hp : p ∈ span F2 N) (hM : Nodes L m M) :
    ∃ N', Nodes L (n + m) N' ∧ N ⊆ N' ∧ ∀ q ∈ M, p * q ∈ insert p N' := by
  induction hM with
  | start => exact ⟨N, hN, subset_rfl, by simp⟩
  | @node m M g _ hg ih =>
    obtain ⟨N', hN', hsub, hmul⟩ := ih
    have hspan : ∀ q ∈ M, p * q ∈ span F2 N' := fun q hq => by
      rcases hmul q hq with h | h
      · rw [h]; exact span_mono hsub hp
      · exact subset_span h
    have hnew : p * g ∈ nextNodes L N' :=
      map_mem_of_mem_nextNodes (LinearMap.mulLeft F2 p) (fun q hq l hl => by
        simpa [mul_assoc] using mul_mem_nextNodes (hspan q hq) (subset_span hl)) hg
    refine ⟨insert (p * g) N', hN'.node hnew, hsub.trans (Set.subset_insert _ _), ?_⟩
    rintro q (rfl | hq)
    · simp
    · exact Set.insert_subset_insert (Set.subset_insert _ _) (hmul q hq)

end General

variable {α β : Type} [Bits α] [Bits β] {S T n m : ℕ} {N W V : Set (α → F2)} {p q f g l : α → F2}

/-- Some parity branching program with at most `S` nodes other than the source computes `f`. -/
def HasProg (f : α → F2) (S : ℕ) : Prop := ∃ n ≤ S, ∃ N, Nodes (inputs α) n N ∧ f ∈ N

/-- Each output bit of `f` is computed by a program of size `S`. -/
def HasProgs (f : α → β) (S : ℕ) : Prop := ∀ j, HasProg (fun x => bit j (f x)) S

theorem one_mem_inputs : (1 : α → F2) ∈ inputs α := const_mem_inputs 1

theorem affSpan_inputs : affSpan (inputs α) = span F2 (inputs α) := by
  rw [affSpan, Set.insert_eq_of_mem one_mem_inputs]

theorem isAffine_iff_mem_span : IsAffine f ↔ f ∈ span F2 (inputs α) := by
  rw [← affSpan_inputs]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem IsAffine.mul_mem_nextNodes (hl : IsAffine l) (hp : p ∈ span F2 N) : p * l ∈ nextNodes (inputs α) N :=
  Pke.mul_mem_nextNodes hp (isAffine_iff_mem_span.1 hl)

theorem span_le_nextNodes : span F2 N ≤ nextNodes (inputs α) N := fun p hp => by
  simpa using mul_mem_nextNodes hp (subset_span one_mem_inputs)

/-- A new node, with its terms grouped by letter. -/
theorem exists_eq_sum_bit (hg : g ∈ nextNodes (inputs α) N) :
    ∃ p₀ ∈ span F2 N, ∃ p : Idx α → α → F2, (∀ j, p j ∈ span F2 N) ∧ g = p₀ + ∑ j, p j * bit j := by
  classical
  induction hg using span_induction with
  | mem h hh =>
    obtain ⟨p, hp, l, (⟨j, rfl⟩ | ⟨c, rfl⟩), rfl⟩ := hh
    · refine ⟨0, zero_mem _, Pi.single j p, fun i => ?_, ?_⟩
      · rw [Pi.single_apply]
        split_ifs
        exacts [subset_span hp, zero_mem _]
      · simp [Pi.single_apply]
    · exact ⟨c • p, smul_mem _ c (subset_span hp), 0, fun _ => zero_mem _, by ext x; simp [mul_comm]⟩
  | zero => exact ⟨0, zero_mem _, 0, fun _ => zero_mem _, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨p₀, hp₀, p, hp, rfl⟩ := h
    obtain ⟨q₀, hq₀, q, hq, rfl⟩ := h'
    refine ⟨p₀ + q₀, add_mem hp₀ hq₀, p + q, fun j => add_mem (hp j) (hq j), ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | smul c _ _ h =>
    obtain ⟨p₀, hp₀, p, hp, rfl⟩ := h
    exact ⟨c • p₀, smul_mem _ c hp₀, c • p, fun j => smul_mem _ c (hp j), by simp [Finset.smul_sum, smul_mul_assoc]⟩

/-- A new node, with its terms grouped by earlier node. -/
theorem exists_eq_sum_affine {ι : Type} {s : Finset ι} {p : ι → α → F2} (hg : g ∈ nextNodes (inputs α) (p '' s)) :
    ∃ a : ι → α → F2, (∀ u, IsAffine (a u)) ∧ g = ∑ u ∈ s, p u * a u := by
  classical
  simp only [isAffine_iff_mem_span]
  induction hg using span_induction with
  | mem h hh =>
    obtain ⟨_, ⟨u, hu, rfl⟩, l, hl, rfl⟩ := hh
    refine ⟨Pi.single u l, fun i => ?_, ?_⟩
    · rw [Pi.single_apply]
      split_ifs
      exacts [subset_span hl, zero_mem _]
    · simp [Pi.single_apply, Finset.mem_coe.1 hu]
  | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨b, hb, rfl⟩ := h'
    exact ⟨a + b, fun j => add_mem (ha j) (hb j), by simp [mul_add, Finset.sum_add_distrib]⟩
  | smul c _ _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨c • a, fun j => smul_mem _ c (ha j), by simp [Finset.smul_sum, mul_smul_comm]⟩

/-! ## Functions that are sums of nodes -/

/-- There is a single program, with at most `S` nodes other than the source, such that each function in `W` is
a sum of its nodes. -/
def Spans (W : Set (α → F2)) (S : ℕ) : Prop := ∃ n ≤ S, ∃ N, Nodes (inputs α) n N ∧ W ⊆ span F2 N

theorem Spans.mono (h : Spans W S) (hST : S ≤ T) : Spans W T :=
  let ⟨n, hn, hN⟩ := h; ⟨n, hn.trans hST, hN⟩

theorem Spans.of_subset_affSpan (h : Spans W S) (hV : V ⊆ affSpan W) : Spans V S := by
  obtain ⟨n, hn, N, hN, hW⟩ := h
  exact ⟨n, hn, N, hN, hV.trans (span_le.2 (Set.insert_subset (subset_span hN.one_mem) hW))⟩

theorem Spans.subset (h : Spans W S) (hV : V ⊆ W) : Spans V S :=
  h.of_subset_affSpan (hV.trans subset_affSpan)

theorem Spans.single (h : Spans W S) (hf : f ∈ span F2 W) : Spans {f} S :=
  h.of_subset_affSpan (Set.singleton_subset_iff.2 (span_mono (Set.subset_insert _ _) hf))

theorem Spans.one : Spans {(1 : α → F2)} S := ⟨0, Nat.zero_le _, _, .start, subset_span⟩

theorem HasProg.spans (h : HasProg f S) : Spans {f} S :=
  let ⟨n, hn, N, hN, hf⟩ := h; ⟨n, hn, N, hN, Set.singleton_subset_iff.2 (subset_span hf)⟩

theorem Spans.hasProg (h : Spans {f} S) : HasProg f (S + 1) :=
  let ⟨n, hn, _, hN, hf⟩ := h
  ⟨n + 1, Nat.succ_le_succ hn, _, hN.node (span_le_nextNodes (hf rfl)), Set.mem_insert _ _⟩

theorem Spans.insert_mul (h : Spans W S) (hp : p ∈ affSpan W) (hq : Spans {q} T) :
    Spans (insert (p * q) W) (S + T) := by
  obtain ⟨n, hn, N, hN, hW⟩ := h
  obtain ⟨m, hm, M, hM, hq⟩ := hq
  have hpN : p ∈ span F2 N := span_le.2 (Set.insert_subset (subset_span hN.one_mem) hW) hp
  obtain ⟨N', hN', hsub, hmul⟩ := hN.append hpN hM
  refine ⟨n + m, Nat.add_le_add hn hm, N', hN', Set.insert_subset ?_ (hW.trans (span_mono hsub))⟩
  refine (span_le (p := (span F2 N').comap (LinearMap.mulLeft F2 p))).2 (fun r hr => ?_) (hq rfl)
  rcases hmul r hr with h | h
  · exact (h.symm ▸ span_mono hsub hpN : p * r ∈ span F2 N')
  · exact subset_span h

theorem Spans.union_mul {ι : Type} (s : Finset ι) {p q : ι → α → F2} {T : ι → ℕ} (h : Spans W S)
    (hp : ∀ i ∈ s, p i ∈ affSpan W) (hq : ∀ i ∈ s, Spans {q i} (T i)) :
    Spans (W ∪ (fun i => p i * q i) '' s) (S + ∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert i s hi ih =>
    have := (ih (fun j hj => hp j (by simp [hj])) (fun j hj => hq j (by simp [hj]))).insert_mul
      (affSpan_mono Set.subset_union_left (hp i (by simp))) (hq i (by simp))
    rw [Finset.sum_insert hi, Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
    exact this.mono (by omega)

theorem Spans.insert_sum_mul {ι : Type} (s : Finset ι) {p q : ι → α → F2} {T : ι → ℕ} (h : Spans W S)
    (hf : f ∈ affSpan W) (hp : ∀ i ∈ s, p i ∈ affSpan W) (hq : ∀ i ∈ s, Spans {q i} (T i)) :
    Spans (insert (f + ∑ i ∈ s, p i * q i) W) (S + ∑ i ∈ s, T i) := by
  refine (h.union_mul s hp hq).of_subset_affSpan (Set.insert_subset (add_mem ?_ (sum_mem fun i hi => ?_)) ?_)
  · exact affSpan_mono Set.subset_union_left hf
  · exact subset_affSpan (Or.inr ⟨i, hi, rfl⟩)
  · exact fun w hw => subset_affSpan (Or.inl hw)

theorem Spans.mul (hp : Spans {p} S) (hq : Spans {q} T) : Spans {p * q} (S + T) :=
  (hp.insert_mul (p := p) (subset_affSpan rfl) hq).subset (by simp)

theorem Spans.add (hp : Spans {p} S) (hq : Spans {q} T) : Spans {p + q} (S + T) :=
  (hp.insert_mul (p := 1) (const_mem_affSpan 1) hq).single (add_mem (subset_span (by simp)) (subset_span (by simp)))

theorem Spans.sum {ι : Type} (s : Finset ι) {q : ι → α → F2} {T : ι → ℕ} (hq : ∀ i ∈ s, Spans {q i} (T i)) :
    Spans {∑ i ∈ s, q i} (∑ i ∈ s, T i) := by
  have := (Spans.one (S := 0)).insert_sum_mul s (p := fun _ => 1) (zero_mem _) (fun _ _ => const_mem_affSpan 1) hq
  simpa using this.subset (V := {0 + ∑ i ∈ s, 1 * q i}) (by simp)

end Pke
