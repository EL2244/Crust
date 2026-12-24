import Foundations.Model

/-! Layered circuits over an arbitrary kind of gate: composition in series and in parallel, padding, and
indexing of the gates. -/

noncomputable section

namespace Pke

variable {X Y : Type} {G G' : Set (X → F2) → (X → F2) → Prop} {n n' r r' : ℕ} {A S : Set (X → F2)}

theorem Layers.subset (h : Layers G n A r S) : A ⊆ S := by
  induction h with
  | start => exact subset_rfl
  | layer g _ _ ih => exact ih.trans Set.subset_union_left

/-- An input wire is available to each gate of the circuit. -/
theorem Layers.with_input {w : X → F2} (h : Layers G n A r S) (hw : w ∈ A) :
    Layers (fun T g => w ∈ T ∧ G T g) n A r S := by
  induction h with
  | start => exact .start
  | layer g h hg ih => exact ih.layer g fun i => ⟨h.subset hw, hg i⟩

theorem Layers.of_zero (h : Layers G n A 0 S) : S = A := by
  cases h; rfl

theorem Layers.of_succ (h : Layers G n A (r + 1) S) :
    ∃ (T : Set (X → F2)) (g : Fin n → X → F2), Layers G n A r T ∧ (∀ i, G T (g i)) ∧ S = T ∪ Set.range g := by
  cases h with
  | layer g h hg => exact ⟨_, g, h, hg, rfl⟩

/-- The gates of a layer may be indexed by an arbitrary type of cardinality `n`. -/
theorem Layers.layer_of_card {κ : Type} [Fintype κ] (hκ : Fintype.card κ = n) (g : κ → X → F2)
    (h : Layers G n A r S) (hg : ∀ i, G S (g i)) : Layers G n A (r + 1) (S ∪ Set.range g) := by
  have e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  have := h.layer (g ∘ e) fun i => hg _
  rwa [e.surjective.range_comp] at this

/-- A layer with at most `n` gates is completed to full width by an idle gate. -/
theorem Layers.layer_of_card_le {κ : Type} [Fintype κ] (hκ : Fintype.card κ ≤ n) (g : κ → X → F2)
    (h : Layers G n A r S) (hg : ∀ i, G S (g i)) (idle : ∃ g₀, G S g₀) :
    ∃ T, Layers G n A (r + 1) T ∧ S ⊆ T ∧ ∀ i, g i ∈ T := by
  obtain ⟨g₀, h₀⟩ := idle
  refine ⟨_, h.layer_of_card (κ := κ ⊕ Fin (n - Fintype.card κ)) (by simp [hκ]) (Sum.elim g fun _ => g₀)
    (by rintro (i | i); exacts [hg i, h₀]), Set.subset_union_left, fun i => Or.inr ⟨Sum.inl i, rfl⟩⟩

/-- Composition in series: a circuit on `X` is stacked, along `f`, on a circuit on `Y`. For a set of wires,
the operator `cl` gives the functions that a gate can read from it at no cost. -/
theorem Layers.stack {H : Set (Y → F2) → (Y → F2) → Prop} {B T : Set (Y → F2)} (f : Y → X)
    (cl : Set (Y → F2) → Set (Y → F2)) (hcl : ∀ T, T ⊆ cl T) (hmono : Monotone cl)
    (hG : ∀ S T g, (∀ w ∈ S, (fun y => w (f y)) ∈ cl T) → G S g → H T fun y => g (f y))
    (h : Layers G n A r S) (hT : Layers H n B r' T) (hA : ∀ w ∈ A, (fun y => w (f y)) ∈ cl T) :
    ∃ T', Layers H n B (r + r') T' ∧ T ⊆ T' ∧ ∀ w ∈ S, (fun y => w (f y)) ∈ cl T' := by
  induction h with
  | start => exact ⟨T, by simpa using hT, subset_rfl, hA⟩
  | @layer r S g _ hg ih =>
    obtain ⟨T', h1, h2, h3⟩ := ih
    refine ⟨_, by rw [Nat.add_right_comm]; exact h1.layer (fun i y => g i (f y)) fun i => hG _ _ _ h3 (hg i),
      h2.trans Set.subset_union_left, ?_⟩
    rintro w (hw | ⟨i, rfl⟩)
    · exact hmono Set.subset_union_left (h3 w hw)
    · exact hcl _ (Or.inr ⟨i, rfl⟩)

/-- Padding: the number of layers, their width and the class of gates may all be enlarged. -/
theorem Layers.pad (hG : ∀ S T g, S ⊆ T → G S g → G' T g) (idle : ∀ T, A ⊆ T → ∃ g₀, G' T g₀)
    (h : Layers G n A r S) (hn : n ≤ n') (hr : r ≤ r') : ∃ T, Layers G' n' A r' T ∧ S ⊆ T := by
  have wide : ∃ T, Layers G' n' A r T ∧ S ⊆ T := by
    clear hr
    induction h with
    | start => exact ⟨A, .start, subset_rfl⟩
    | layer g _ hg ih =>
      obtain ⟨T, h1, h2⟩ := ih
      obtain ⟨T', h3, h4, h5⟩ := h1.layer_of_card_le (by simpa using hn) g (fun i => hG _ _ _ h2 (hg i))
        (idle T h1.subset)
      exact ⟨T', h3, Set.union_subset (h2.trans h4) (Set.range_subset_iff.2 h5)⟩
  induction hr with
  | refl => exact wide
  | step _ ih =>
    obtain ⟨T, h1, h2⟩ := ih
    obtain ⟨g₀, h₀⟩ := idle T h1.subset
    exact ⟨_, h1.layer (fun _ => g₀) fun _ => h₀, h2.trans Set.subset_union_left⟩

/-- A finite family of circuits composed in parallel. -/
theorem Layers.parallel {ι : Type} [Fintype ι] {Gs : ι → Set (X → F2) → (X → F2) → Prop} {ns : ι → ℕ}
    (hG : ∀ i S T g, S ⊆ T → Gs i S g → G T g) {Ss : ι → Set (X → F2)} (h : ∀ i, Layers (Gs i) (ns i) A r (Ss i)) :
    ∃ T, Layers G (∑ i, ns i) A r T ∧ ∀ i, Ss i ⊆ T := by
  induction r generalizing Ss with
  | zero => exact ⟨A, .start, fun i => (h i).of_zero.subset⟩
  | succ r ih =>
    choose T g h1 h2 h3 using fun i => (h i).of_succ
    obtain ⟨U, hU, hT⟩ := ih h1
    refine ⟨_, hU.layer_of_card (κ := Σ i, Fin (ns i)) (by simp) (fun p => g p.1 p.2)
      fun p => hG _ _ _ _ (hT _) (h2 _ _), fun i => ?_⟩
    rw [h3 i]
    exact Set.union_subset_union (hT i) (Set.range_subset_iff.2 fun j => ⟨⟨i, j⟩, rfl⟩)

/-- Two circuits composed in parallel. -/
theorem Layers.union {G₁ G₂ : Set (X → F2) → (X → F2) → Prop} {S' : Set (X → F2)}
    (hG₁ : ∀ S T g, S ⊆ T → G₁ S g → G T g) (hG₂ : ∀ S T g, S ⊆ T → G₂ S g → G T g)
    (h : Layers G₁ n A r S) (h' : Layers G₂ n' A r S') : ∃ T, Layers G (n + n') A r T ∧ S ⊆ T ∧ S' ⊆ T := by
  obtain ⟨T, h1, h2⟩ := Layers.parallel (G := G) (ι := Bool) (Gs := fun b => cond b G₁ G₂) (ns := fun b => cond b n n')
    (Ss := fun b => cond b S S') (by rintro (_ | _); exacts [hG₂, hG₁]) (by rintro (_ | _); exacts [h', h])
  exact ⟨T, by simpa using h1, h2 true, h2 false⟩

/-- A layered circuit described by its gates, indexed by layer and by position in the layer. -/
theorem layers_iff : Layers G n A r S ↔ ∃ g : Fin r → Fin n → X → F2,
    (∀ l i, G (A ∪ {w | ∃ l' < l, ∃ i', w = g l' i'}) (g l i)) ∧ S = A ∪ {w | ∃ l i, w = g l i} := by
  induction r generalizing S with
  | zero => exact ⟨fun h => ⟨nofun, nofun, by simp [h.of_zero]⟩, fun ⟨g, _, h⟩ => by
      obtain rfl : S = A := by simpa using h
      exact .start⟩
  | succ r ih =>
    have below (g : Fin (r + 1) → Fin n → X → F2) (l : Fin r) :
        {w | ∃ l' < l.castSucc, ∃ i', w = g l' i'} = {w | ∃ l' < l, ∃ i', w = g (Fin.castSucc l') i'} := by
      ext w
      simp [Fin.exists_fin_succ', (Fin.castSucc_lt_last l).not_gt]
    have top (g : Fin (r + 1) → Fin n → X → F2) :
        {w | ∃ l' < Fin.last r, ∃ i', w = g l' i'} = {w | ∃ l i, w = g (Fin.castSucc l) i} := by
      ext w
      simp [Fin.exists_fin_succ']
    have all (g : Fin (r + 1) → Fin n → X → F2) : A ∪ {w | ∃ l i, w = g l i} =
        A ∪ {w | ∃ l i, w = g (Fin.castSucc l) i} ∪ Set.range (g (Fin.last r)) := by
      ext w
      simp [Fin.exists_fin_succ', or_assoc, eq_comm]
    constructor
    · intro h
      obtain ⟨T, g', h1, h2, rfl⟩ := h.of_succ
      obtain ⟨g, h3, rfl⟩ := ih.1 h1
      refine ⟨Fin.snoc (α := fun _ => Fin n → X → F2) g g', fun l i => ?_, by simp [all]⟩
      induction l using Fin.lastCases with
      | last => simpa [top] using h2 i
      | cast l => simpa [below] using h3 l i
    · rintro ⟨g, h, rfl⟩
      rw [all]
      refine (ih.2 ⟨fun l => g l.castSucc, fun l i => ?_, rfl⟩).layer _ fun i => ?_
      · simpa [below] using h l.castSucc i
      · simpa [top] using h (Fin.last r) i

end Pke
