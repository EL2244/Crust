import Shared.Complexity.PolyTime.Calculus.List

/-! Listed types: quantification over them, exhaustive search in them, and tabulating and looking up functions
defined on them. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {β ι : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (ι a)]

@[ptime] theorem PTime.sorted {s : ∀ a, Finset (β a)} (hs : PTime e s) : PTime e fun a => sorted (s a) := hs

@[ptime] theorem PTime.univ [∀ a, Fintype (ι a)] (h : Listed e ι) : PTime e fun a => (Finset.univ : Finset (ι a)) :=
  PTime.congr (f := fun a => allOf (ι a)) (g := fun _ => Complexity.sorted Finset.univ) h fun _ => allOf_eq.symm

variable [∀ a, Finite (ι a)]

@[ptime] theorem PTime.allOf (h : Listed e ι) : PTime e fun a => allOf (ι a) := h

/-- A type is listed if some computed list contains all of its elements. -/
theorem Listed.of_list {l : ∀ a, List (ι a)} (hl : PTime e l) (h : ∀ a i, i ∈ l a) : Listed e ι := by
  classical
  exact hl.toFinset.sorted.congr fun a => congrArg sorted (Finset.ext fun i => by simp [h])

theorem Listed.bounded (h : Listed e ι) : Bounded e ι :=
  ⟨_, PTime.size h, fun _ i => size_enc_le_of_mem (mem_allOf i)⟩

theorem PDec.all {p : ∀ a, ι a → Prop} (h : Listed e ι) (hp : PDec (ext e ι) fun x => p x.1 x.2) :
    PDec e fun a => ∀ i, p a i := (PDec.ballList h hp).congr fun _ => by simp
@[ptime] theorem PDec.ex {p : ∀ a, ι a → Prop} (h : Listed e ι) (hp : PDec (ext e ι) fun x => p x.1 x.2) :
    PDec e fun a => ∃ i, p a i := (PDec.bexList h hp).congr fun _ => by simp

/-- A witness of a decidable property is found by searching through all elements of a listed type. -/
theorem PDec.exists_ptime {p : ∀ a, ι a → Prop} (h : Listed e ι) (hp : PDec (ext e ι) fun x => p x.1 x.2)
    (ex : ∀ a, ∃ i, p a i) : ∃ i : ∀ a, ι a, PTime e i ∧ ∀ a, p a (i a) := by
  classical
  have found (a) : ∃ i, (allOf (ι a)).find? (fun i => decide (p a i)) = some i :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 (by simpa using ex a))
  choose i hi using found
  exact ⟨i, .of_some ((PTime.find? h (.decide hp)).congr fun a => (hi a).symm),
    fun a => by simpa using List.find?_some (hi a)⟩

/-- An element of a listed type that a decidable property singles out is computed in polynomial time. -/
theorem PTime.of_unique {p : ∀ a, ι a → Prop} {f : ∀ a, ι a} (h : Listed e ι)
    (hp : PDec (ext e ι) fun x => p x.1 x.2) (unique : ∀ a i, p a i ↔ i = f a) : PTime e f :=
  let ⟨_, hi, good⟩ := PDec.exists_ptime h hp fun a => ⟨f a, (unique a _).2 rfl⟩
  hi.congr fun a => ((unique a _).1 (good a)).symm

variable {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)]

/-- A function is coded by its graph, so computing the one is computing the other. -/
theorem PTime.graph_iff {f : ∀ a i, δ a i} :
    (PTime e fun a => (Complexity.allOf (ι a)).map fun i => (⟨i, f a i⟩ : Σ i, δ a i)) ↔ PTime e f := .rfl

/-- Building the table of a function on a listed type. -/
theorem PTime.lam {f : ∀ a i, δ a i} (h : Listed e ι) (hf : PTime (ext e ι) fun p => f p.1 p.2) : PTime e f :=
  graph_iff.1 (by ptime)

/-- Reading a computed table at a computed index. -/
theorem PTime.app (f : ∀ a i, δ a i) (i : ∀ a, ι a) (hf : PTime e f) (hi : PTime e i) :
    PTime e fun a => f a (i a) := by
  classical
  have graph := graph_iff.2 hf
  have found : PTime e fun a => ((Complexity.allOf (ι a)).map fun i => (⟨i, f a i⟩ : Σ i, δ a i)).find?
      fun p => Decidable.decide (p.1 = i a) := graph.find? (by ptime)
  have row : PTime e fun a => Option.some (⟨i a, f a (i a)⟩ : Σ i, δ a i) := by
    refine found.congr fun a => ?_
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨i a, mem_allOf _, decide_eq_true rfl⟩ :
        ((Complexity.allOf (ι a)).find? fun j => Decidable.decide (j = i a)).isSome)
    obtain rfl : j = i a := by simpa using List.find?_some hj
    simp [List.find?_map, Function.comp_def, hj]
  exact row.of_some.sigmaSnd

/-- A computed table, viewed as a function of an additional variable. -/
theorem PTime.unlam {f : ∀ a i, δ a i} (hf : PTime e f) : PTime (ext e ι) fun p => f p.1 p.2 :=
  .app (fun p : Σ a, ι a => f p.1) _ hf.weaken .var

/-- Any fixed function whose domain is a fixed finite type is computed in polynomial time. -/
theorem PTime.of_finite {β γ : Type} [Coded β] [Coded γ] [Finite β] (f : β → γ) :
    PTime (ext e fun _ => β) fun p => f p.2 := (PTime.const f).unlam

/-- The index type of a computed table is listed. -/
theorem PTime.listed {f : ∀ a i, δ a i} (hf : PTime e f) : Listed e ι :=
  have keys : PTime e fun a => ((Complexity.allOf (ι a)).map fun i => (⟨i, f a i⟩ : Σ i, δ a i)).map Sigma.fst :=
    (graph_iff.2 hf).map (by ptime)
  keys.congr fun _ => by simp [Function.comp_def]

/-! ## Inverses found by search -/
section Inverse
variable {κ : α → Type} [∀ a, Coded (κ a)] {c : ∀ a, ι a → κ a}

/-- Computing the preimage of a point under an injective map, when it exists. -/
theorem PTime.exists_preimage (hc : PTime e c) (inj : ∀ a, Function.Injective (c a)) :
    ∃ o : ∀ a, κ a → Option (ι a), PTime (ext e κ) (fun p => o p.1 p.2) ∧
      ∀ a k {γ : Type} (f : ι a → γ) (g : κ a → γ), Function.extend (c a) f g k = (o a k).elim (g k) f := by
  classical
  have := hc.listed
  refine ⟨fun a k => (Complexity.allOf (ι a)).find? fun i => Decidable.decide (c a i = k), by ptime, fun a k γ f g => ?_⟩
  dsimp only
  cases h : (Complexity.allOf (ι a)).find? fun i => Decidable.decide (c a i = k) with
  | none => exact Function.extend_apply' _ _ _ (by simpa using h)
  | some i =>
    obtain rfl : c a i = k := by simpa using List.find?_some h
    exact (inj a).extend_apply ..

variable [∀ a, Finite (κ a)]

theorem PTime.extend {f : ∀ a, ι a → β a} {g : ∀ a, κ a → β a} (hc : PTime e c) (inj : ∀ a, Function.Injective (c a))
    (hf : PTime e f) (hg : PTime e g) : PTime e fun a => Function.extend (c a) (f a) (g a) := by
  obtain ⟨o, ho, eq⟩ := hc.exists_preimage inj
  refine .lam hg.listed ?_
  simp only [eq]
  exact ho.optionElim hg.unlam hf.weaken.unlam

/-- For a computed bijection between listed types, the inverse is computed too. -/
theorem PTime.equiv_symm {φ : ∀ a, ι a ≃ κ a} (h : Listed e κ)
    (hφ : PTime e fun a i => φ a i) : PTime e fun a k => (φ a).symm k :=
  have := hφ.listed
  .lam h (of_unique (p := fun (x : Σ a, κ a) i => φ x.1 i = x.2) (by ptime)
    (.eq hφ.weaken.unlam (by ptime)) fun _ _ => (Equiv.eq_symm_apply _).symm)
end Inverse

/-! ## Indexing by a fixed finite type -/

variable {I : Type} [Coded I] [Finite I]

/-- A tuple indexed by a fixed finite type is computed as soon as each of its entries is. -/
theorem PTime.pi_const {δ : α → I → Type} [∀ a i, Coded (δ a i)] {f : ∀ a i, δ a i} (h : ∀ i, PTime e fun a => f a i) :
    PTime e f :=
  .lam (.const I) (PTree.of_cover .var (fun i a => ⟨a, i⟩) (fun p => ⟨p.1, rfl⟩) fun i => (h i).pull id PTree.self.fst)

/-- Selection, by a computed index, among finitely many computed values. -/
theorem PTime.constCases {f : I → ∀ a, β a} {i : α → I} (h : ∀ i, PTime e (f i))
    (hi : PTime e i) : PTime e fun a => f (i a) a := PTime.app (fun a i => f i a) i (.pi_const h) hi

/-- A fixed predicate on a fixed finite type is decided at a computed element. -/
theorem PDec.of_finite (p : I → Prop) {x : α → I} (hx : PTime e x) : PDec e fun a => p (x a) :=
  open Classical in PTime.app (fun _ b => decide (p b)) x (.const _) hx

end Complexity
