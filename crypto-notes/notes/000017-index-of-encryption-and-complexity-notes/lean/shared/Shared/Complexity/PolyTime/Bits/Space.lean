import Shared.Complexity.PolyTime.Bits.Affine

/-! Families of spaces of bit strings with polynomial-time reading and writing of elements, and the evaluation
of affine maps into such spaces. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y ι : α → Type}
  [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (ι a)]

/-- The table of the bits of an element suffices to compute the element. -/
def POfBits (e : α → Tree) (Y : α → Type) [∀ a, Coded (Y a)] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] : Prop :=
  PTime (fun p : Σ a, Y a => .node (e p.1) (enc (bits p.2))) fun p => p.2

/-- One can list the positions, read bits, and build an element from its bits. -/
structure PSpace (e : α → Tree) (X : α → Type) [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] :
    Prop where
  idx : Listed e fun a => Idx (X a)
  read : PBits e X
  write : POfBits e X

namespace PSpace
theorem pull (h : PSpace e X) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PSpace e' fun a => X (φ a) :=
  ⟨h.idx.pull φ hφ, h.read.pull φ hφ,
    PTime.pull h.write (fun p : Σ a, X (φ a) => ⟨φ p.1, p.2⟩) ((hφ.pull Sigma.fst PTree.self.fst).node PTree.self.snd)⟩
/-- To compute an element it suffices to compute each of its bits. -/
theorem of_bits (h : PSpace e X) {x : ∀ a, X a} (hx : PTime (ext e fun a => Idx (X a)) fun p => bit p.2 (x p.1)) :
    PTime e x :=
  PTime.pull h.write (fun a => ⟨a, x a⟩) (PTree.self.node (PTime.lam (f := fun a => bits (x a)) h.idx hx))
theorem const (X : Type) [Finite X] [Bits X] [Faithful X] [Coded X] [Coded (Idx X)] : PSpace e fun _ => X := by
  have table : PTime (fun p : Σ _ : α, X => Tree.node (e p.1) (enc (bits p.2))) fun p => bits p.2 := PTree.self.snd
  exact ⟨.const _, .const _, PTime.of_unique (p := fun (p : Σ _ : α, X) (y : X) => bits y = bits p.2) (.const X)
    (.eq (.of_finite bits) table.weaken) fun _ _ => Faithful.inj.eq_iff⟩
@[ptime] theorem prod (h : PSpace e X) (h' : PSpace e Y) : PSpace e fun a => X a × Y a := by
  let code (p : Σ a, X a × Y a) : Tree := .node (e p.1) (enc (bits p.2))
  have base : PTree code fun p => e p.1 := PTree.self.fst
  have table : PTime code fun p => bits p.2 := PTree.self.snd
  exact ⟨h.idx.idxProd h'.idx, h.read.prod h'.read, PTime.pair
    ((h.pull _ base).of_bits (.app (fun q : Σ p : Σ a, X a × Y a, Idx (X p.1) => bits q.1.2) _ table.weaken
      PTime.var.inl))
    ((h'.pull _ base).of_bits (.app (fun q : Σ p : Σ a, X a × Y a, Idx (Y p.1) => bits q.1.2) _ table.weaken
      PTime.var.inr))⟩
@[ptime] theorem pi [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Bits (δ a i)] [∀ a i, Coded (δ a i)]
    [∀ a i, Coded (Idx (δ a i))] (hι : Listed e ι) (h : PSpace (ext e ι) fun p => δ p.1 p.2) :
    PSpace e fun a => ∀ i, δ a i := by
  let P := Σ a, ∀ i, δ a i
  let code (p : P) : Tree := .node (e p.1) (enc (bits p.2))
  have base : PTree code fun p => e p.1 := PTree.self.fst
  have table : PTime code fun p => bits p.2 := PTree.self.snd
  exact ⟨hι.idxPi h.idx, .pi h.read, PTime.lam (hι.pull _ base) ((h.pull _ (base.ext_map ι)).of_bits
    (.app (fun r : Σ q : Σ p : P, ι p.1, Idx (δ q.1.1 q.2) => bits r.1.1.2) _ table.weaken.weaken
      (PTime.var.weaken.sigmaMk .var)))⟩
theorem arrow [∀ a, Finite (ι a)] (hι : Listed e ι) (h : PSpace e X) : PSpace e fun a => ι a → X a :=
  pi hι (h.pull _ ptree_ext)
theorem cube {n : α → ℕ} (hn : PTime e n) : PSpace e fun a => Fin (n a) → F2 := arrow (.fin hn) (.const F2)
theorem matrix {κ : α → Type} [∀ a, Coded (κ a)] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (h : Listed e ι)
    (h' : Listed e κ) : PSpace e fun a => Matrix (ι a) (κ a) F2 :=
  arrow h (arrow h' (.const F2))

variable [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)]
/-- The element whose bits are given by a table is computed from the table. -/
theorem ofTable (h : PSpace e X) : PTime (ext e fun a => Idx (X a) → F2) fun p => (bitsEquiv (X p.1)).symm p.2 :=
  (h.pull _ ptree_ext).of_bits ((PTime.var (ι := fun a => Idx (X a) → F2)).unlam.congr fun _ => bit_bitsEquiv_symm ..)
theorem bounded (h : PSpace e X) : Bounded e X :=
  (Bounded.pi h.idx (.const F2)).of_surjective h.ofTable fun a => (bitsEquiv (X a)).symm.surjective
theorem pAdd (h : PSpace e X) : PAdd e X := by
  have read := h.read
  refine ⟨h.bounded, h.of_bits ((PTime.const 0).congr fun _ => bit_zero _), (h.pull _ ptree_ext).of_bits ?_⟩
  simp only [LinearBits.bit_add]
  ptime
theorem listed [∀ a, Finite (X a)] (h : PSpace e X) (bd : PBound e fun a => 2 ^ len (X a)) : Listed e X :=
  (Listed.pi h.idx (.const F2) (bd.of_le fun a => by simp [Nat.card_fun, len])).of_surjective h.ofTable
    fun a => (bitsEquiv (X a)).symm.surjective
end PSpace

@[ptime] theorem PTime.bitsEquiv_symm [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] {v : ∀ a, Idx (X a) → F2}
    (h : PSpace e X) (hv : PTime e v) : PTime e fun a => (bitsEquiv (X a)).symm (v a) :=
  PTime.subst (f := fun a v => (bitsEquiv (X a)).symm v) h.ofTable hv

omit [∀ a, Coded (X a)] in
theorem uProj_bitsEquiv_symm [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] :
    UProj e fun a v => (bitsEquiv (X a)).symm v :=
  ⟨fun _ j => .inl ⟨j, ()⟩, (PTime.var.sigmaMk (δ := fun _ _ => Idx F2) (.const ())).inl,
    fun _ v j => bit_bitsEquiv_symm j v⟩

theorem UAffine.eval {f : ∀ a, X a → Y a} {x : ∀ a, X a} (h : UAffine e f) (hX : PBits e X) (hY : PSpace e Y)
    (hx : PTime e x) : PTime e fun a => f a (x a) :=
  hY.of_bits ((h.pull _ ptree_ext).ptime (hX.pull _ ptree_ext) hx.weaken .var)

theorem UProj.eval {f : ∀ a, X a → Y a} {x : ∀ a, X a} (h : UProj e f) (hX : PBits e X) (hY : PSpace e Y)
    (hx : PTime e x) : PTime e fun a => f a (x a) := by
  obtain ⟨w, hw, eq⟩ := h
  refine hY.of_bits (PTime.congr (f := fun p => Complexity.wire (w p.1 p.2) (x p.1)) ?_ fun p => eq ..)
  unfold Complexity.wire
  ptime

variable [∀ a, AddCommGroup (Y a)] [∀ a, Module F2 (Y a)] [∀ a, LinearBits (Y a)]
omit [∀ a, Coded (X a)]

@[ptime] theorem UAffine.smul_const {c : ∀ a, X a → F2} {y : ∀ a, Y a} (hc : UAffine e c) (hY : PBits e Y)
    (hy : PTime e y) : UAffine e fun a x => c a x • y a :=
  Described.iff_bit.2 ((UAffine.mul_const (hc.pull _ ptree_ext) (.bit (hY.pull _ ptree_ext) .var hy.weaken)).congr
    fun _ _ => bit_smul ..)
omit [∀ a, Coded (Y a)] in
@[ptime] theorem UAffine.const_smul {c : α → F2} {f : ∀ a, X a → Y a} (hc : PTime e c) (hf : UAffine e f) :
    UAffine e fun a x => c a • f a x :=
  Described.iff_bit.2 ((UAffine.const_mul hc.weaken (.bit .var (hf.pull _ ptree_ext))).congr fun _ _ => bit_smul ..)

end Complexity
