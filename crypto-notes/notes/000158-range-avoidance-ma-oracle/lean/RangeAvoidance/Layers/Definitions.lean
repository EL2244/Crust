import RangeAvoidance.Strings

/-!
# Computing in layers

A table has an entry at each of the `2 ^ h` positions of a cube, so it is too large to write down. A computation in
layers makes polynomially many tables, one after another, and each entry is found in polynomial time from the entries
of the table before at the same position and at its `h` neighbours.

As everywhere in the calculus of polynomial time, `p` ranges over parameters, and time is polynomial in their code `e p`.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

section
variable {h : ℕ} {β γ σ : Type}

/-- The entries at a position (`none`) and at its neighbours (`some j`). -/
abbrev Around (h : ℕ) (σ : Type) : Type := Option (Fin h) → σ

/-- The neighbour of `a` in the direction `j`, and `a` itself for `none`. -/
def neighbour (a : Str h) (j : Option (Fin h)) : Str h := fun i => a i + if j = some i then 1 else 0

/-- What is seen of the table `T` from the position `a`. -/
def around (T : Str h → σ) (a : Str h) : Around h σ := fun j => T (neighbour a j)

/-- The layers that a rule makes of the table `T`. The rule is told the number of the layer and the position. -/
def layer (rule : ℕ → Str h → Around h σ → σ) (T : Str h → σ) : ℕ → Str h → σ
  | 0 => T
  | l + 1 => fun a => rule l a (around (layer rule T l) a)

/-- A computation in layers, on tables with entries in `β`. -/
structure Layers (h : ℕ) (β : Type) where
  /-- The number of bits at each position of a layer. -/
  width : ℕ
  /-- The number of layers after the first. -/
  depth : ℕ
  start : β → Str width
  rule : ℕ → Str h → Around h (Str width) → Str width

/-- The layer number `l` on the input `T`. -/
def Layers.run (L : Layers h β) (T : Str h → β) (l : ℕ) : Str h → Str L.width := layer L.rule (fun a => L.start (T a)) l

/-- An encoding from which Arthur can read `F T` without trusting Merlin (Lemma 8.8). The encoding of the table `T` is the
last layer of a computation. If any table `E` passes a local test at nearly all positions, then what is read from it
is, at nearly all positions, `F T` for one table `T`. -/
structure Encoding (F : (Str h → β) → Str h → γ) extends Layers h β where
  test : Str h → Around h (Str width) → Bool
  read : Str width → γ
  /-- The factor that is lost between failing the test and reading wrongly. -/
  loss : ℕ
  test_honest : ∀ T a, test a (around (toLayers.run T depth) a) = true
  read_honest : ∀ T a, read (toLayers.run T depth a) = F T a
  sound : ∀ E : Str h → Str width, ∃ T,
    (unif (Str h)).pr (fun a => read (E a) ≠ F T a) ≤ loss * (unif (Str h)).pr fun a => test a (around E a) = false

end

variable {α : Type} (e : α → Tree) {h : α → ℕ} {β γ : α → Type} [∀ p, Coded (β p)] [∀ p, Coded (γ p)]

/-- The computation has polynomially many layers, and each entry takes polynomial time. -/
structure Layers.Efficient (L : ∀ p, Layers (h p) (β p)) : Prop where
  width : PTime e fun p => (L p).width
  depth : PTime e fun p => (L p).depth
  start : PTime (ext e β) fun x => (L x.1).start x.2
  rule : PTime (ext e fun p => ℕ × Str (h p) × Around (h p) (Str (L p).width)) fun x => (L x.1).rule x.2.1 x.2.2.1 x.2.2.2

/-- The encoding is computed efficiently in layers, and testing and reading take polynomial time. -/
structure Encoding.Efficient {F : ∀ p, (Str (h p) → β p) → Str (h p) → γ p} (E : ∀ p, Encoding (F p)) : Prop where
  layers : Layers.Efficient e fun p => (E p).toLayers
  test : PTime (ext e fun p => Str (h p) × Around (h p) (Str (E p).width)) fun x => (E x.1).test x.2.1 x.2.2
  read : PTime (ext e fun p => Str (E p).width) fun x => (E x.1).read x.2
  loss : PTime e fun p => (E p).loss

/-- The map `F` from tables to tables can be computed in layers. -/
def InLayers (F : ∀ p, (Str (h p) → β p) → Str (h p) → γ p) : Prop :=
  ∃ (L : ∀ p, Layers (h p) (β p)) (finish : ∀ p, Str (L p).width → γ p), Layers.Efficient e L ∧
    PTime (ext e fun p => Str (L p).width) (fun x => finish x.1 x.2) ∧
    ∀ p T a, finish p ((L p).run T (L p).depth a) = F p T a

/-- The map `F` has an efficient encoding. -/
def Encodable (F : ∀ p, (Str (h p) → β p) → Str (h p) → γ p) : Prop := ∃ E : ∀ p, Encoding (F p), Encoding.Efficient e E

/-- The elements of `β p` can be written as strings of one length, and read back, in polynomial time. -/
def Packed (β : α → Type) [∀ p, Coded (β p)] : Prop :=
  ∃ (n : α → ℕ) (pack : ∀ p, β p → Str (n p)) (unpack : ∀ p, Str (n p) → β p), PTime e n ∧
    PTime (ext e β) (fun x => pack x.1 x.2) ∧ PTime (ext e fun p => Str (n p)) (fun x => unpack x.1 x.2) ∧
    ∀ p x, unpack p (pack p x) = x

end RangeAvoidance
