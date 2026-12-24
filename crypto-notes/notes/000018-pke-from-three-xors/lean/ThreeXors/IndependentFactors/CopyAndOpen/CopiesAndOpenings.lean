import ThreeXors.Background.Probability.UniformOnSubspace
import ThreeXors.IndependentFactors.Share.SharingOfProducts

/-! # The tools Copy and Open

Definitions 21.1, 21.2 and 21.4. A copy (`Copy`) replaces each product of a family by a product whose factors depend
only on a fresh key. An opening (`Open`) writes a pseudorandom table as a product, in a different way for each name.
Both hold up to a remainder and multiples of a few aggregates, which are sums of posts that look uniform.

This folder follows Sections 21.1 to 21.4. The two tools are built in `CopiesFromPads` and `OpeningsFromPads`. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

/-- The map is affine over the ring of tables. -/
def TableAffine (X : Type) {M M' : Type} [AddCommGroup M] [Module (Table X) M] [AddCommGroup M'] [Module (Table X) M']
    (f : M → M') : Prop :=
  ∃ L : M →ₗ[Table X] M', ∀ v, f v = L v + f 0

/-- **Definition 21.1,** a board. Each owner in `I` has some posts, and each post has a window and goes into one of the
aggregates `L`. -/
structure Board (X I : Type) : Type 1 where
  L : Type
  Post : I → Type
  [finL : Fintype L] [finPost : ∀ o, Fintype (Post o)]
  /-- The aggregate into which a post goes. -/
  letter : ∀ o, Post o → L
  win : ∀ o, Post o → Finset X

attribute [instance] Board.finL Board.finPost

namespace Board
variable {X I : Type} (b : Board X I)

/-- A posting gives a table to every post. -/
abbrev Posts : Type := ∀ o, b.Post o → Table X

/-- Every posted table is blind to its window. -/
def Valid (po : b.Posts) : Prop := ∀ o i, po o i ∈ Bl (b.win o i)

/-- The value of an aggregate is the sum of its posts. -/
noncomputable def total [Fintype I] (po : b.Posts) (l : b.L) : Table X := ∑ o, ∑ i with b.letter o i = l, po o i

/-- The space of an aggregate is the sum of the spaces of its posts. -/
def space (l : b.L) : Keys.Sub X := ⨆ (o) (i) (_ : b.letter o i = l), Bl (b.win o i)

/-- Independent uniform tables for the posts of one owner. -/
noncomputable def unif [Fintype X] (o : I) : Law (b.Post o → Table X) :=
  law fun (u : ∀ i, Bl (b.win o i)) i => (u i : Table X)

end Board

/-- **Definition 21.2,** a copy. Each origin owns some posts, and gets two new factors. This is only the shape of the
copy, its windows and spaces. The tables come with a realization (`Copy.Maps`). -/
structure Copy {X : Type} (P : Pairs X) : Type 1 extends Board X P.O where
  /-- The components of a new factor. -/
  Comp : Type
  [finComp : Fintype Comp]
  /-- The payload of a post, if it has one. It is a component of the same origin, and is blind to the window of the
  post. -/
  src : ∀ o, Post o → Option (P.A ⊕ P.B)
  src_org : ∀ o i x, src o i = some x → x.elim P.orgA P.orgB = o
  src_win : ∀ o i x, src o i = some x → win o i ⊆ x.elim P.α P.β
  /-- The windows of the components of the two new factors. -/
  out : P.O → Comp → Fin 2 → Finset X
  /-- The space of the remainder of a product. -/
  rest : P.O → Keys.Sub X
  /-- The space of the cofactor with which an aggregate enters a product. -/
  cof : P.O → L → Keys.Sub X

attribute [instance] Copy.finComp

namespace Copy
variable {X : Type} {P : Pairs X} (σ : Copy P)

/-- The payload of a post is the component of the data that it carries, or zero if it carries none. -/
def datum (d : P.Data) (o : P.O) (i : σ.Post o) : Table X := (σ.src o i).elim 0 fun x => x.elim d.1 d.2

variable [Fintype X]

/-- A realization of a copy, with one key for each origin. The new factors depend on this key alone. Unlike Definition
21.2, it gives the remainder and the cofactors explicitly. They are affine in the old right factor, and they see the old
left factor only through the posts. -/
structure Maps (s : ℕ) (ε : ℝ) : Type 1 where
  Key : P.O → Type
  [finite : ∀ o, Finite (Key o)] [nonempty : ∀ o, Nonempty (Key o)]
  /-- The mask of each post, to which its payload is added. -/
  pad : ∀ o, Key o → σ.Post o → Table X
  /-- The components of the two new factors. -/
  out : ∀ o, Key o → σ.Comp → Fin 2 → Table X
  /-- The remainder, from the key, the old right factor and all the posts. -/
  rest : ∀ o, Key o → Table X → σ.Posts → Table X
  /-- The cofactors, from the key and the old right factor. -/
  cof : ∀ o, Key o → Table X → σ.L → Table X
  pad_mem : ∀ o k i, pad o k i ∈ Bl (σ.win o i)
  out_mem : ∀ o k c a, out o k c a ∈ Bl (σ.out o c a)
  rest_mem : ∀ o k, ∀ b ∈ P.rightSpace o, ∀ po, σ.Valid po → rest o k b po ∈ σ.rest o
  cof_mem : ∀ o k, ∀ b ∈ P.rightSpace o, ∀ l, cof o k b l ∈ σ.cof o l
  rest_posts : ∀ o k b, TableAffine X (rest o k b)
  rest_right : ∀ o k po, TableAffine X fun b => rest o k b po
  cof_right : ∀ o k, TableAffine X (cof o k)
  /-- (Copy-correct) The old product is the new one, plus the remainder and multiples of the aggregates. This holds for
  all data, whatever the other origins post. -/
  identity : ∀ o k (d : P.Data) (po : σ.Posts), (∀ i, po o i = pad o k i + σ.datum d o i) →
    P.left d o * P.right d o = (∑ c, out o k c 0) * (∑ c, out o k c 1) + rest o k (P.right d o) po +
      ∑ l, σ.total po l * cof o k (P.right d o) l
  /-- (Copy-random) The masks of an origin look uniform. -/
  hides : ∀ o, law (pad o) ≈[s, ε] σ.unif o

attribute [instance] Maps.finite Maps.nonempty

/-- The copy has a realization whose posts look uniform to circuits of size `s`, up to advantage `ε`. -/
def Holds (s : ℕ) (ε : ℝ) : Prop := Nonempty (σ.Maps s ε)

variable {σ} {s : ℕ} {ε : ℝ}

/-- The tables that an origin posts. Each is a payload plus a mask made from the key. -/
def Maps.post (μ : σ.Maps s ε) (o : P.O) (k : μ.Key o) (d : P.Data) (i : σ.Post o) : Table X :=
  μ.pad o k i + σ.datum d o i

end Copy

/-- **Definition 21.4,** an opening of the boxes `Cell` at the names `Name`. Each box has a value and owns some posts,
and for each name its value is written as a product. The tables come with a realization (`Open.Maps`). -/
structure Open (X Cell Name : Type) : Type 1 extends Board X Cell where
  /-- The components of a factor. -/
  Comp : Type
  [finComp : Fintype Comp]
  /-- The window of the value of a box. -/
  D : Cell → Finset X
  /-- The windows of the components of the two factors, for each box and name. -/
  pair : Cell → Name → Comp → Fin 2 → Finset X
  /-- The space of the remainder. -/
  rest : Cell → Name → Keys.Sub X
  /-- The space of the cofactor of an aggregate. -/
  cof : Cell → Name → L → Keys.Sub X

attribute [instance] Open.finComp

namespace Open
variable {X Cell Name : Type} [Fintype X] [Fintype Cell] (ο : Open X Cell Name)

/-- A realization of an opening, with one key for each box. The value of a box looks uniform even beside its posts. Only
the remainder depends on what the other boxes post. -/
structure Maps (s : ℕ) (ε : ℝ) : Type 1 where
  Key : Cell → Type
  [finite : ∀ κ, Finite (Key κ)] [nonempty : ∀ κ, Nonempty (Key κ)]
  value : ∀ κ, Key κ → Table X
  post : ∀ κ, Key κ → ο.Post κ → Table X
  /-- The components of the two factors, for each name. -/
  pair : ∀ κ, Key κ → Name → ο.Comp → Fin 2 → Table X
  /-- The remainder, from the key, the name and all the posts. -/
  rest : ∀ κ, Key κ → Name → ο.Posts → Table X
  /-- The cofactors. -/
  cof : ∀ κ, Key κ → Name → ο.L → Table X
  value_mem : ∀ κ k, value κ k ∈ Bl (ο.D κ)
  post_mem : ∀ κ k i, post κ k i ∈ Bl (ο.win κ i)
  pair_mem : ∀ κ k x c a, pair κ k x c a ∈ Bl (ο.pair κ x c a)
  rest_mem : ∀ κ k x po, ο.Valid po → rest κ k x po ∈ ο.rest κ x
  cof_mem : ∀ κ k x l, cof κ k x l ∈ ο.cof κ x l
  rest_posts : ∀ κ k x, TableAffine X (rest κ k x)
  /-- (Open-correct) For every name, the value is one product, plus the remainder and multiples of the aggregates. This
  holds whatever the other boxes post. -/
  identity : ∀ κ k x (po : ο.Posts), po κ = post κ k →
    value κ k = (∑ c, pair κ k x c 0) * (∑ c, pair κ k x c 1) + rest κ k x po + ∑ l, ο.total po l * cof κ k x l
  /-- (Open-random) The value and the posts of a box look jointly uniform. -/
  hides : ∀ κ, (law fun k => (value κ k, post κ k)) ≈[s, ε] (unifOn (Bl (ο.D κ))).prod (ο.unif κ)

attribute [instance] Maps.finite Maps.nonempty

/-- The opening has a realization in which the value and the posts of each box look uniform to circuits of size `s`, up
to advantage `ε`. -/
def Holds (s : ℕ) (ε : ℝ) : Prop := Nonempty (ο.Maps s ε)

end Open

end Pke.IndependentFactors
