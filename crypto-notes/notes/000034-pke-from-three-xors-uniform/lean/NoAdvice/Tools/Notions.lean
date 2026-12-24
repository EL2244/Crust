import NoAdvice.Pads.Notions
import ThreeXors.IndependentFactors.RunningTime.CopiesAndOpenings
import ThreeXors.IndependentFactors.RunningTime.GeneratorAtPrescribedCut
import ThreeXors.ThreeObjects.MatrixAndFunction.GeneralizedWeakPseudorandomFunction

/-! # The tools of the two long reductions, for algorithms

Each tool of Three XORs (Copy, Open, Share, rows, the quadratic generator) says that there are keys and tables which
satisfy some identities and look uniform. Its uniform version asks for the same identities, and in addition that the
keys can be drawn and the tables computed. Remainders and cofactors occur only in identities, so they are never
computed. This file is the first half of Definition 16.1 and its table.

A realization `Maps 0 1` has all the identities and no security, since the advantage 1 is no condition. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.Schemes Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]

/-! ## Tables

The hypothesis `Unif.Listed e fun a => X a → F2` says that tables have polynomial length. With it in the context,
`ptime` adds and multiplies tables and draws them from the spaces `Bl W`. -/

theorem listed_coordinates (hZ : Unif.Listed e fun a => X a → F2) : Unif.Listed e X := by
  obtain ⟨x, hx, -⟩ := PDec.exists_ptime (p := fun _ _ => True) hZ (.const True) fun _ => ⟨0, trivial⟩
  exact hx.listed

theorem pbound_points (hZ : Unif.Listed e fun a => X a → F2) : PBound e fun a => 2 ^ Fintype.card (X a) :=
  hZ.pbound_card.of_le fun _ => by simp [Nat.card_fun]

@[ptime] theorem uSpan_blind [∀ a, DecidableEq (X a)] {W : ∀ a, Finset (X a)} (hZ : Unif.Listed e fun a => X a → F2)
    (hW : PTime e W) : USpan e fun a => Bl (W a) := uSpan_Bl (listed_coordinates hZ) (pbound_points hZ) hW

@[ptime] theorem uSpan_mask [∀ a, DecidableEq (X a)] {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded]
    {D : ∀ a, Finset (X a)} (hZ : Unif.Listed e fun a => X a → F2) (hT : UPadTree e T) (hD : PTime e D) :
    USpan e fun a => (T a).mask (D a) :=
  .iSup hT.leaves (uSpan_blind (hZ.pull _ ptree_ext) (hD.weaken.union hT.leaf.unlam))

/-! ## What is computed -/
section Computed
variable {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded]

section Copy
variable {σ : ∀ a, Copy (P a)} [∀ a o, Coded ((σ a).Post o)] [∀ a, Coded (σ a).Comp]

/-- The keys of a copy can be drawn, and its pads and new factors are computed from them. -/
structure UCopy (e : α → Unif.Tree) (μ : ∀ a, (σ a).Maps 0 1) [∀ a o, Coded ((μ a).Key o)] : Prop where
  coins : Coins (ext e fun a => (P a).O) fun p => (μ p.1).Key p.2
  pads : PTime (ext (ext e fun a => (P a).O) fun p => (μ p.1).Key p.2) fun q => (μ q.1.1).pad q.1.2 q.2
  outs : PTime (ext (ext e fun a => (P a).O) fun p => (μ p.1).Key p.2) fun q => (μ q.1.1).out q.1.2 q.2

namespace UCopy
variable {μ : ∀ a, (σ a).Maps 0 1} [∀ a o, Coded ((μ a).Key o)] {o : ∀ a, (P a).O} {k : ∀ a, (μ a).Key (o a)}
theorem pull (h : UCopy e μ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UCopy e' fun a => μ (φ a) :=
  have one := hφ.ext_map fun a => (P a).O
  have two := one.ext_map fun p => (μ p.1).Key p.2
  ⟨h.coins.pull _ one, h.pads.pull _ two, h.outs.pull _ two⟩
@[ptime] theorem key (h : UCopy e μ) (ho : PTime e o) : Coins e fun a => (μ a).Key (o a) :=
  h.coins.pull _ ho.ptree_ext
@[ptime] theorem pad (h : UCopy e μ) (ho : PTime e o) (hk : PTime e k) : PTime e fun a => (μ a).pad (o a) (k a) :=
  h.pads.pull (fun a => ⟨⟨a, o a⟩, k a⟩) (ho.ptree_ext.node hk)
@[ptime] theorem out (h : UCopy e μ) (ho : PTime e o) (hk : PTime e k) : PTime e fun a => (μ a).out (o a) (k a) :=
  h.outs.pull (fun a => ⟨⟨a, o a⟩, k a⟩) (ho.ptree_ext.node hk)
end UCopy
end Copy

section Open
variable {Cell Name : α → Type} [∀ a, Coded (Cell a)] [∀ a, Fintype (Cell a)] [∀ a, Coded (Name a)]
  {ο : ∀ a, Open (X a) (Cell a) (Name a)} [∀ a κ, Coded ((ο a).Post κ)] [∀ a, Coded (ο a).Comp]

/-- The keys of an opening can be drawn, and its values, posts and factors are computed from them. -/
structure UOpen (e : α → Unif.Tree) (ν : ∀ a, (ο a).Maps 0 1) [∀ a κ, Coded ((ν a).Key κ)] : Prop where
  coins : Coins (ext e Cell) fun p => (ν p.1).Key p.2
  values : PTime (ext (ext e Cell) fun p => (ν p.1).Key p.2) fun q => (ν q.1.1).value q.1.2 q.2
  posts : PTime (ext (ext e Cell) fun p => (ν p.1).Key p.2) fun q => (ν q.1.1).post q.1.2 q.2
  pairs : PTime (ext (ext (ext e Cell) fun p => (ν p.1).Key p.2) fun q => Name q.1.1)
    fun r => (ν r.1.1.1).pair r.1.1.2 r.1.2 r.2

namespace UOpen
variable {ν : ∀ a, (ο a).Maps 0 1} [∀ a κ, Coded ((ν a).Key κ)] {κ : ∀ a, Cell a} {k : ∀ a, (ν a).Key (κ a)}
theorem pull (h : UOpen e ν) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UOpen e' fun a => ν (φ a) :=
  have one := hφ.ext_map Cell
  have two := one.ext_map fun p => (ν p.1).Key p.2
  ⟨h.coins.pull _ one, h.values.pull _ two, h.posts.pull _ two, h.pairs.pull _ (two.ext_map fun q => Name q.1.1)⟩
@[ptime] theorem key (h : UOpen e ν) (hκ : PTime e κ) : Coins e fun a => (ν a).Key (κ a) :=
  h.coins.pull _ hκ.ptree_ext
@[ptime] theorem value (h : UOpen e ν) (hκ : PTime e κ) (hk : PTime e k) : PTime e fun a => (ν a).value (κ a) (k a) :=
  h.values.pull (fun a => ⟨⟨a, κ a⟩, k a⟩) (hκ.ptree_ext.node hk)
@[ptime] theorem post (h : UOpen e ν) (hκ : PTime e κ) (hk : PTime e k) : PTime e fun a => (ν a).post (κ a) (k a) :=
  h.posts.pull (fun a => ⟨⟨a, κ a⟩, k a⟩) (hκ.ptree_ext.node hk)
@[ptime] theorem pair {x : ∀ a, Name a} (h : UOpen e ν) (hκ : PTime e κ) (hk : PTime e k) (hx : PTime e x) :
    PTime e fun a => (ν a).pair (κ a) (k a) (x a) :=
  h.pairs.pull (fun a => ⟨⟨⟨a, κ a⟩, k a⟩, x a⟩) ((hκ.ptree_ext.node hk).node hx)
end UOpen
end Open

section Share
variable {σ : ∀ a, Share (P a)} [∀ a, Coded (σ a).L] [∀ a, Coded (σ a).J] {Rel : ∀ a, (P a).Data → (P a).Data → Prop}

/-- The coins of a sharing can be drawn, and its aggregates and products are computed from them and the factors. -/
structure UShare (e : α → Unif.Tree) (η : ∀ a, (σ a).Maps (Rel a) 0 1) [∀ a, Coded (η a).Ω] : Prop where
  coins : Coins e fun a => (η a).Ω
  spaces : USpan (ext e fun a => (σ a).L) fun p => (σ p.1).space p.2
  pubs : PTime (ext (ext e fun a => (η a).Ω) fun p => (P p.1).Data) fun q => (η q.1.1).pub q.1.2 q.2
  prods : PTime (ext (ext e fun a => (η a).Ω) fun p => (P p.1).Data) fun q => (η q.1.1).prod q.1.2 q.2

namespace UShare
variable {η : ∀ a, (σ a).Maps (Rel a) 0 1} [∀ a, Coded (η a).Ω] {ω : ∀ a, (η a).Ω} {d : ∀ a, (P a).Data}
theorem pull (h : UShare e η) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UShare e' fun a => η (φ a) :=
  have two := (hφ.ext_map fun a => (η a).Ω).ext_map fun p => (P p.1).Data
  ⟨h.coins.pull φ hφ, h.spaces.pull _ (hφ.ext_map fun a => (σ a).L), h.pubs.pull _ two, h.prods.pull _ two⟩
attribute [ptime] coins
@[ptime] theorem pub (h : UShare e η) (hω : PTime e ω) (hd : PTime e d) : PTime e fun a => (η a).pub (ω a) (d a) :=
  h.pubs.pull (fun a => ⟨⟨a, ω a⟩, d a⟩) (hω.ptree_ext.node hd)
@[ptime] theorem prod (h : UShare e η) (hω : PTime e ω) (hd : PTime e d) : PTime e fun a => (η a).prod (ω a) (d a) :=
  h.prods.pull (fun a => ⟨⟨a, ω a⟩, d a⟩) (hω.ptree_ext.node hd)
end UShare
end Share

/-! ## What is hidden -/
variable [HasInput α]

/-- The pads of every origin look uniform on their windows. -/
def CopyHides (e : α → Unif.Tree) {σ : ∀ a, Copy (P a)} [∀ a o, Coded ((σ a).Post o)]
    (μ : ∀ a, (σ a).Maps 0 1) : Prop :=
  Secure (ext e fun a => (P a).O) (fun p => law ((μ p.1).pad p.2)) fun p => (σ p.1).unif p.2

/-- The copy σ has a realization that an algorithm can run and whose pads look uniform. -/
def SecureCopy (e : α → Unif.Tree) (σ : ∀ a, Copy (P a)) [∀ a o, Coded ((σ a).Post o)] [∀ a, Coded (σ a).Comp] : Prop :=
  ∃ (μ : ∀ a, (σ a).Maps 0 1) (_ : ∀ a o, Coded ((μ a).Key o)), UCopy e μ ∧ CopyHides e μ

variable {Cell Name : α → Type} [∀ a, Coded (Cell a)] [∀ a, Fintype (Cell a)] [∀ a, Coded (Name a)]

/-- The value and the posts of every cell look uniform on their windows. -/
def OpenHides (e : α → Unif.Tree) {ο : ∀ a, Open (X a) (Cell a) (Name a)} [∀ a κ, Coded ((ο a).Post κ)]
    (ν : ∀ a, (ο a).Maps 0 1) : Prop :=
  Secure (ext e Cell) (fun p => law fun k => ((ν p.1).value p.2 k, (ν p.1).post p.2 k))
    fun p => (unifOn (Bl ((ο p.1).D p.2))).prod ((ο p.1).unif p.2)

/-- The opening ο has a realization that an algorithm can run and whose values and posts look uniform. -/
def SecureOpen (e : α → Unif.Tree) (ο : ∀ a, Open (X a) (Cell a) (Name a)) [∀ a κ, Coded ((ο a).Post κ)]
    [∀ a, Coded (ο a).Comp] : Prop :=
  ∃ (ν : ∀ a, (ο a).Maps 0 1) (_ : ∀ a κ, Coded ((ν a).Key κ)), UOpen e ν ∧ OpenHides e ν

/-- For every choice of sides and all valid factors, the aggregates and the products on the chosen sides look like
uniform tables and the products for the factors 0. The proof for circuits has an unknown distribution in this place. -/
def ShareHides (e : α → Unif.Tree) {σ : ∀ a, Share (P a)} [∀ a, Coded (σ a).L] [∀ a, Coded (σ a).J]
    {Rel : ∀ a, (P a).Data → (P a).Data → Prop} (η : ∀ a, (σ a).Maps (Rel a) 0 1) : Prop :=
  Secure (sub (ext e fun a => ((P a).O → F2) × (P a).Data) fun p => (P p.1).Valid p.2.2)
    (fun p => law fun ω => ((η p.1.1).pub ω p.1.2.2, (σ p.1.1).live p.1.2.1 ((η p.1.1).prod ω p.1.2.2)))
    fun p => law fun q : (∀ l, (σ p.1.1).space l) × (η p.1.1).Ω =>
      (fun l => (q.1 l : Table (X p.1.1)), (σ p.1.1).live p.1.2.1 ((η p.1.1).prod q.2 0))

/-- The sharing σ has a realization that an algorithm can run and that hides the factors. Factors that are related by
`Rel` give the same products. -/
def SecureShare (e : α → Unif.Tree) (σ : ∀ a, Share (P a)) [∀ a, Coded (σ a).L] [∀ a, Coded (σ a).J]
    (Rel : ∀ a, (P a).Data → (P a).Data → Prop := fun _ _ _ => True) : Prop :=
  ∃ (η : ∀ a, (σ a).Maps (Rel a) 0 1) (_ : ∀ a, Coded (η a).Ω), UShare e η ∧ ShareHides e η

end Computed

variable [HasInput α] [HasInput α'] [∀ a, DecidableEq (X a)]

/-! ## Pads and rows -/

/-- Secure pads on a computed tree. -/
structure PadsOn (e : α → Unif.Tree) (T : ∀ a, PadTree (X a)) [∀ a, (T a).IsCoded] (idx : α → ℕ) : Prop where
  points : Unif.Listed e fun a => X a → F2
  tree : UPadTree e T
  keyLen : PTime e fun a => (T a).keyLen
  width : PTime e fun a => 2 ^ idx a
  secure : SecurePads e T idx

section Rows
variable {Name Col Mask : α → Type} [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)] [∀ a, Fintype (Col a)]
  [∀ a, Fintype (Mask a)]

/-- Common factors can be drawn with which the rows, blind to the further sets `E a i`, look uniform. -/
def RowsHide (e : α → Unif.Tree) (G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)) {I : α → Type} [∀ a, Coded (I a)]
    [∀ a, Fintype (I a)] (E : ∀ a, I a → Finset (X a)) : Prop :=
  ∃ (Ω : α → Type) (_ : ∀ a, Coded (Ω a)) (_ : ∀ a, Finite (Ω a)) (_ : ∀ a, Nonempty (Ω a))
    (A : ∀ a, Ω a → Name a → Table (X a)), Coins e Ω ∧ PTime (ext e Ω) (fun p => A p.1 p.2) ∧
    (∀ a ω y, A a ω y ∈ Bl ((G a).common (.inl y))) ∧
    Secure e (fun a => law fun (p : (Ω a × ∀ w, Bl ((G a).common (.inr w))) × (∀ i m, Bl ((G a).mask m ∪ E a i)) ×
        ∀ i y, Bl ((G a).own y ∪ E a i)) i => ∑ m, (p.2.1 i m : Table (X a)) +
          ∑ y, (p.2.2 i y : Table (X a)) * y.elim (A a p.1.1) fun w => (p.1.2 w : Table (X a)))
      fun a => law fun (t : ∀ i, Bl ((G a).base ∪ E a i)) i => (t i : Table (X a))

/-- The rows G look uniform in every computed family of at most 2^idx further windows. -/
def SecureRows (e : α → Unif.Tree) (G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)) (idx : α → ℕ) : Prop :=
  ∀ ⦃α' : Type⦄ [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
    ∀ {I : α' → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] (E : ∀ a, I a → Finset (X (φ a))), PTime e' E →
    (∀ a, Fintype.card (I a) ≤ 2 ^ idx (φ a)) → (∀ a i y, E a i ⊆ (G (φ a)).common y) →
    RowsHide e' (fun a => G (φ a)) E

theorem SecureRows.pull {G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)} {idx : α → ℕ} (h : SecureRows e G idx)
    {φ : α' → α} (hφ : Extends e' e φ) : SecureRows e' (fun a => G (φ a)) fun a => idx (φ a) :=
  fun _ _ _ _ hψ => h (hψ.trans hφ)
end Rows

section Trees
variable {W Jx J Nd : α → Type} [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)]
  [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] {C : α → Codes} {lam idx : α → ℕ}

/-- All computed rows on the tree T are secure. -/
def TreeRows (e : α → Unif.Tree) (T : ∀ a, PadTree (X a)) [∀ a, (T a).IsCoded] (W Jx : α → Type) [∀ a, Coded (W a)]
    [∀ a, Fintype (W a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)] (idx : α → ℕ) : Prop :=
  ∀ ⦃α' : Type⦄ [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
    ∀ (D Sg : ∀ a, Finset (X (φ a))) (S : ∀ a, RowName (T (φ a)) (W (φ a)) (Jx (φ a)) → Finset (X (φ a))),
    PTime e' D → PTime e' Sg → PTime e' S → (∀ a, Disjoint (D a) (Sg a)) →
    SecureRows e' (fun a => rows (T (φ a)) (W (φ a)) (Jx (φ a)) (D a) (Sg a) (S a)) fun a => idx (φ a)

theorem TreeRows.pull {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] (h : TreeRows e T W Jx idx) {φ : α' → α}
    (hφ : Extends e' e φ) : TreeRows e' (fun a => T (φ a)) (fun a => W (φ a)) (fun a => Jx (φ a)) fun a => idx (φ a) :=
  fun _ _ _ _ hψ => h (hψ.trans hφ)

/-- The tree of σ has secure pads and rows, at whatever computed depth it is cut off. -/
def SystemTools (e : α → Unif.Tree) (σ : ∀ a, System (Nd a) (C a) (X a)) (J W Jx : α → Type) [∀ a, Coded (J a)]
    [∀ a, Fintype (J a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)]
    (lam idx : α → ℕ) : Prop :=
  ∀ ⦃α' : Type⦄ [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
    ∀ d : α' → ℕ, PTime e' d → (∀ a, d a ≤ (σ (φ a)).last) →
    PadsOn e' (fun a => (σ (φ a)).padTree (J (φ a)) (d a) (lam (φ a))) (fun a => idx (φ a)) ∧
    TreeRows e' (fun a => (σ (φ a)).padTree (J (φ a)) (d a) (lam (φ a))) (fun a => W (φ a)) (fun a => Jx (φ a))
      fun a => idx (φ a)

theorem SystemTools.pull {σ : ∀ a, System (Nd a) (C a) (X a)} (h : SystemTools e σ J W Jx lam idx) {φ : α' → α}
    (hφ : Extends e' e φ) : SystemTools e' (fun a => σ (φ a)) (fun a => J (φ a)) (fun a => W (φ a))
      (fun a => Jx (φ a)) (fun a => lam (φ a)) fun a => idx (φ a) := fun _ _ _ _ hψ => h (hψ.trans hφ)

/-! ## The quadratic generator -/

/-- On uniform tables that are blind to D and to their own windows, the value of the quadratic expression q looks like
a uniform table that is blind to D. -/
def SecureQuadratic (e : α → Unif.Tree) {Pr Co : α → Type} [∀ a, Fintype (Pr a)] [∀ a, Fintype (Co a)]
    (q : ∀ a, Quadratic (X a) (Pr a) (Co a)) (D : ∀ a, Finset (X a)) : Prop :=
  Secure e
    (fun a => law fun t : ∀ γ, Bl (D a ∪ (q a).win γ) => Quadratic.value (q a).word fun γ => (t γ : Table (X a)))
    fun a => law fun t : Bl (D a) => (t : Table (X a))

/-- The quadratic generator L is secure at every source, name and cut that an algorithm can find. -/
def SecureLaw (e : α → Unif.Tree) [∀ a, (C a).IsCoded] {σ : ∀ a, System (Nd a) (C a) (X a)} {Src Ty Cmp : α → Type}
    [∀ a, Coded (Src a)] [∀ a, Fintype (Ty a)] [∀ a, Fintype (Cmp a)]
    (L : ∀ a, CutLaw (σ a) (Src a) (Ty a) (Cmp a)) : Prop :=
  SecureQuadratic (ext e fun a => Src a × ((C a).Area → (C a).Chunk) × Finset (X a))
    (fun p => (L p.1).law p.2.1 p.2.2.1 p.2.2.2) fun _ => ∅

end Trees

/-- Every computed set system on the tree B has secure pads and rows, and a secure quadratic generator at every cut, for
computed frames and sources. This is `Base.Laws` of Three XORs, for algorithms. -/
def BaseLaws (e : α → Unif.Tree) {ka m : ℕ} (B : α → Base ka m) (k : ℕ) (lam : α → ℕ) : Prop :=
  ∀ ⦃α' : Type⦄ [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
    ∀ {C : α' → Codes} [∀ a, (C a).IsCoded] (label : ∀ a, Fin (B (φ a)).n → (C a).Label)
      (col : ∀ a, Fin (B (φ a)).n → (B (φ a)).τ.Node → ∀ f, Fin ((B (φ a)).τ.cols f)),
    (USystem e' fun a => Shape.system (B (φ a)).floor (label a) (col a)) →
    SystemTools e' (fun a => Shape.system (B (φ a)).floor (label a) (col a)) (fun a => (B (φ a)).Index)
      (fun a => Fin (2 ^ (B (φ a)).u)) (fun a => Fin (2 ^ (8 * (B (φ a)).u))) (fun a => lam (φ a))
      (fun a => 4 * (k * (B (φ a)).u)) ∧
    ∀ {Src : α' → Type} [∀ a, Coded (Src a)] {b : ℕ}
      (top : ∀ a, (shapeLevels (B (φ a)).floor (label a) (col a)).B = b + 1)
      (Φ : ∀ a, Quad.Frame (B (φ a)).τ.Node (B (φ a)).Index (Fin (2 ^ (B (φ a)).u)) (Fin (2 ^ (8 * (B (φ a)).u)))
        (C a) b) (Sr : ∀ a, Sources (C a) b (Src a)),
      (ULevels e' fun a => shapeLevels (B (φ a)).floor (label a) (col a)) → UFrame e' Φ → USources e' Sr →
      (∀ a, (Φ a).len ≤ k ∧ Fintype.card (C a).Chunk ≤ 2 ^ (B (φ a)).u) →
      SecureLaw e' fun a => (Sr a).cutLaw (Φ a) (lam (φ a)) (shapeLevels (B (φ a)).floor (label a) (col a)) (top a)

theorem BaseLaws.pull {ka m k : ℕ} {B : α → Base ka m} {lam : α → ℕ} (h : BaseLaws e B k lam) {φ : α' → α}
    (hφ : Extends e' e φ) : BaseLaws e' (fun a => B (φ a)) k fun a => lam (φ a) := fun _ _ _ _ hψ => h (hψ.trans hφ)

/-! ## The circuit that is garbled -/

/-- The gates of both circuits are computed, the second circuit is a secure function with q evaluation points, and the
hint problem of the first is hard on average. This is `HardCircuit` of Three XORs, for algorithms. -/
structure HardGates (e : α → Unif.Tree) {R : ℕ} (Γ : α → Pass.Circuits R) (q : α → ℕ) : Prop where
  labels : PTime (ext e fun _ => ℕ) fun p => (Γ p.1).labels.coef p.2
  pad : PTime (ext e fun _ => ℕ) fun p => (Γ p.1).pad.coef p.2
  function : SecureFunction e (fun a => Fin (q a)) fun a (k : V (Γ a).κ) (x : V (Γ a).π) =>
    (Γ a).pad.val x k (Γ a).d (Γ a).top
  hint : HardOnAverage e
    (fun a (p : V (Γ a).r × V (Γ a).v) i o => (Γ a).labels.val p.1 p.2 (Γ a).e₀ ((Γ a).out i o)) fun a => (Γ a).v₀

end NoAdvice
