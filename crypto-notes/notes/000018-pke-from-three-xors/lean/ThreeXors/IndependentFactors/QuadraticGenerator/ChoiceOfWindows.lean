import ThreeXors.IndependentFactors.CopyAndOpen.IntersectionsInRemainderWindows
import ThreeXors.IndependentFactors.QuadraticGenerator.ListsOfNamedWindows
import ThreeXors.IndependentFactors.QuadraticGenerator.TemplateOfCodes
import ThreeXors.IndependentFactors.Share.CountingAggregatesAndRows

/-! # The choice of the windows

Construction 21.28. For any set system over the template, we choose the windows, the opening, the two copies and the
sharing (`setting`). The space of Y₀ is spanned by all windows that contain the set of a short term, and the space of a
cofactor by those whose term its label satisfies.

The second half lists the windows of each role, with names (`lists`). These are the sets Γ of the paper, and become the
components of the generator. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Quad

open Pke.Keys Classical

section Kinds
variable {V Cm Jx : Type}

/-- The code that cuts the product of a wire: that of the input wires or that of the gates. -/
def wireUse : Wire V Cm Jx → Use := Sum.elim (fun _ => .input) fun _ => .gate

/-- The signs of a box (Construction 21.28): those that the windows of its partners have in the codes of the items and
the gates. -/
def boxSigns : Cell V Cm Jx → Signs
  | none => (false, false)
  | some (.inl i) => (i.2.1 = 0, false)
  | some (.inr (g, a, _)) => (g.1.2.1 = 1, a = 0)

end Kinds

namespace Frame
variable {Nd J V Jx X : Type} [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] [DecidableEq X]
  {C : Codes} {b : ℕ} (Φ : Frame Nd J V Jx C b) (lam : ℕ) {σ : System Nd (template C b) X} (Λ : Levels σ)

/-- The descent data of the sharing, whose region codes and bipartitions are those of the template. -/
@[reducible] def fall : Fall σ where
  Λ := Λ
  J := J
  V := V
  Jx := Jx
  lam := lam
  code i r := .inr (Fin.ofNat (b + 1) i, r)
  half i := Fin.ofNat (b + 1) i
  k := Φ.k
  area := Φ.area
  area₀ := Φ.area₀
  tag := Φ.tag
  m := Φ.m
  wordNd := Φ.wordLit.comap ⟨.node, fun _ _ => Lit.node.inj⟩
  wordJ := Φ.wordJ
  wordV := Φ.wordV
  wordJx := Φ.wordJx

/-- The mask system of the whole tree. -/
noncomputable abbrev tree : PadTree X := (Φ.fall lam Λ).full

/-- The indices of the summands of a factor: pairs of products of a pad. -/
abbrev Cm : Type := (Φ.tree lam Λ).Node × (Φ.tree lam Λ).Node

/-- Names for the products of a pad. -/
def wordNode : Naming (Φ.tree lam Λ).Node C.Chunk (Φ.m + Φ.m) := (Φ.fall lam Λ).wordNode _

/-- Names for the summands of a factor. -/
def wordCm : Naming (Φ.Cm lam Λ) C.Chunk (4 * Φ.m) :=
  ((Φ.wordNode lam Λ).prod (Φ.wordNode lam Λ)).pad (Φ.tag false) (by omega)

/-- The pad name (Definition 21.9) of the product `y` in the pad of the component `i`. -/
def padName {α : Type} {l : ℕ} (c : Naming α C.Chunk l) (i : α) (y : (Φ.tree lam Λ).Node) : C.Area → C.Chunk :=
  Φ.name (c.prod (Φ.wordNode lam Λ)) (i, y)

variable (σ) in
/-- The target (Definition 21.8) of the code for the use `u`. -/
noncomputable abbrev target (u : Use) : Target X (C.Area → C.Chunk) (C.Area → C.Chunk) := (code C b u).target σ

/-- An item is cut by the name of its input wire in the code of the items. The product of a wire is cut by the name of
the wire in the code of the input wires or of the gates. -/
noncomputable def windows : Windows X V (Φ.Cm lam Λ) Jx where
  item i := pairWin (Φ.tree lam Λ) ∅ ((target σ .item).side (Φ.name Φ.wordPair i.1)) i.2.2 i.2.1
  wire x := pairWin (Φ.tree lam Λ) ∅ ((target σ (wireUse x)).side (Φ.name (Φ.wordWire (Φ.wordCm lam Λ)) x))

/-- The data for opening the boxes along strings. The kind of a box is its pair of signs, and the steps alternate
between two codes. -/
noncomputable def along :
    Renaming (Φ.tree lam Λ) (Cell V (Φ.Cm lam Λ) Jx) Φ.M Signs (C.Area → C.Chunk) (C.Area → C.Chunk) where
  D := (Φ.windows lam Λ).cell
  kind := boxSigns
  code s := target σ (if s then .odd else .even)
  home κ x := Φ.name ((Φ.wordCell (Φ.wordCm lam Λ)).prod Φ.wordBits) (κ, x)
  name := Φ.padName lam Λ (Φ.wordCm lam Λ)
  org _ := Φ.tag false

/-- The opening O. A box is opened at a wire by following the string of that wire. -/
noncomputable abbrev opening : Open X (Cell V (Φ.Cm lam Λ) Jx) (Wire V (Φ.Cm lam Λ) Jx) :=
  (Φ.along lam Λ).opening (Φ.wireBits (Φ.wordCm lam Λ))

/-- The copy N of the unknown terms, which is a copy of a copy. The first cuts each term by its own name in the
intermediate code. The second cuts it by the name of its wire, so that the terms on one wire can be merged. -/
noncomputable def joining : Joining (Φ.windows lam Λ).debts (Φ.opening lam Λ) (Φ.tree lam Λ) Signs
    (C.Area → C.Chunk) (C.Area → C.Chunk) (C.Area → C.Chunk) (C.Area → C.Chunk) where
  use d := boxSigns d.1
  Y _ := ∅
  Y_win _ _ := Finset.empty_subset _
  Y_pair _ _ _ := Finset.empty_subset _
  scratch _ := target σ .join
  home := Φ.name (Φ.wordDebt (Φ.wordCm lam Λ))
  org₀ _ := Φ.tag false
  nameA := Φ.padName lam Λ ((Φ.wordCm lam Λ).prod (Φ.wordCm lam Λ))
  nameB := Φ.padName lam Λ (Φ.wordCm lam Λ)
  target d := target σ (wireUse d.2)
  ta d := Φ.name (Φ.wordWire (Φ.wordCm lam Λ)) d.2
  org := Φ.name (Φ.wordDebt (Φ.wordCm lam Λ))
  name := Φ.padName lam Λ (Φ.wordCm lam Λ)

/-- Names for the components of the products at the input wires. -/
def inputNames : (Φ.windows lam Λ).inputs.Names C.Chunk (Φ.m + Φ.m + 4 * Φ.m) :=
  ⟨Φ.wordPair.prod (Φ.wordCm lam Λ), Φ.wordPair.prod (Φ.wordCm lam Λ)⟩

/-- The sharing S of the products at the input wires, with `b` stages and a single class. -/
noncomputable abbrev share :
    Listed (Φ.windows lam Λ).inputs Unit C.Chunk ((Φ.fall lam Λ).width b (Φ.m + Φ.m + 4 * Φ.m)) :=
  (Φ.fall lam Λ).fall b (Φ.inputNames lam Λ) fun _ => ()

/-- The plan of the copy C of the shares. The class of a share is its kind, and the share is cut like the items of its
input wire, so that the shares of one side can be merged. -/
noncomputable def sides :
    Plan (Φ.share lam Λ).toShare.sides (Φ.tree lam Λ) (Kind b) (C.Area → C.Chunk) (C.Area → C.Chunk) where
  cls o := (⟨_, (Φ.fall lam Λ).kind_fall_lt _ _ o⟩, ((Φ.share lam Λ).kind o).2)
  D _ := ∅
  D_left _ := Finset.empty_subset _
  D_right _ := Finset.empty_subset _
  target _ := target σ .item
  ta o := Φ.name Φ.wordPair ((Φ.share lam Λ).org o)
  org := Φ.name (Φ.share lam Λ).nameJ
  nameA _ := Φ.name (Φ.wordNode lam Λ)
  nameB _ := Φ.name (Φ.wordNode lam Λ)

/-- The aggregates of the four constituents are the same for every set system. -/
noncomputable def letterEquiv : Letter b ≃ (Φ.opening lam Λ).L ⊕ (Φ.joining lam Λ).copy.L ⊕ (Φ.share lam Λ).L ⊕
    (Φ.sides lam Λ).copy.L :=
  .sumCongr (.refl _) (.sumCongr (.refl _) (.sumCongr (letters _ b _ _) (.refl _)))

variable (σ) in
/-- The windows allowed for the role `o`: those that contain the set of a consistent term of at most 40 literals. If the
role is a factor, then its label must satisfy the term. -/
def Short (o : Option (Ty b × Fin 2)) : Finset X → Prop :=
  Inside σ (o.elim ⊤ fun r l => l.Holds (Φ.label r.1 r.2)) size .univ

/-- The setting of Construction 21.28. -/
noncomputable def setting : Setting X V (Φ.Cm lam Λ) Jx where
  w := Φ.windows lam Λ
  opening := Φ.opening lam Λ
  norm := (Φ.joining lam Λ).copy
  share := (Φ.share lam Λ).toShare
  copy := (Φ.sides lam Λ).copy
  normComp := .refl _
  copyComp := .refl _
  U := span (Φ.Short σ none)
  Ξ l := span (Φ.Short σ (some (.inr ((Φ.letterEquiv lam Λ).symm l), 1)))

section Lists
variable {α : Type} {l : ℕ}

/-- The windows `win i` whose indices satisfy `p`, with names filled up to the common length. -/
def list (win : α → Finset X) (c : Naming α C.Chunk l) (p : α → Prop) (hl : l ≤ Φ.len) : Listing X C.Chunk Φ.len :=
  .filter win c p (Φ.tag false) hl

/-- The windows of the posts of an aggregate of a copy: those of the left (`inl`) or right components of one class. -/
def posts {P : Pairs X} {Cl : Type} (cls : P.O → Cl) {l' : ℕ} (c : Naming P.A C.Chunk l) (c' : Naming P.B C.Chunk l')
    (hl : l ≤ Φ.len) (hl' : l' ≤ Φ.len) : Cl ⊕ Cl → Listing X C.Chunk Φ.len
  | .inl k => Φ.list P.α c (fun i => cls (P.orgA i) = k) hl
  | .inr k => Φ.list P.β c' (fun j => cls (P.orgB j) = k) hl'

omit [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] in
/-- Every name of at most 61m + m' + 49 chunks fits into the common length. -/
theorem le_len (h : l ≤ 61 * Φ.m + Φ.m' + 49 := by omega) : l ≤ Φ.len := by
  have := Nat.le_mul_of_pos_left (20 * Φ.m + 8) (Nat.two_pow_pos b)
  unfold len
  omega

omit [Fintype Nd] in
/-- The names of the shares and posts of the sharing fit into the common length. -/
theorem width_le_len : (Φ.fall lam Λ).width b (Φ.m + Φ.m + 4 * Φ.m) ≤ Φ.len := by
  have : Φ.m + Φ.m + 4 * Φ.m + 14 * Φ.m + 8 = 20 * Φ.m + 8 := by omega
  simp only [Fall.width, len, this]
  omega

variable (σ) in
/-- The sets of all short terms that are allowed for the role `o`. -/
noncomputable def terms (o : Option (Ty b × Fin 2)) : Listing X C.Chunk Φ.len :=
  .terms σ (o.elim ⊤ fun r l => l.Holds (Φ.label r.1 r.2)) size Φ.tag Φ.wordLit (Φ.le_len (by unfold size; omega))

/-- The windows of the posts of an aggregate. -/
noncomputable def aggregateWindows : Letter b → Listing X C.Chunk Φ.len
  | .inl t =>
    let c := ((Φ.wordCell (Φ.wordCm lam Λ)).prod Φ.wordStep).prod (Φ.wordCm lam Λ)
    Φ.posts (Φ.along lam Λ).plan.cls c c Φ.le_len Φ.le_len t
  | .inr (.inl (.inl t)) =>
    Φ.posts (Φ.joining lam Λ).first.cls ((Φ.wordDebt (Φ.wordCm lam Λ)).prod ((Φ.wordCm lam Λ).prod (Φ.wordCm lam Λ)))
      ((Φ.wordDebt (Φ.wordCm lam Λ)).prod (Φ.wordCm lam Λ)) Φ.le_len Φ.le_len t
  | .inr (.inl (.inr t)) =>
    let c := (Φ.wordDebt (Φ.wordCm lam Λ)).prod (Φ.wordCm lam Λ)
    Φ.posts (Φ.joining lam Λ).second.cls c c Φ.le_len Φ.le_len t
  | .inr (.inr (.inl t)) =>
    Φ.list (Φ.share lam Λ).postWin (Φ.share lam Λ).namePost (fun q => (Φ.share lam Λ).letter q = letters _ b _ _ t)
      (Φ.width_le_len lam Λ)
  | .inr (.inr (.inr t)) =>
    Φ.posts (Φ.sides lam Λ).cls (Φ.share lam Λ).nameJ (Φ.share lam Λ).nameJ (Φ.width_le_len lam Λ)
      (Φ.width_le_len lam Λ) t

/-- The windows of each role. For a factor of a sector they are those of its boxes, and for an aggregate those of its
posts. For Y₀ and the cofactors they are the sets of all allowed terms. -/
noncomputable def lists : Option (Ty b × Fin 2) → Listing X C.Chunk Φ.len
  | none => Φ.terms σ none
  | some (.inl none, a) =>
    Φ.list (Φ.windows lam Λ).item (Φ.wordItem (Φ.wordCm lam Λ)) (fun i => i.2.1 = a) Φ.le_len
  | some (.inl (some a'), a) =>
    Φ.list (fun x : Gate V (Φ.Cm lam Λ) Jx × Φ.Cm lam Λ => (Φ.windows lam Λ).cell (some (.inr (x.1, a, x.2))))
      ((Φ.wordGate (Φ.wordCm lam Λ)).prod (Φ.wordCm lam Λ)) (fun x => x.1.1.2.1 = a') Φ.le_len
  | some (.inr t, a) => if a = 0 then Φ.aggregateWindows lam Λ t else Φ.terms σ (some (.inr t, 1))

end Lists

end Frame

end Pke.IndependentFactors.Quad
