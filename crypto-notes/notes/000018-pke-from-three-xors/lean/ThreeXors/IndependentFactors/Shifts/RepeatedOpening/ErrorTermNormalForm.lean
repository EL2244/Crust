import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.OpeningAtManyNames
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.ProductsOverPositions
import ThreeXors.ThinTables.Windows.DimensionBound

/-! # The normal form of unknown terms

Definition 23.21 and Theorem 23.22(b) and (c). The known part of an unknown term is a polynomial, its datum, times one
vertex for each index in `Pos`. Each term gets a string of its own. Rename its vertices at that string and multiply out.
In every summand that has a right factor ζ, keep these factors and post the rest under new roots. The roots are sorted
into bins, and those of a bin are opened together at its cut. This leaves one product for each bin and type, and four
sorts of remainders.

The unknown terms have the type `Dbt`, the bins `Tg` and the unknowns `U`. The identity is proved in
`NormalFormIdentity`. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

section Unions

open Finset Pke.Keys

variable {Nd : Type} {C : Codes}

/-- Terms from pools that do not conflict combine into one consistent term. -/
theorem Fresh.biUnion {ι : Type} {s : Finset ι} {own : ι → Lit Nd C → Prop} {c : ι → ℕ} {L : ι → Finset (Lit Nd C)}
    (h : ∀ i ∈ s, Fresh (own i) (c i) (L i)) (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart (own i) (own j)) :
    Fresh (fun l => ∃ i ∈ s, own i l) (∑ i ∈ s, c i) (s.biUnion L) := by
  refine ⟨fun l hl l' hl' => ?_, card_biUnion_le.trans (sum_le_sum fun i hi => (h i hi).card_le), fun l hl => ?_⟩ <;>
    obtain ⟨i, hi, hl⟩ := mem_biUnion.1 hl
  · obtain ⟨j, hj, hl'⟩ := mem_biUnion.1 hl'
    obtain rfl | ne := eq_or_ne i j
    exacts [(h i hi).noClash l hl l' hl', (h i hi).not_clash (h j hj) (apart i hi j hj ne) l hl l' hl']
  · exact ((h i hi).mem l hl).imp_right fun e => ⟨i, hi, e⟩

end Unions

open Pke.Keys MvPolynomial Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {Src Ty Cmp : Type}

/-- The consistent terms with at most `c` literals, each of which is a node or lies in the pool `own`. -/
abbrev Terms (own : Lit Nd C → Prop) (c : ℕ) : Type := {θ : Finset (Lit Nd C) // Fresh own c θ}

noncomputable instance [Finite Nd] (own : Lit Nd C → Prop) (c : ℕ) : Fintype (Terms own c) := .ofFinite _

/-- A choice picks one summand of Σ π ζ + Ξ at each index: the product of some type, or the remainder (`none`). It does
not pick the remainder everywhere. -/
abbrev Choice (Pos Ty : Type) : Type := {τ : Pos → Option Ty // τ ≠ fun _ => none}

namespace CutLaw
variable {L : CutLaw σ Src Ty Cmp} {Pos : Type} {Cell : Pos → Type} {m : ℕ}

/-- The sets of a normal form (Definition 23.21). Each unknown term has a subject at every index, a string, a window `Y`
for its whole known part and a further window `B` for its datum. Each bin has a cut, and a carrier to which all its
roots are blind. -/
structure Norming (R : ∀ j, L.Renaming (Cell j) m) (Dbt Tg : Type) : Type where
  /-- The subject of an unknown term at each index. -/
  cell : Dbt → ∀ j, Cell j
  /-- The string at which its subjects are renamed. -/
  word : Dbt → Word m
  (Y B : Dbt → Finset X)
  /-- The carrier and the cut of a bin. -/
  (car cut : Tg → Finset X)
  /-- The bins of an unknown term. -/
  near : Dbt → Finset Tg
  /-- The source with which the new roots are opened. -/
  src : Src
  /-- The fixed region, in which right terms read the names. -/
  area : C.Area

namespace Norming
variable {R : ∀ j, L.Renaming (Cell j) m} {Dbt Tg : Type} (ν : Norming R Dbt Tg)

/-- A component of an unknown term indexes one possible window of a message. It consists of a bin and, at each index, a
term for the remainder and the index of a window of the left factor. -/
abbrev Comp (d : Dbt) : Type := ν.near d × ∀ j, Terms (R j).Own (3 * L.size + 6) × Renaming.Comp L

/-- The index of a window of a bin's left factor. It has a choice, the nodes and chunks of a right term, and the nodes
of a core term. -/
abbrev Out (_ : Norming R Dbt Tg) : Type := Choice Pos Ty × (Pos → Nodes Nd L.size × C.Chunk) × Nodes Nd L.size

/-- The pool of the normal form has the literals of the source of its roots and of all its renamings. -/
def Own (l : Lit Nd C) : Prop := L.own ν.src l ∨ ∃ j, (R j).Own l

variable [Fintype Pos]

/-- The window of the new root for an origin and a component. It is the carrier of the bin, together with the part of
`B` that lies in the windows of all the left factors and remainders in the message. -/
noncomputable def win (o : Dbt × Choice Pos Ty) (h : ν.Comp o.1) : Finset X :=
  ν.car h.1 ∪ ν.B o.1 ∩ Finset.univ.inf fun j =>
    (o.2.1 j).elim (σ.meet (h.2 j).1) fun ty => (R j).left (ν.cell o.1 j) (ν.word o.1) ty (h.2 j).2

/-- A right term of a choice. At each index with a type it has a core term and one literal of the cut, so its set lies
in a window of the product of the right factors. -/
noncomputable def rightTerm (τ : Choice Pos Ty) (g : Pos → Nodes Nd L.size × C.Chunk) : Finset (Lit Nd C) :=
  Finset.univ.biUnion fun j => (τ.1 j).elim ∅ fun ty =>
    insert (.reg true ((R j).code (phase m)) ν.area (g j).2) (L.coreTerm ((R j).src (phase m)) ty (g j).1)

/-- A left term is a right term together with a core term of the new roots. A bin's left factor respects the cut within
the set of such a term. -/
noncomputable def leftTerm (ty : Ty) (h : ν.Out) : Finset (Lit Nd C) :=
  L.coreTerm ν.src ty h.2.2 ∪ ν.rightTerm h.1 h.2.1

/-- The conditions of Definition 23.21 that concern only the sets: (Strings), (Common window), (Near bins), (Enough
bins) and (Bin pools). -/
structure Good : Prop where
  /-- (Strings) The strings have full length, and different terms have different strings. -/
  length : ∀ d, (ν.word d).1.length = m
  word : ν.word.Injective
  /-- (Common window) The subjects of a term keep its window `Y`, and every subject keeps that of some term. -/
  Y_subset : ∀ d j, ν.Y d ⊆ (R j).D (ν.cell d j)
  owner : ∀ j κ, ∃ d, ν.Y d ⊆ (R j).D κ
  /-- (Near bins) The bins of a term have carriers within its window `Y`. -/
  near : ∀ d, ∀ y ∈ ν.near d, ν.car y ⊆ ν.Y d
  /-- (Enough bins) A message can contain remainders Ξ at all indices but one, and each keeps only the part of `Y` that
  it shares with some term. The term has a bin whose carrier lies in what is left. -/
  meet : ∀ d (e : Pos → Dbt) j₀, ∃ y ∈ ν.near d, ∀ j ≠ j₀, ν.car y ⊆ ν.Y (e j)
  /-- (Bin pools) The pools of the renamings conflict neither with each other nor with that of the new roots. -/
  apart : Pairwise fun j j' => Apart (R j).Own (R j').Own
  apart_src : ∀ j, Apart (L.own ν.src) (R j).Own

variable {ν}

/-- A right term is consistent with any term from the source of the new roots. -/
theorem Good.union_rightTerm_fresh (h : ν.Good) (hR : ∀ j, (R j).Distinct) {c θ} (hθ : Fresh (L.own ν.src) c θ) (τ g) :
    Fresh ν.Own (c + Fintype.card Pos * (L.size + 2)) (θ ∪ ν.rightTerm τ g) := by
  refine hθ.union (own' := fun l => ∃ j, (R j).Own l) (Fresh.mono (Fresh.biUnion (c := fun _ => L.size + 2)
    (fun j _ => ?_) fun _ _ _ _ ne => h.apart ne) (fun l ⟨j, _, e⟩ => ⟨j, e⟩) (by simp))
    fun l l' e ⟨j, e'⟩ => h.apart_src j l l' e e'
  cases τ.1 j with
  | none => exact .empty
  | some ty =>
    rw [Option.elim_some, Finset.insert_eq, Finset.union_comm]
    exact ((L.coreTerm_fresh_own ..).union (.singleton (by rfl)) ((hR j).apart _ (phase m))).mono
      (fun l e => ⟨_, e⟩) le_rfl

/-- The terms in the windows of a bin's left and right factors of one type are consistent with each other. -/
theorem Good.leftTerm_union_fresh (h : ν.Good) (hR : ∀ j, (R j).Distinct) (ty h' n) :
    Fresh ν.Own ((Fintype.card Pos + 2) * (L.size + 2)) (ν.leftTerm ty h' ∪ L.coreTerm ν.src ty n) := by
  rw [leftTerm, Finset.union_right_comm]
  exact (h.union_rightTerm_fresh hR (L.coreTerm_union_fresh ..) ..).mono le_rfl (by lia)

/-- Every window of the product of the right factors contains the set of a right term. Its chunks are those that the
names have in the fixed region. -/
theorem Good.meet_rightTerm_subset (h : ν.Good) (d τ) (n : Pos → Nodes Nd L.size) :
    σ.meet (ν.rightTerm τ fun j => (n j, (R j).name (ν.cell d j) (ν.word d) ν.area)) ⊆ Finset.univ.inf fun j =>
      (τ.1 j).elim .univ fun ty => (R j).right (ν.cell d j) (ν.word d) ty (n j) := by
  refine Finset.le_inf fun j hj => (System.meet_antitone (Finset.subset_biUnion_of_mem _ hj)).trans ?_
  cases τ.1 j with
  | none => exact Finset.subset_univ _
  | some ty =>
    simp only [Option.elim_some, System.meet_insert, Renaming.right, Renaming.cut, h.length d, Finset.inter_comm]
    exact Finset.inter_subset_inter_left (System.real_reg_subset_coded ..)

end Norming

end CutLaw

namespace Forest
variable {L : CutLaw σ Src Ty Cmp} {Rt Rc Pos : Type} [Fintype Pos] {Cell : Pos → Type} {m : ℕ}

/-- **Definition 23.21,** a normal form in a forest. It has a renaming for each index. An origin is an unknown term and
a choice, and it has a new root for each component, with the cut of that component's bin. -/
structure Norm (F : Forest L Rt Rc) (Cell : Pos → Type) (m : ℕ) (Dbt Tg U : Type) : Type where
  ren : ∀ j, F.Rename (Cell j) m
  sets : CutLaw.Norming (fun j => (ren j).toRenaming) Dbt Tg
  good : sets.Good
  /-- A term that is not used is treated as zero. It still has its roots. -/
  used : Dbt → Prop
  /-- The unknown that multiplies the known part of a term. -/
  label : Dbt → U
  /-- The unknown of a bin. Only terms with the same unknown can be added, so they alone share bins. -/
  labelTg : Tg → U
  label_near : ∀ d, ∀ y ∈ sets.near d, labelTg y = label d
  /-- The new roots, by origin and component. -/
  pad : ∀ o : Dbt × Choice Pos Ty, sets.Comp o.1 → Rt
  /-- (Bin roots) The class of the new roots. The next fields give their source, cuts, windows and names. -/
  padCls : Rc
  src_pad : F.src (padCls, []) = sets.src
  cls_pad : ∀ o h, F.cls (pad o h) = padCls
  cut_pad : ∀ o h, F.rootCut (pad o h) = some (sets.cut h.1)
  win_pad : ∀ o h, F.rootWin (pad o h) = sets.win o h
  name_pad : Function.Injective fun k : Σ o : Dbt × Choice Pos Ty, sets.Comp o.1 => F.name (pad k.1 k.2, [])
  /-- (Classes) The classes of different renamings are incomparable with each other and with that of the new roots. -/
  unrelated : Pairwise fun j j' => ∀ p p', ¬((ren j).cls p).Related ((ren j').cls p')
  unrelated_pad : ∀ j p, ((ren j).cls p).1 ≠ padCls

namespace Norm
variable {F : Forest L Rt Rc} {Dbt Tg U : Type} (ν : F.Norm Cell m Dbt Tg U)

/-- The vertex that an unknown term has at the index `j`. -/
def node (d : Dbt) (j : Pos) : F.Node := (ν.ren j).node (ν.sets.cell d j)

/-- The class is that of a child of a new root, or of a child of a vertex that one of the renamings opens. -/
def Below (c : NodeClass Rc Ty) : Prop := (∃ r, c = NodeClass.child (ν.padCls, []) r) ∨ ∃ j, (ν.ren j).Below c

/-- A multidegree is small for the normal form if it is a nonempty antichain of classes that satisfy `Below`, at most
three times as many as there are indices. -/
structure Small (t : Multiset (NodeClass Rc Ty)) : Prop where
  ne_zero : t ≠ 0
  antichain : Antichain t
  card_le : t.card ≤ 3 * Fintype.card Pos
  below : ∀ c ∈ t, ν.Below c

/-- The multidegree of a bin's right factor. -/
def binRightDegree (ty : Ty) : Multiset (NodeClass Rc Ty) := {NodeClass.child (ν.padCls, []) (some (ty, 1))}

/-- The multidegree of a bin's left factor, in the monomials that come from the choice `τ`. It includes the right
factors that this choice keeps. -/
noncomputable def binLeftDegree (ty : Ty) (τ : Choice Pos Ty) : Multiset (NodeClass Rc Ty) :=
  ∑ j, (τ.1 j).elim 0 ((ν.ren j).rightDegree m) + {NodeClass.child (ν.padCls, []) (some (ty, 0))}

/-- The new roots are indexed by an origin and a component. -/
abbrev Root : Type := Σ o : Dbt × Choice Pos Ty, ν.sets.Comp o.1

/-- A new root as a vertex of the forest. -/
def rootNode (k : ν.Root) : F.Node := (ν.pad k.1 k.2, [])

/-- The children of the roots of a bin. -/
def Pads (y : Tg) : Set F.Node := {n | ∃ k : ν.Root, ∃ c, k.2.1 = y ∧ n = F.child (ν.rootNode k) c}

/-- The lines of all subjects in all the renamings. -/
def Lines : Set F.Node := ⋃ j, ⋃ κ, (ν.ren j).Line κ m

/-- The lines of the subjects of those used terms that have `y` among their bins. -/
def LinesOf (y : Tg) : Set F.Node :=
  {n | ∃ d j, ν.used d ∧ y ∈ ν.sets.near d ∧ n ∈ (ν.ren j).Line (ν.sets.cell d j) m}

theorem line_subset (j κ) : (ν.ren j).Line κ m ⊆ ν.Lines := Set.subset_iUnion₂ (s := fun j κ => (ν.ren j).Line κ m) j κ

/-- Antichains from different renamings add up to an antichain, by (Classes). -/
theorem antichain_sum {t : Pos → Multiset (NodeClass Rc Ty)} (h : ∀ j, Antichain (t j))
    (below : ∀ j, ∀ c ∈ t j, (ν.ren j).Below c) : Antichain (∑ j, t j) :=
  IndependentFactors.antichain_sum _ (fun j _ => h j) fun j j' ne c hc c' hc' r => by
    obtain ⟨⟨p, _, rfl⟩, p', _, rfl⟩ := And.intro (below j c hc) (below j' c' hc')
    exact ν.unrelated ne p p' r.of_child

/-- One small multidegree from each renaming adds up to a small multidegree of the normal form. -/
theorem small_sum {t : Pos → Multiset (NodeClass Rc Ty)} (h : ∀ j, (ν.ren j).Small (t j)) [Nonempty Pos] :
    ν.Small (∑ j, t j) where
  ne_zero e := (h (Classical.arbitrary _)).ne_zero (Finset.sum_eq_zero_iff.1 e _ (Finset.mem_univ _))
  antichain := ν.antichain_sum (fun j => (h j).antichain) fun j => (h j).below
  card_le := by
    rw [Multiset.card_sum, mul_comm]
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => (h j).card_le
  below c hc :=
    let ⟨j, _, hc⟩ := Multiset.mem_sum.1 hc
    .inr ⟨j, (h j).below c hc⟩

/-- A cofactor times an opened new root has a small multidegree (Theorem 23.22(b)). -/
theorem small_add_opened (τ : Choice Pos Ty) {t : Multiset (NodeClass Rc Ty)}
    (ht : t ∈ NodeClass.opened (ν.padCls, [])) : ν.Small (∑ j, (τ.1 j).elim 0 ((ν.ren j).rightDegree m) + t) := by
  obtain ⟨ne, anti, card, below⟩ := NodeClass.of_mem_opened ht
  have one (j) : Antichain ((τ.1 j).elim 0 ((ν.ren j).rightDegree m)) ∧
      ((τ.1 j).elim 0 ((ν.ren j).rightDegree m)).card ≤ 1 ∧
      ∀ c ∈ (τ.1 j).elim 0 ((ν.ren j).rightDegree m), (ν.ren j).Below c := by
    cases τ.1 j <;> simp [Rename.rightDegree, Rename.Below]
    exact ⟨_, _, rfl⟩
  have pos : 0 < Fintype.card Pos := Fintype.card_pos_iff.2 ⟨(Function.ne_iff.1 τ.2).choose⟩
  refine ⟨by simp [ne], antichain_add.2 ⟨ν.antichain_sum (one · |>.1) (one · |>.2.2), anti, fun c hc c' hc' r => ?_⟩,
    ?_, fun c hc => (Multiset.mem_add.1 hc).elim (fun hc => ?_) fun hc => .inl (below c hc)⟩
  · obtain ⟨j, -, hc⟩ := Multiset.mem_sum.1 hc
    obtain ⟨⟨p, _, rfl⟩, _, rfl⟩ := And.intro ((one j).2.2 c hc) (below c' hc')
    exact ν.unrelated_pad j p r.1
  · have := Finset.sum_le_card_nsmul .univ _ _ fun j _ => (one j).2.1
    rw [Multiset.card_add, Multiset.card_sum]
    simp only [Finset.card_univ, smul_eq_mul] at this
    omega
  · obtain ⟨j, -, hc⟩ := Multiset.mem_sum.1 hc
    exact .inr ⟨j, (one j).2.2 c hc⟩

/-- The product of a bin's two factors has a small multidegree. -/
theorem small_left_add_right (ty τ) : ν.Small (ν.binLeftDegree ty τ + ν.binRightDegree ty) := by
  rw [binLeftDegree, add_assoc]
  exact ν.small_add_opened τ (.inr ⟨ty, rfl⟩)

variable [Fintype Nd] [Fintype Ty] [Fintype Cmp] [∀ j, Fintype (Cell j)] [Fintype Dbt]

/-- The remainder Ξ of the vertex of an unknown term at the index `j`, renamed at the string of the term. -/
noncomputable def xi (d : Dbt) (j : Pos) : Poly X F.Node :=
  (ν.ren j).xi (ν.sets.cell d j) (ν.sets.word d).1 (ν.sets.word d).2

/-- The message of an origin is the datum `A` times the left factors and remainders that its choice picks. It is posted
under the roots of the origin. -/
noncomputable def msg (A : Dbt → Poly X F.Node) (o : Dbt × Choice Pos Ty) : Poly X F.Node :=
  if ν.used o.1 then A o.1 * ∏ j, (o.2.1 j).elim (ν.xi o.1 j) ((ν.ren j).pi (ν.sets.cell o.1 j) (ν.sets.word o.1))
  else 0

/-- The cofactor of an origin is the product of the right factors that its choice picks. -/
noncomputable def cof (o : Dbt × Choice Pos Ty) : Poly X F.Node :=
  if ν.used o.1 then ∏ j, (o.2.1 j).elim 1 ((ν.ren j).ze (ν.sets.cell o.1 j) (ν.sets.word o.1)) else 0

/-- The aggregates of the normal form, one for each choice. The renamings have their own aggregates besides. -/
noncomputable def letter (A : Dbt → Poly X F.Node) : Choice Pos Ty → Poly X F.Node :=
  Post.letter Prod.snd (ν.msg A + fun o => F.roots (ν.pad o))

/-- The roots of a bin. -/
noncomputable def roots (y : Tg) : Finset ν.Root := {k | k.2.1 = y}

omit [Fintype Cmp] [∀ j, Fintype (Cell j)] in
theorem mem_roots {y : Tg} {k : ν.Root} : k ∈ ν.roots y ↔ k.2.1 = y := Finset.mem_filter_univ k

/-- The left factor of a bin for a type. It comes from merging the roots of the bin, and takes in their cofactors. -/
noncomputable def left (y : Tg) (ty : Ty) : Poly X F.Node :=
  F.openLeft (ν.roots y) ν.rootNode (fun k => ν.cof k.1) ty

/-- The right factor of a bin for a type. -/
noncomputable def right (y : Tg) (ty : Ty) : Poly X F.Node := F.openRight (ν.roots y) ν.rootNode ty

/-- The summand of a known part that takes the remainder Ξ at every index. It is not posted. -/
noncomputable def restAll (A : Dbt → Poly X F.Node) (d : Dbt) : Poly X F.Node :=
  if ν.used d then A d * ∏ j, ν.xi d j else 0

/-- The remainder from the messages of other terms in the same aggregates. It is linear in their data. -/
noncomputable def restData (A : Dbt → Poly X F.Node) (d : Dbt) : Poly X F.Node :=
  ∑ τ, Post.foreign Prod.snd (ν.msg A) (d, τ) * ν.cof (d, τ)

/-- The remainder from the roots of other terms in the same aggregates. -/
noncomputable def restPads (d : Dbt) : Poly X F.Node :=
  ∑ τ, Post.foreign Prod.snd (fun o => F.rootsOpened (ν.pad o)) (d, τ) * ν.cof (d, τ)

/-- The remainder from merging the roots of a bin. -/
noncomputable def restOpen (y : Tg) : Poly X F.Node := F.openRest (ν.roots y) ν.rootNode fun k => ν.cof k.1

omit [∀ j, Fintype (Cell j)] [Fintype Dbt] in
/-- A cofactor has the window `Y` of its term, together with an intersection of windows of its right factors. -/
theorem cof_mem (o : Dbt × Choice Pos Ty) : ν.cof o ∈ F.symbols.span fun W G t => ∃ n : Pos → Nodes Nd L.size,
    W = ν.sets.Y o.1 ∪ (Finset.univ.inf fun j => (o.2.1 j).elim .univ fun ty =>
      (ν.ren j).right (ν.sets.cell o.1 j) (ν.sets.word o.1) ty (n j)) ∧
    G = .univ ∧ t = ∑ j, (o.2.1 j).elim 0 ((ν.ren j).rightDegree m) := by
  unfold cof
  split_ifs
  · refine Symbols.span_le_span ?_ (Symbols.prod_mem_span .univ (p := fun j W t => ∃ n, W = ν.sets.Y o.1 ∪
      (o.2.1 j).elim .univ (fun ty => (ν.ren j).right (ν.sets.cell o.1 j) (ν.sets.word o.1) ty n) ∧
        t = (o.2.1 j).elim 0 ((ν.ren j).rightDegree m)) fun j _ => ?_)
    · rintro _ _ _ ⟨rfl, w, τ, h, rfl, rfl⟩
      choose n hw hτ using fun j => h j (Finset.mem_univ j)
      refine ⟨_, _, ⟨n, rfl, rfl, Finset.sum_congr rfl fun j _ => hτ j⟩, Finset.le_inf fun j _ => ?_, by grind⟩
      exact hw j ▸ Finset.union_subset_union_right (Finset.inf_le (Finset.mem_univ j))
    · cases o.2.1 j with
      | none => exact Symbols.Mon_le_span_of ⟨rfl, ⟨∅, by simp⟩, rfl, rfl⟩ (Symbols.C_mem_Mon one_mem_Bl)
      | some ty =>
        refine Symbols.span_le_span ?_ ((ν.ren j).ze_mem _ _ ty)
        rintro _ _ _ ⟨n, rfl, rfl, rfl⟩
        exact ⟨_, _, ⟨rfl, n, rfl, by rw [ν.good.length]; rfl⟩,
          Finset.union_subset_union_left (ν.good.Y_subset _ j), by grind⟩
  · exact zero_mem _

omit [Fintype Cmp] [∀ j, Fintype (Cell j)] in
/-- The roots of a bin are alike, with the cut and the carrier of the bin. -/
theorem alike (y : Tg) : F.Alike (ν.roots y) ν.rootNode (ν.padCls, []) (ν.sets.cut y) (ν.sets.car y) where
  cl k _ := by simp [cl, rootNode, ν.cls_pad]
  cut k hk := by simp [cut, rootNode, ν.cut_pad, ν.mem_roots.1 hk]
  subset k hk := by simp [win, rootNode, ν.win_pad, CutLaw.Norming.win, ν.mem_roots.1 hk]
  name := ν.name_pad.injOn

omit [∀ j, Fintype (Cell j)] in
/-- The cofactor of a root has the carrier of its bin as a window, together with the set of a right term. -/
theorem cof_mem_rightTerm {y} (k) (hk : k ∈ ν.roots y) : ν.cof k.1 ∈ F.symbols.span fun W G t => ∃ g,
    W = ν.sets.car y ∪ σ.meet (ν.sets.rightTerm k.1.2 g) ∧ G = .univ ∧
      t = ∑ j, (k.1.2.1 j).elim 0 ((ν.ren j).rightDegree m) := by
  refine Symbols.span_le_span ?_ (ν.cof_mem k.1)
  rintro _ _ _ ⟨n, rfl, rfl, rfl⟩
  exact ⟨_, _, ⟨_, rfl, rfl, rfl⟩, Finset.union_subset_union (ν.good.near _ _ (ν.mem_roots.1 hk ▸ k.2.1.2))
    (ν.good.meet_rightTerm_subset ..), by grind⟩

omit [∀ j, Fintype (Cell j)] in
/-- **Theorem 23.22(b).** A bin's left factor is blind to the carrier, and to the complement of the cut within the set
of a left term. -/
theorem left_mem (y ty) : ν.left y ty ∈ F.symbols.span fun W G t => ∃ h : ν.sets.Out,
    W = ν.sets.car y ∪ σ.meet (ν.sets.leftTerm ty h) ∩ (ν.sets.cut y)ᶜ ∧ G = .univ ∧ t = ν.binLeftDegree ty h.1 := by
  refine Symbols.span_le_span ?_ ((ν.alike y).left_mem ν.cof_mem_rightTerm ty)
  rw [ν.src_pad]
  rintro _ _ _ ⟨k, -, _, _, _, n, ⟨g, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨_, _, ⟨(k.1.2, g, n), rfl, rfl, rfl⟩, ?_, by grind⟩
  rw [CutLaw.Norming.leftTerm, System.meet_union]
  grind

omit [∀ j, Fintype (Cell j)] in
/-- **Theorem 23.22(b).** A bin's right factor is blind to the carrier, and to the cut within the set of a core term. -/
theorem right_mem (y ty) : ν.right y ty ∈ F.symbols.span fun W G t => ∃ n,
    W = ν.sets.car y ∪ σ.meet (L.coreTerm ν.sets.src ty n) ∩ ν.sets.cut y ∧ G = .univ ∧ t = ν.binRightDegree ty :=
  ν.src_pad ▸ (ν.alike y).right_mem ty

omit [∀ j, Fintype (Cell j)] in
/-- The remainder of a bin has small multidegrees, and its windows contain the carrier and the set of a short term
(Theorem 23.22(e)). -/
theorem restOpen_mem (y) : ν.restOpen y ∈ F.symbols.span fun W G t =>
    ∃ θ, Fresh ν.sets.Own ((Fintype.card Pos + 1) * (3 * L.size + 6)) θ ∧ W = ν.sets.car y ∪ σ.meet θ ∧ G = .univ ∧
      ν.Small t := by
  refine Symbols.span_le_span ?_ ((ν.alike y).rest_mem ν.cof_mem_rightTerm)
  rw [ν.src_pad]
  rintro _ _ _ ⟨k, -, _, _, _, θ, t, ht, ⟨g, rfl, rfl, rfl⟩, hθ, rfl, rfl, rfl⟩
  refine ⟨_, _, ⟨_, (ν.good.union_rightTerm_fresh (fun j => (ν.ren j).distinct) hθ k.1.2 g).mono le_rfl (by lia),
    rfl, rfl, ν.small_add_opened _ ht⟩, ?_, by grind⟩
  rw [System.meet_union]
  grind

variable {ν} {A : Dbt → Poly X F.Node} {S : Set F.Node}

omit [Fintype Dbt] in
/-- The remainders of the renamings read only the lines. -/
theorem xi_mem_supported (d j) : ν.xi d j ∈ supported (Table X) ν.Lines :=
  supported_mono (Set.subset_iUnion (fun j => ⋃ κ, (ν.ren j).Line κ m) j) ((ν.ren j).xi_mem_supported _ _ _)

omit [∀ j, Fintype (Cell j)] [Fintype Dbt] in
/-- A cofactor reads only the lines of the subjects of its own term. -/
theorem cof_mem_supported {o : Dbt × Choice Pos Ty} (h : ν.used o.1 → ∀ j, (ν.ren j).Line (ν.sets.cell o.1 j) m ⊆ S) :
    ν.cof o ∈ supported (Table X) S := by
  refine ite_mem.2 ⟨fun used => prod_mem fun j _ => ?_, fun _ => zero_mem _⟩
  cases o.2.1 j
  exacts [one_mem _, supported_mono (by rw [ν.good.length]; exact h used j) ((ν.ren j).ze_mem_supported _ _ _)]

omit [Fintype Dbt] in
/-- A message reads only the lines and what its datum reads (Theorem 23.22(c)). -/
theorem msg_mem_supported {o : Dbt × Choice Pos Ty} (hA : ν.used o.1 → A o.1 ∈ supported (Table X) S) :
    ν.msg A o ∈ supported (Table X) (S ∪ ν.Lines) := by
  refine ite_mem.2 ⟨fun used => mul_mem (supported_mono Set.subset_union_left (hA used))
    (supported_mono Set.subset_union_right (prod_mem fun j _ => ?_)), fun _ => zero_mem _⟩
  cases o.2.1 j
  exacts [xi_mem_supported _ j,
    supported_mono (by rw [ν.good.length]; exact ν.line_subset j _) ((ν.ren j).pi_mem_supported _ _ _)]

omit [Fintype Cmp] [∀ j, Fintype (Cell j)] in
theorem child_mem_pads {y} (k) (hk : k ∈ ν.roots y) (c) : F.child (ν.rootNode k) c ∈ ν.Pads y :=
  ⟨k, c, ν.mem_roots.1 hk, rfl⟩

omit [∀ j, Fintype (Cell j)] in
/-- The cofactors of the roots of a bin read only the lines of the terms that have this bin. -/
theorem cof_mem_linesOf {y} (k) (hk : k ∈ ν.roots y) : ν.cof k.1 ∈ supported (Table X) (ν.Pads y ∪ ν.LinesOf y) :=
  cof_mem_supported fun used j _ hn => .inr ⟨_, j, used, ν.mem_roots.1 hk ▸ k.2.1.2, hn⟩

omit [∀ j, Fintype (Cell j)] in
/-- A bin's left factor reads only the children of its roots and the lines of its terms (Theorem 23.22(c)). -/
theorem left_mem_supported (y ty) : ν.left y ty ∈ supported (Table X) (ν.Pads y ∪ ν.LinesOf y) :=
  openLeft_mem_supported (fun k hk c => .inl (child_mem_pads k hk c)) cof_mem_linesOf ty

omit [∀ j, Fintype (Cell j)] in
/-- A bin's right factor reads only the children of its roots. -/
theorem right_mem_supported (y ty) : ν.right y ty ∈ supported (Table X) (ν.Pads y) :=
  openRight_mem_supported child_mem_pads ty

omit [∀ j, Fintype (Cell j)] in
/-- The remainder of a bin reads only the children of its roots and the lines of its terms. -/
theorem restOpen_mem_supported (y) : ν.restOpen y ∈ supported (Table X) (ν.Pads y ∪ ν.LinesOf y) :=
  openRest_mem_supported (fun k hk c => .inl (child_mem_pads k hk c)) cof_mem_linesOf

/-- The remainders of a term read only the lines, the children of the new roots, and what the data read. -/
theorem rest_mem_supported (hA : ∀ d, ν.used d → A d ∈ supported (Table X) S) (d) :
    ν.restAll A d + ν.restData A d + ν.restPads d ∈ supported (Table X) (S ∪ ν.Lines ∪ ⋃ y, ν.Pads y) := by
  have cof (τ) : ν.cof (d, τ) ∈ supported (Table X) (S ∪ ν.Lines ∪ ⋃ y, ν.Pads y) :=
    cof_mem_supported fun _ j _ hn => .inl (.inr (ν.line_subset j _ hn))
  refine add_mem (add_mem (ite_mem.2 ⟨fun used => mul_mem (supported_mono (fun _ hn => .inl (.inl hn)) (hA d used))
    (prod_mem fun j _ => supported_mono (fun _ hn => .inl (.inr hn)) (xi_mem_supported d j)), fun _ => zero_mem _⟩)
    (sum_mem fun τ _ => mul_mem (Post.foreign_mem_supported (fun o => ?_) _) (cof τ)))
    (sum_mem fun τ _ => mul_mem (Post.foreign_mem_supported (fun o => ?_) _) (cof τ))
  · exact supported_mono Set.subset_union_left (msg_mem_supported (hA o.1))
  · refine supported_mono ?_ (F.rootsOpened_mem_supported (ν.pad o))
    exact fun _ ⟨h, c, e⟩ => .inr (Set.mem_iUnion.2 ⟨h.1, ⟨o, h⟩, c, rfl, e⟩)

end Norm

end Forest

end Pke.IndependentFactors
