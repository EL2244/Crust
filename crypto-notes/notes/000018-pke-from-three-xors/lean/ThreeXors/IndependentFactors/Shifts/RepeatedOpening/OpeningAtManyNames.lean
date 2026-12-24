import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.OpeningAtOneCut

/-! # Opening a vertex at many names

Section 23.4. A vertex occurs in many unknown terms, and each of them needs it as a sum of products at a cut of its own.
A renaming (`Forest.Rename`) writes the vertex as Σ π ζ + Ξ for every bit string of bounded length (Theorem 23.20,
`Forest.Rename.identity`). To add a bit to the string, it posts each left factor π under new roots, and opens these
roots at the new cut.

The file has three parts: the windows (`CutLaw.Renaming`), the multidegrees (`Small`), and the polynomials π, ζ and Ξ,
which are called `pi`, `ze` and `xi`. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {Src Ty Cmp : Type}

/-- The phase of a length selects a source and a region code. The empty string has those of the vertex itself, and
longer strings alternate between two others. -/
def phase : ℕ → Option Bool
  | 0 => none
  | n + 1 => some n.bodd

/-- Lengths of different parity have different phases. -/
theorem phase_ne {n n' : ℕ} (h : n.bodd = !n'.bodd) : phase n ≠ phase n' := by
  cases n <;> cases n' <;> simp_all [phase]

/-- The set of a short consistent term is large. -/
theorem Fresh.inside {own : Lit Nd C → Prop} {c : ℕ} {θ : Finset (Lit Nd C)} (h : Fresh own c θ) :
    Inside σ own c .univ (σ.meet θ) := ⟨θ, h, Finset.inter_subset_right⟩

/-- Either side of the set of a name contains the set of one literal. -/
theorem inside_coded (s : Bool) (r : C.Region) (y : C.Area → C.Chunk) :
    Inside σ (OfCode r) 1 .univ (σ.coded s r y) :=
  ⟨_, .singleton (by rfl), Finset.inter_subset_right.trans (meet_reg_subset_coded s r y (Classical.arbitrary _))⟩

/-- Any sides of the sets of two different names contain the set of a consistent pair of literals together. -/
theorem inside_coded_inter (s s' : Bool) (r : C.Region) {y y' : C.Area → C.Chunk} (ne : y ≠ y') :
    Inside σ (OfCode r) 2 .univ (σ.coded s r y ∩ σ.coded s' r y') :=
  let ⟨_, free, sub⟩ := exists_pair_subset_coded (σ := σ) s s' r ne
  ⟨_, ⟨free, Finset.card_le_two, by simp [OfCode, source]⟩, Finset.inter_subset_right.trans sub⟩

/-- **Definition 23.16,** the sets of a renaming of the subjects `Cell` along strings of at most `m` bits. There is a
source and a region code for each phase, and a name for each subject and string. All the factors of a subject `κ` keep
the window `D κ`. -/
structure CutLaw.Renaming (L : CutLaw σ Src Ty Cmp) (Cell : Type) (m : ℕ) : Type where
  D : Cell → Finset X
  src : Option Bool → Src
  code : Option Bool → C.Region
  name : Cell → Word m → C.Area → C.Chunk

namespace CutLaw.Renaming
variable {L : CutLaw σ Src Ty Cmp} {Cell : Type} {m : ℕ} (ρ : L.Renaming Cell m)

/-- The index of a window of a left factor. It has a type and nodes for the right factor of the previous string, and
nodes for the core term of the present one. -/
abbrev Comp (L : CutLaw σ Src Ty Cmp) : Type := Ty × Nodes Nd L.size × Nodes Nd L.size

/-- The cut at which a subject is opened for a string is the set of their name. -/
noncomputable def cut (κ : Cell) (x : Word m) : Finset X := σ.coded true (ρ.code (phase x.1.length)) (ρ.name κ x)

/-- What the window of a right factor has besides `D κ`: the cut, within the set of a core term. -/
noncomputable def right (κ : Cell) (x : Word m) (ty : Ty) (n : Nodes Nd L.size) : Finset X :=
  σ.meet (L.coreTerm (ρ.src (phase x.1.length)) ty n) ∩ ρ.cut κ x

/-- What the window of a left factor has besides `D κ`: the complement of the cut, within the set of a core term. It is
intersected with a window of the previous right factor, which has become part of the left one. -/
noncomputable def left (κ : Cell) (x : Word m) (ty : Ty) (h : Comp L) : Finset X :=
  (match x with
    | ⟨[], _⟩ => .univ
    | ⟨_ :: y, hy⟩ => ρ.right κ ⟨y, Nat.le_of_lt hy⟩ h.1 h.2.1) ∩
  (σ.meet (L.coreTerm (ρ.src (phase x.1.length)) ty h.2.2) ∩ (ρ.cut κ x)ᶜ)

/-- The pool of the renaming has the literals of its three sources and its three region codes. -/
def Own (l : Lit Nd C) : Prop := ∃ p, L.own (ρ.src p) l ∨ OfCode (ρ.code p) l

/-- The sets are conflict-free, as in Definition 23.16. The sources and codes of the three phases are different and do
not conflict, and no name is used twice in one phase. -/
structure Distinct : Prop where
  src : ρ.src.Injective
  code : ρ.code.Injective
  apart : ∀ p p', Apart (L.own (ρ.src p)) (OfCode (ρ.code p'))
  name : ∀ κ x κ' x', phase x.1.length = phase x'.1.length → ρ.name κ x = ρ.name κ' x' → κ = κ' ∧ x = x'

/-- The pool of one phase has the literals of its source and its region code. -/
def PhasePool (p : Option Bool) : Lit Nd C → Prop := L.own (ρ.src p) ⊔ OfCode (ρ.code p)

/-- The pool of a phase is part of the pool of the renaming. -/
theorem phasePool_le (p) : ρ.PhasePool p ≤ ρ.Own := fun _ h => ⟨p, h⟩

variable {ρ}

/-- **Lemma 23.17(a).** The pools of different phases do not conflict. -/
theorem Distinct.apart_phasePool (h : ρ.Distinct) {p p'} (ne : p ≠ p') : Apart (ρ.PhasePool p) (ρ.PhasePool p') := by
  rintro l l' (e | e) (e' | e')
  exacts [L.apart (h.src.ne ne) l l' e e', h.apart _ _ l l' e e', (h.apart _ _).symm l l' e e',
    fun c => ne (h.code (by simpa [show source l = _ from e, show source l' = _ from e'] using source_eq_of_clash c))]

/-- Either side of a cut, within the set of a core term, is large for the pool of its phase (Lemma 23.17(b)). -/
theorem Distinct.inside_coreTerm_inter_coded (h : ρ.Distinct) (p ty n s y) :
    Inside σ (ρ.PhasePool p) (L.size + 2) .univ (σ.meet (L.coreTerm (ρ.src p) ty n) ∩ σ.coded s (ρ.code p) y) :=
  (L.coreTerm_fresh_own ..).inside.inter (inside_coded ..) (h.apart p p)

/-- The new part of a left window meets a right window of another subject or string in a large set. Either the two have
different phases, or they have different names in one region code. -/
theorem Distinct.inside_compl_inter_right (h : ρ.Distinct) {κ κ' : Cell} {x x' : Word m} (ne : (κ', x') ≠ (κ, x))
    (ty n' n) : Inside σ (ρ.PhasePool (phase x'.1.length) ⊔ ρ.PhasePool (phase x.1.length)) (2 * L.size + 4) .univ
      (σ.meet (L.coreTerm (ρ.src (phase x'.1.length)) ty n') ∩ (ρ.cut κ' x')ᶜ ∩ ρ.right κ x ty n) := by
  rw [right, cut, cut, System.compl_coded]
  by_cases e : phase x'.1.length = phase x.1.length
  · have names : ρ.name κ' x' ≠ ρ.name κ x := fun e' => ne (Prod.ext_iff.2 (h.name _ _ _ _ e e'))
    rw [e, Finset.inter_inter_inter_comm, ← System.meet_union]
    exact ((L.coreTerm_union_fresh ..).inside.inter (inside_coded_inter _ _ _ names) (h.apart _ _)).mono le_sup_left
      (by omega) subset_rfl subset_rfl
  · exact ((h.inside_coreTerm_inter_coded ..).inter (h.inside_coreTerm_inter_coded ..) (h.apart_phasePool e)).mono
      le_rfl (by omega) subset_rfl subset_rfl

/-- **Lemma 23.17(c).** A left and a right window of one type meet in a large set, if they differ in subject or string
and the lengths have the same parity. The parity keeps the older part of the left window in a third phase. -/
theorem Distinct.inside_left_inter_right (h : ρ.Distinct) {κ κ' : Cell} {x x' : Word m} (ne : (κ', x') ≠ (κ, x))
    (par : x'.1.length.bodd = x.1.length.bodd) (ty h' n) :
    Inside σ ρ.Own (3 * L.size + 6) .univ (ρ.left κ' x' ty h' ∩ ρ.right κ x ty n) := by
  have new := h.inside_compl_inter_right ne ty h'.2.2 n
  have le := sup_le (ρ.phasePool_le (phase x'.1.length)) (ρ.phasePool_le (phase x.1.length))
  obtain ⟨_ | ⟨b, y⟩, hy⟩ := x'
  · exact new.mono le (by omega) subset_rfl (by simp [left])
  · have apart {p : ℕ} (e : p.bodd = !y.length.bodd) := h.apart_phasePool (phase_ne e).symm
    refine ((h.inside_coreTerm_inter_coded _ h'.1 h'.2.1 true (ρ.name κ' ⟨y, Nat.le_of_lt hy⟩)).inter new ?_).mono
      (sup_le (ρ.phasePool_le _) le) (by omega) subset_rfl (Finset.inter_assoc ..).ge
    exact fun l l' e e' => e'.elim (apart (by simp) l l' e) (apart (by simpa using par.symm) l l' e)

end CutLaw.Renaming

namespace Forest
open CutLaw.Renaming (Comp)
variable {L : CutLaw σ Src Ty Cmp} {Rt Rc : Type}

/-- **Definition 23.18,** a renaming in a forest. Its subjects are vertices of one class. An origin consists of a
subject, an edge from a string to a longer one, and a type. It has a new root for each window of the left factor at the
shorter string, and these roots have the cut of the longer string. -/
structure Rename (F : Forest L Rt Rc) (Cell : Type) (m : ℕ) : Type extends L.Renaming Cell m where
  distinct : toRenaming.Distinct
  /-- The vertex of a subject. -/
  node : Cell → F.Node
  /-- The new roots of an origin. -/
  pad : Cell × Step m × Ty → Comp L → Rt
  /-- The class of all the subjects. -/
  cl : NodeClass Rc Ty
  /-- The two classes of the new roots, by the parity of the shorter string. -/
  padCls : Bool → Rc
  /-- (Subjects) The subjects have one class, and the cut of the empty string. -/
  cl_node : ∀ κ, F.cl (node κ) = cl
  cut_node : ∀ κ, F.cut (node κ) = toRenaming.cut κ ⟨[], m.zero_le⟩
  D_subset : ∀ κ, D κ ⊆ F.win (node κ)
  /-- (Phase classes) The three classes have the sources of the three phases. -/
  src_cl : F.src cl = src none
  src_pad : ∀ p, F.src (padCls p, []) = src (some p)
  padCls_ne : ∀ p, padCls p ≠ cl.1
  /-- (New roots) The classes, cuts, windows and names of the new roots. -/
  cls_pad : ∀ o h, F.cls (pad o h) = padCls o.2.1.parent.1.length.bodd
  cut_pad : ∀ o h, F.rootCut (pad o h) = some (toRenaming.cut o.1 o.2.1.child)
  win_pad : ∀ o h, F.rootWin (pad o h) = D o.1 ∪ toRenaming.left o.1 o.2.1.parent o.2.2 h
  name_pad : ∀ κ st, Function.Injective fun k : Ty × Comp L => F.name (pad (κ, st, k.1) k.2, [])

namespace Rename
variable {F : Forest L Rt Rc} {Cell : Type} {m : ℕ} (ρ : F.Rename Cell m)

/-- The class of the vertices that are opened in a phase: first the subjects, then the two classes of new roots. -/
def cls : Option Bool → NodeClass Rc Ty
  | none => ρ.cl
  | some p => (ρ.padCls p, [])

/-- The class is that of a child of a subject or of a new root. -/
def Below (c : NodeClass Rc Ty) : Prop := ∃ p r, c = (ρ.cls p).child r

/-- The new roots of a subject and an edge, over all types. They are opened together. -/
def stepNode (κ : Cell) (st : Step m) (k : Ty × Comp L) : F.Node := (ρ.pad (κ, st, k.1) k.2, [])

/-- The bucket of an origin is given by the parity of its length, its new bit and its type. So two posts with the same
right factor never share an aggregate. -/
def group (_ : F.Rename Cell m) (o : Cell × Step m × Ty) : Bool × Bool × Ty :=
  (o.2.1.parent.1.length.bodd, o.2.1.2, o.2.2)

/-- The vertices that the factors of a subject read at strings of length at most `n`. They are its own children and the
children of its new roots up to that length. -/
def Line (κ : Cell) (n : ℕ) : Set F.Node :=
  {ν | ∃ c, ν = F.child (ρ.node κ) c ∨ ∃ st k, st.child.1.length ≤ n ∧ ν = F.child (ρ.stepNode κ st k) c}

/-- The multidegree of a right factor at a string of length `n`. -/
def rightDegree (n : ℕ) (ty : Ty) : Multiset (NodeClass Rc Ty) := {(ρ.cls (phase n)).child (some (ty, 1))}

/-- The multidegree of a left factor. After the empty string, it includes that of a previous right factor, of type
`ty'`. -/
def leftDegree : ℕ → Ty → Ty → Multiset (NodeClass Rc Ty)
  | 0, ty, _ => {ρ.cl.child (some (ty, 0))}
  | n + 1, ty, ty' => ρ.rightDegree n ty' + {(ρ.cls (phase (n + 1))).child (some (ty, 0))}

/-- A multidegree is small for the renaming if it is a nonempty antichain of at most three classes, each a child of the
class of a phase. -/
structure Small (t : Multiset (NodeClass Rc Ty)) : Prop where
  ne_zero : t ≠ 0
  antichain : Antichain t
  card_le : t.card ≤ 3
  below : ∀ c ∈ t, ρ.Below c

/-- The vertices of each phase are opened with the source of that phase. -/
theorem src_cls : ∀ p, F.src (ρ.cls p) = ρ.src p
  | none => ρ.src_cl
  | some p => ρ.src_pad p

/-- The three phases have different root classes. -/
theorem fst_cls_injective : Function.Injective fun p => (ρ.cls p).1
  | none, none, _ => rfl
  | none, some p, e => (ρ.padCls_ne p e.symm).elim
  | some p, none, e => (ρ.padCls_ne p e).elim
  | some p, some p', e => ρ.distinct.src (by rw [← ρ.src_pad, ← ρ.src_pad, show ρ.padCls p = ρ.padCls p' from e])

/-- Children of the classes of the phases are comparable only if they have the same phase and role. -/
theorem child_related_child {p p' r r'} : ((ρ.cls p).child r).Related ((ρ.cls p').child r') ↔ p = p' ∧ r = r' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact NodeClass.child_related_child.2 rfl⟩
  obtain rfl := ρ.fst_cls_injective h.1
  exact ⟨rfl, NodeClass.child_related_child.1 h⟩

theorem below_child (p r) : ρ.Below ((ρ.cls p).child r) := ⟨p, r, rfl⟩

/-- **Lemma 23.19.** A left factor times a right factor has a small multidegree, if the lengths have the same parity. -/
theorem small_left_add_right {n n' : ℕ} (par : n'.bodd = n.bodd) (ty ty') :
    ρ.Small (ρ.leftDegree n' ty ty' + ρ.rightDegree n ty) := by
  obtain _ | n' := n'
  · change ρ.Small ({(ρ.cls none).child _} + _)
    constructor <;> simp [-Prod.forall, rightDegree, antichain_cons, child_related_child, below_child]
  · have := phase_ne (n := n') (n' := n' + 1) (by simp)
    have := phase_ne (n := n') (n' := n) (by simp [← par])
    constructor <;> simp [-Prod.forall, *, leftDegree, rightDegree, antichain_cons, child_related_child, below_child]

/-- **Lemma 23.19.** A right factor times an opened root of the next phase has a small multidegree. -/
theorem small_right_add {n : ℕ} {t} (h : t ∈ (ρ.cls (phase (n + 1))).opened) (ty) :
    ρ.Small (ρ.rightDegree n ty + t) := by
  obtain ⟨-, anti, card, child⟩ := NodeClass.of_mem_opened h
  have := phase_ne (n := n) (n' := n + 1) (by simp)
  rw [rightDegree, Multiset.singleton_add]
  refine ⟨by simp, antichain_cons.2 ⟨anti, fun c hc => ?_⟩, by simpa using Nat.lt_succ_of_le card,
    Multiset.forall_mem_cons.2 ⟨ρ.below_child .., fun c hc => ⟨_, child c hc⟩⟩⟩
  obtain ⟨r, rfl⟩ := child c hc
  simp [child_related_child, this]

theorem line_mono (κ : Cell) : Monotone (ρ.Line κ) := fun _ _ h _ ⟨c, e⟩ =>
  ⟨c, e.imp_right fun ⟨st, k, hst, e⟩ => ⟨st, k, hst.trans h, e⟩⟩

/-- The children of the new roots of an edge belong to the line, from the end of that edge on. -/
theorem child_mem_line {κ st n} (h : st.child.1.length ≤ n) (k c) : F.child (ρ.stepNode κ st k) c ∈ ρ.Line κ n :=
  ⟨c, .inr ⟨st, k, h, rfl⟩⟩

variable [Fintype Nd] [Fintype Ty]

/-- The new roots of a subject and an edge are alike, so they can be merged at the cut of the longer string. -/
theorem alike (κ : Cell) (st : Step m) :
    F.Alike .univ (ρ.stepNode κ st) (ρ.cls (phase st.child.1.length)) (ρ.cut κ st.child) (ρ.D κ) where
  cl k _ := Prod.ext (ρ.cls_pad ..) rfl
  cut k _ := by simp [Forest.cut, stepNode, ρ.cut_pad]
  subset k _ := by simp [Forest.win, stepNode, ρ.win_pad]
  name := (ρ.name_pad κ st).injOn

variable [Fintype Cmp]

/-- The right factor ζ of a subject, for a string and a type. After the empty string, it is the merged right factor of
the new roots of the last edge. -/
noncomputable def ze (κ : Cell) : Word m → Ty → Poly X F.Node
  | ⟨[], _⟩, ty => F.word (ρ.node κ) (some (ty, 1))
  | ⟨b :: y, h⟩, ty => F.openRight .univ (ρ.stepNode κ (⟨y, h⟩, b)) ty

/-- The left factor π of a subject, for a string and a type. After the empty string, it is the merged left factor of the
new roots of the last edge, with the previous right factors as cofactors. -/
noncomputable def pi (κ : Cell) : Word m → Ty → Poly X F.Node
  | ⟨[], _⟩, ty => F.word (ρ.node κ) (some (ty, 0))
  | ⟨b :: y, h⟩, ty => F.openLeft .univ (ρ.stepNode κ (⟨y, h⟩, b)) (fun k => ρ.ze κ ⟨y, Nat.le_of_lt h⟩ k.1) ty

/-- The message of an origin is the left factor at the shorter string. It is posted under the new roots of the
origin. -/
noncomputable def msg (o : Cell × Step m × Ty) : Poly X F.Node := ρ.pi o.1 o.2.1.parent o.2.2

variable [Fintype Cell]

/-- The aggregates of the renaming, one for each bucket. -/
noncomputable def letter : Bool × Bool × Ty → Poly X F.Node :=
  Post.letter ρ.group (ρ.msg + fun o => F.roots (ρ.pad o))

/-- What one edge adds to the remainder: the foreign parts of its posts times the right factors, and the remainder of
merging its roots. -/
noncomputable def stepRest (κ : Cell) (st : Step m) : Poly X F.Node :=
  ∑ ty, Post.foreign ρ.group (ρ.msg + fun o => F.rootsOpened (ρ.pad o)) (κ, st, ty) * ρ.ze κ st.parent ty +
    F.openRest .univ (ρ.stepNode κ st) fun k => ρ.ze κ st.parent k.1

/-- The remainder Ξ of a subject at a string. It starts as the first summand of the opened subject and grows with each
bit. -/
noncomputable def xi (κ : Cell) : (x : List Bool) → x.length ≤ m → Poly X F.Node
  | [], _ => F.word (ρ.node κ) none
  | b :: y, h => xi κ y (Nat.le_of_lt h) + ρ.stepRest κ (⟨y, h⟩, b)

/-- **Theorem 23.20(a).** Where the relations hold and the aggregates vanish, a subject equals Σ π ζ + Ξ at every
string. Each new bit is one use of Lemma 23.12 for each type, followed by Lemma 23.15(a). -/
theorem identity {φ : Poly X F.Node →+* F2} (node : ∀ κ, F.OpensAt φ (ρ.node κ))
    (pad : ∀ o h, F.OpensAt φ (ρ.pad o h, [])) (letter : ∀ l, φ (ρ.letter l) = 0) (κ : Cell) (x : Word m) :
    φ (MvPolynomial.X (ρ.node κ)) = φ (∑ ty, ρ.pi κ x ty * ρ.ze κ x ty + ρ.xi κ x.1 x.2) := by
  obtain ⟨x, h⟩ := x
  induction x with
  | nil => rw [node κ, opened, add_comm]; rfl
  | cons b y ih =>
    let st : Step m := (⟨y, h⟩, b)
    -- Each left factor is replaced by the opened roots under which it is posted.
    have post (ty) : φ (ρ.pi κ st.parent ty * ρ.ze κ st.parent ty) = _ :=
      Post.identity (o := (κ, st, ty)) (letter _) (fun o => map_roots (pad o)) _
    -- Together these are all the new roots of the edge, with the old right factors as cofactors.
    have roots : ∑ ty, F.rootsOpened (ρ.pad (κ, st, ty)) * ρ.ze κ st.parent ty =
        ∑ k, F.opened (ρ.stepNode κ st k) * ρ.ze κ st.parent k.1 := by
      simp only [rootsOpened, Finset.sum_mul, Fintype.sum_prod_type (α₁ := Ty) (α₂ := Comp L), stepNode]
    -- Merging them gives the factors at the longer string.
    rw [ih st.parent.2, map_add, map_sum]
    refine (congrArg (· + _) (Finset.sum_congr rfl fun ty _ => post ty)).trans ?_
    rw [← map_sum, ← map_add, Finset.sum_add_distrib, roots, sum_opened_mul]
    exact congrArg φ (by simp only [xi, stepRest, pi, ze, st, Step.parent]; ring)

omit [Fintype Cell] in
/-- The windows and the multidegree of a right factor (Theorem 23.20(b)). -/
theorem ze_mem (κ x ty) : ρ.ze κ x ty ∈ F.symbols.span fun W G t =>
    ∃ n, W = ρ.D κ ∪ ρ.right κ x ty n ∧ G = .univ ∧ t = ρ.rightDegree x.1.length ty := by
  obtain ⟨_ | ⟨b, y⟩, h⟩ := x
  · refine Symbols.span_le_span ?_ (word_mem_span (ρ.node κ) (ty, 1))
    rintro _ _ _ ⟨n, rfl, rfl, rfl⟩
    rw [ρ.cl_node, ρ.cut_node, ρ.src_cl]
    exact ⟨_, _, ⟨n, rfl, rfl, rfl⟩, Finset.union_subset_union_left (ρ.D_subset κ), by grind⟩
  · have := (ρ.alike κ (⟨y, h⟩, b)).right_mem ty
    rwa [ρ.src_cls] at this

omit [Fintype Cell] in
/-- The windows and multidegrees of a left factor (Theorem 23.20(b)). -/
theorem pi_mem (κ x ty) : ρ.pi κ x ty ∈ F.symbols.span fun W G t =>
    ∃ h, W = ρ.D κ ∪ ρ.left κ x ty h ∧ G = .univ ∧ t = ρ.leftDegree x.1.length ty h.1 := by
  obtain ⟨_ | ⟨b, y⟩, h⟩ := x
  · refine Symbols.span_le_span ?_ (word_mem_span (ρ.node κ) (ty, 0))
    rintro _ _ _ ⟨n, rfl, rfl, rfl⟩
    rw [ρ.cl_node, ρ.cut_node, ρ.src_cl]
    exact ⟨_, _, ⟨(ty, n, n), rfl, rfl, rfl⟩,
      Finset.union_subset_union (ρ.D_subset κ) Finset.inter_subset_right, by grind⟩
  · refine Symbols.span_le_span ?_ ((ρ.alike κ (⟨y, h⟩, b)).left_mem (fun k _ => ρ.ze_mem κ _ k.1) ty)
    rintro _ _ _ ⟨k, -, _, _, _, n, ⟨n', rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    rw [ρ.src_cls]
    exact ⟨_, _, ⟨(k.1, n', n), rfl, rfl, rfl⟩, (Finset.union_inter_distrib_left ..).le, by grind⟩

omit [Fintype Cell] in
/-- Each monomial of a message has the window of one of the roots under which it is posted, so these roots can hide
it. -/
theorem msg_mem (o) : ρ.msg o ∈ F.symbols.span fun W _ _ => ∃ h, W = F.rootWin (ρ.pad o h) := by
  refine Symbols.span_le_span ?_ (ρ.pi_mem _ _ _)
  exact fun W G _ ⟨h, e, _⟩ => ⟨W, G, ⟨h, e.trans (ρ.win_pad o h).symm⟩, subset_rfl, subset_rfl⟩

omit [Fintype Cell] in
/-- With its roots opened, a post has the windows of a left factor. Its product with a right factor of the same type and
parity has a small multidegree. -/
theorem post_mem (o) : (ρ.msg + fun o => F.rootsOpened (ρ.pad o)) o ∈ F.symbols.span fun W G t =>
    (∃ h, W = ρ.D o.1 ∪ ρ.left o.1 o.2.1.parent o.2.2 h) ∧ G = .univ ∧
      ∀ n : ℕ, o.2.1.parent.1.length.bodd = n.bodd → ρ.Small (t + ρ.rightDegree n o.2.2) := by
  refine add_mem (Symbols.span_le_span ?_ (ρ.pi_mem _ _ _)) (Symbols.span_le_span ?_ (F.rootsOpened_mem _))
  · rintro _ _ _ ⟨h, rfl, rfl, rfl⟩
    exact ⟨_, _, ⟨⟨h, rfl⟩, rfl, fun n par => ρ.small_left_add_right par ..⟩, subset_rfl, subset_rfl⟩
  · rintro _ _ t ⟨h, rfl, rfl, ht⟩
    refine ⟨_, _, ⟨⟨h, ρ.win_pad o h⟩, rfl, fun n par => ?_⟩, subset_rfl, subset_rfl⟩
    rw [ρ.cls_pad, par] at ht
    exact add_comm t _ ▸ ρ.small_right_add ht _

/-- What an edge adds to the remainder has large windows and small multidegrees, by Lemmas 23.17 and 23.19. -/
theorem stepRest_mem (κ st) : ρ.stepRest κ st ∈ F.symbols.span fun W G t =>
    ∃ κ' θ, Fresh ρ.Own (3 * L.size + 6) θ ∧ W = ρ.D κ ∩ ρ.D κ' ∪ σ.meet θ ∧ G = .univ ∧ ρ.Small t := by
  refine add_mem (sum_mem fun ty _ => Post.foreign_mul_mem ρ.post_mem (ρ.ze_mem _ _ _) ?_)
    (Symbols.span_le_span ?_ ((ρ.alike κ st).rest_mem fun k _ => ρ.ze_mem κ _ k.1))
  -- Another post in the bucket has the same parity, bit and type, and so another subject or string (Lemma 23.17(c)).
  · rintro ⟨κ', st', ty'⟩ ne group _ _ _ _ _ _ ⟨⟨h, rfl⟩, rfl, small⟩ ⟨n, rfl, rfl, rfl⟩
    obtain ⟨par, bit, rfl⟩ : _ ∧ st'.2 = st.2 ∧ ty' = ty := by simpa [Rename.group] using group
    obtain ⟨θ, fresh, sub⟩ := ρ.distinct.inside_left_inter_right (κ := κ) (κ' := κ') (fun e => ne (by
      simpa [Step.parent, Prod.ext_iff, Subtype.ext_iff, bit] using e)) par ty' h n
    rw [Finset.univ_inter] at sub
    exact ⟨_, _, ⟨κ', θ, fresh, rfl, rfl, small _ par⟩, by grind, by grind⟩
  -- In the remainder of the merging, an old right window meets the set of a term from the next phase.
  · rintro _ _ _ ⟨k, -, _, _, _, x, t, ht, ⟨n, rfl, rfl, rfl⟩, fresh, rfl, rfl, rfl⟩
    rw [ρ.src_cls] at fresh
    obtain ⟨θ, fresh, sub⟩ := (ρ.distinct.inside_coreTerm_inter_coded (phase st.parent.1.length) k.1 n true _).inter
      (fresh.mono le_sup_left le_rfl).inside (ρ.distinct.apart_phasePool (phase_ne (by simp [Step.parent, Step.child])))
    refine ⟨_, _, ⟨κ, θ, fresh.mono (sup_le (ρ.phasePool_le _) (ρ.phasePool_le _)) (by omega), rfl, rfl,
      ρ.small_right_add ht _⟩, ?_, by grind⟩
    rw [Finset.inter_self, ← Finset.union_inter_distrib_left]
    exact Finset.union_subset_union_right (Finset.univ_inter (σ.meet θ) ▸ sub)

/-- **Theorem 23.20(c).** Each monomial of the remainder has a small multidegree. Its window contains the set of a short
term, and the part of `D κ` that is shared with one subject `κ'`. -/
theorem xi_mem (κ x h) : ρ.xi κ x h ∈ F.symbols.span fun W G t =>
    ∃ κ' θ, Fresh ρ.Own (3 * L.size + 6) θ ∧ W = ρ.D κ ∩ ρ.D κ' ∪ σ.meet θ ∧ G = .univ ∧ ρ.Small t := by
  induction x with
  | nil =>
    refine Symbols.span_le_span ?_ (word_none_mem_span (ρ.node κ))
    rintro _ _ _ ⟨θ, fresh, rfl, rfl, rfl⟩
    rw [ρ.cl_node] at fresh ⊢
    exact ⟨_, _, ⟨κ, θ, fresh.mono (fun _ e => ⟨none, .inl (ρ.src_cl ▸ e)⟩) (by omega), rfl, rfl, by simp, by simp,
      by simp, fun _ e => ⟨none, none, Multiset.mem_singleton.1 e⟩⟩,
      Finset.union_subset_union_left (Finset.inter_subset_left.trans (ρ.D_subset κ)), by grind⟩
  | cons b y ih => exact add_mem (ih _) (ρ.stepRest_mem _ _)

omit [Fintype Nd] [Fintype Ty] [Fintype Cell] in
/-- The role sums of a subject read only its line. -/
theorem word_mem_supported (κ r n) : F.word (ρ.node κ) r ∈ supported (Table X) (ρ.Line κ n) :=
  sum_mem fun _ _ => X_mem_supported.2 ⟨_, .inl rfl⟩

omit [Fintype Cell] in
/-- A right factor reads only the line of its subject, up to the length of its string (Theorem 23.20(d)). -/
theorem ze_mem_supported (κ x ty) : ρ.ze κ x ty ∈ supported (Table X) (ρ.Line κ x.1.length) := by
  obtain ⟨_ | ⟨b, y⟩, h⟩ := x
  · exact ρ.word_mem_supported κ _ 0
  · exact openRight_mem_supported (fun k _ => ρ.child_mem_line (κ := κ) (st := (⟨y, h⟩, b)) le_rfl k) ty

omit [Fintype Cell] in
/-- A left factor reads only the line of its subject, up to the length of its string (Theorem 23.20(d)). -/
theorem pi_mem_supported (κ x ty) : ρ.pi κ x ty ∈ supported (Table X) (ρ.Line κ x.1.length) := by
  obtain ⟨_ | ⟨b, y⟩, h⟩ := x
  · exact ρ.word_mem_supported κ _ 0
  · exact openLeft_mem_supported (fun k _ => ρ.child_mem_line (κ := κ) (st := (⟨y, h⟩, b)) le_rfl k) (fun k _ =>
      supported_mono (ρ.line_mono κ y.length.le_succ) (ρ.ze_mem_supported κ ⟨y, Nat.le_of_lt h⟩ k.1)) ty

omit [Fintype Cell] in
/-- A message reads only the line of its subject up to the shorter string, and so not the roots under which it is
posted. -/
theorem msg_mem_supported (o) : ρ.msg o ∈ supported (Table X) (ρ.Line o.1 o.2.1.parent.1.length) :=
  ρ.pi_mem_supported _ _ _

/-- The remainder reads only the lines of the subjects (Theorem 23.20(d)). -/
theorem xi_mem_supported (κ x h) : ρ.xi κ x h ∈ supported (Table X) (⋃ κ', ρ.Line κ' m) := by
  have up (κ) {n} (h : n ≤ m) := supported_mono (R := Table X)
    ((ρ.line_mono κ h).trans (Set.subset_iUnion (ρ.Line · m) κ))
  have step (κ st k c) : F.child (ρ.stepNode κ st k) c ∈ ⋃ κ', ρ.Line κ' m :=
    Set.mem_iUnion.2 ⟨κ, ρ.child_mem_line st.child.2 k c⟩
  induction x with
  | nil => exact up κ le_rfl (ρ.word_mem_supported _ _ _)
  | cons b y ih =>
    have ze (ty) := up κ (Nat.le_of_lt h) (ρ.ze_mem_supported κ ⟨y, Nat.le_of_lt h⟩ ty)
    refine add_mem (ih _) (add_mem (sum_mem fun ty _ => mul_mem (Post.foreign_mem_supported (fun o => ?_) _) (ze ty))
      (openRest_mem_supported (fun k _ => step κ _ k) fun k _ => ze k.1))
    refine add_mem (up _ o.2.1.parent.2 (ρ.msg_mem_supported o)) (supported_mono ?_ (F.rootsOpened_mem_supported _))
    rintro _ ⟨h, c, rfl⟩
    exact step o.1 o.2.1 (o.2.2, h) c

end Rename

end Forest

end Pke.IndependentFactors
