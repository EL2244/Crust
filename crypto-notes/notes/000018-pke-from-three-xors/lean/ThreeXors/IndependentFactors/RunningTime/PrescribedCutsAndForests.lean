import ThreeXors.Compression.RunningTime.GridsAndAtoms
import ThreeXors.IndependentFactors.QuadraticGenerator.ReplacingShortTerms
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.OpeningAtManyNames

/-! # Computing the windows of forests and renamings

`UCutLaw` says that a generator family (Definition 21.33) is computable in polynomial time. The short term in each of
its windows need not be supplied, since a search finds one (`UCutWindows.exists_terms`). From such a family and the
names of the vertices we compute the windows along a path in a forest (Definition 23.6) and the sets of a renaming
(Definition 23.16). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X Src Ty Cmp : α → Type} {C : α → Codes}
  [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (Src a)] [∀ a, Coded (Ty a)] [∀ a, Coded (Cmp a)] [∀ a, Finite (Ty a)]
  [∀ a, Finite (Cmp a)] {σ : ∀ a, System (Nd a) (C a) (X a)}

/-! ## Bit strings and generator families -/
section Word
variable {m : α → ℕ} {st : ∀ a, Step (m a)}

/-- The string at which a step of a renaming begins. -/
@[ptime] theorem ptime_parent (h : PTime e st) : PTime e fun a => (st a).parent := h.fst

/-- The string, longer by one bit, at which it ends. -/
@[ptime] theorem ptime_child (h : PTime e st) : PTime e fun a => (st a).child := h.snd.cons h.fst.subtypeVal
@[ptime] theorem ptime_phase {n : α → ℕ} (h : PTime e n) : PTime e fun a => phase (n a) :=
  PTime.congr (f := fun a => if n a = 0 then none else some (decide ((n a - 1) % 2 = 1))) (by ptime) fun a => by
    cases n a <;> simp [phase, Nat.mod_two_of_bodd]
omit [∀ a, Finite (Nd a)] in
@[ptime] theorem pdec_ofCode {c : ∀ a, (C a).Region} {l : ∀ a, Lit (Nd a) (C a)} (hc : PTime e c) (hl : PTime e l) :
    PDec e fun a => OfCode (c a) (l a) := by
  unfold OfCode
  ptime
end Word

/-- A generator family is computable in polynomial time, apart from the short terms in its windows. Its types and
components can be listed, its term width is a constant, and its pools, literals `cell` and windows are computable. -/
structure UCutWindows (e : α → Unif.Tree) (L : ∀ a, CutLaw (σ a) (Src a) (Ty a) (Cmp a)) : Prop where
  sys : USystem e σ
  ty : Unif.Listed e Ty
  cmp : Unif.Listed e Cmp
  size : ∃ k, ∀ a, (L a).size = k
  own : PDec (ext e fun a => Src a × Lit (Nd a) (C a)) fun q => (L q.1).own q.2.1 q.2.2
  cell : PTime (ext e fun a => Src a × Ty a) fun q => (L q.1).cell q.2.1 q.2.2
  win : PTime (ext e fun a => Src a × ((C a).Area → (C a).Chunk) × Finset (X a) × Role (Ty a) × Cmp a) fun q =>
    (L q.1).win q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-- A generator family is computable in polynomial time, including the short term in each window that the condition
(Gen-large) provides. -/
structure UCutLaw (e : α → Unif.Tree) (L : ∀ a, CutLaw (σ a) (Src a) (Ty a) (Cmp a)) : Prop
    extends UCutWindows e L where
  term : PTime (ext e fun a => Src a × ((C a).Area → (C a).Chunk) × Finset (X a) × Role (Ty a) × Cmp a) fun q =>
    (L q.1).term q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

variable {L : ∀ a, CutLaw (σ a) (Src a) (Ty a) (Cmp a)} {so : ∀ a, Src a} {ty : ∀ a, Ty a}
  {l : ∀ a, Lit (Nd a) (C a)} {n : ∀ a, (C a).Area → (C a).Chunk} {S : ∀ a, Finset (X a)}
  {c : ∀ a, Role (Ty a) × Cmp a}

namespace UCutWindows
variable (h : UCutWindows e L)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UCutWindows e' fun a => L (φ a) :=
  ⟨h.sys.pull φ hφ, h.ty.pull φ hφ, h.cmp.pull φ hφ, h.size.imp fun _ eq a => eq (φ a), h.own.pull _ (hφ.ext_map _),
    h.cell.pull _ (hφ.ext_map _), h.win.pull _ (hφ.ext_map _)⟩

@[ptime] theorem size_of : PTime e fun a => (L a).size := h.size.elim fun k eq => (PTime.const k).congr eq
@[ptime] theorem own_of (hso : PTime e so) (hl : PTime e l) : PDec e fun a => (L a).own (so a) (l a) :=
  h.own.pull (fun a => ⟨a, so a, l a⟩) (hso.pair hl).ptree_ext
@[ptime] theorem cell_of (hso : PTime e so) (hty : PTime e ty) : PTime e fun a => (L a).cell (so a) (ty a) :=
  h.cell.pull (fun a => ⟨a, so a, ty a⟩) (hso.pair hty).ptree_ext
@[ptime] theorem win_of (hso : PTime e so) (hn : PTime e n) (hS : PTime e S) (hc : PTime e c) :
    PTime e fun a => (L a).win (so a) (n a) (S a) (c a) :=
  h.win.pull (fun a => ⟨a, so a, n a, S a, c a⟩) (hso.pair (hn.pair (hS.pair hc))).ptree_ext

/-- The term made of the literal `cell` of a type and a few nodes. -/
@[ptime] theorem co {m : ∀ a, Nodes (Nd a) (L a).size} (hso : PTime e so) (hty : PTime e ty) (hm : PTime e m) :
    PTime e fun a => (L a).coreTerm (so a) (ty a) (m a) := by
  unfold CutLaw.coreTerm
  ptime

/-- The small sets of nodes can be listed, because the term width is a constant. -/
@[ptime] theorem nodes : Unif.Listed e fun a => Nodes (Nd a) (L a).size :=
  let ⟨k, eq⟩ := h.size
  (((UFew.univ h.sys.nodes).finsets_const k).congr fun a _ => by simp [eq]).listed

/-- So can the components of the left factors of a renaming. -/
@[ptime] theorem comp : Unif.Listed e fun a => CutLaw.Renaming.Comp (L a) := h.ty.prod (h.nodes.prod h.nodes)

/-- The short terms can be chosen in polynomial time: try all terms of constant width until one lies in the window. -/
theorem exists_terms : ∃ T : ∀ a, (L a).Terms, UCutLaw e fun a => (L a).withTerms (T a) := by
  obtain ⟨k, eq⟩ := h.size
  let Q (a) := Src a × ((C a).Area → (C a).Chunk) × Finset (X a) × Role (Ty a) × Cmp a
  have h' := h.pull _ (ptree_ext (e := e) (ι := Q))
  have := h'.sys
  obtain ⟨t, ht, good⟩ := ((few_fresh (own := fun q : Σ a, Q a => (L q.1).own q.2.1) h'.sys.lit (by ptime) h'.size_of
    fun q => (eq q.1).le).filter
    (Q := fun (q : Σ a, Q a) t => (σ q.1).meet t ⊆ (L q.1).win q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (by ptime [USystem.meet])).exists_ptime fun q =>
      ⟨_, (L q.1).term_fresh _ q.2.2.1 q.2.2.2.1 q.2.2.2.2, (L q.1).term_subset ..⟩
  exact ⟨fun a => ⟨fun so n S c => t ⟨a, so, n, S, c⟩, fun so n S c => (good ⟨a, so, n, S, c⟩).1,
    fun so n S c => (good ⟨a, so, n, S, c⟩).2⟩, ⟨h.sys, h.ty, h.cmp, ⟨k, eq⟩, h.own, h.cell, h.win⟩, ht⟩

end UCutWindows

namespace UCutLaw
variable (h : UCutLaw e L)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UCutLaw e' fun a => L (φ a) :=
  ⟨h.toUCutWindows.pull φ hφ, h.term.pull _ (hφ.ext_map _)⟩

attribute [ptime] toUCutWindows

@[ptime] theorem term_of (hso : PTime e so) (hn : PTime e n) (hS : PTime e S) (hc : PTime e c) :
    PTime e fun a => (L a).term (so a) (n a) (S a) (c a) :=
  h.term.pull (fun a => ⟨a, so a, n a, S a, c a⟩) (hso.pair (hn.pair (hS.pair hc))).ptree_ext

end UCutLaw

/-! ## Trees and forests -/

/-- The union of the windows along a path, written without recursion. -/
theorem _root_.Pke.IndependentFactors.QTree.ta_eq_biUnion {X Pr Co : Type} [DecidableEq X] (T : QTree X Pr Co)
    (β : List Co) : T.ta β = (range β.length).biUnion fun i => β[i]?.elim ∅ (T.win (β.take i)) := by
  induction β using List.reverseRecOn with
  | nil => simp
  | append_singleton β γ ih =>
    rw [QTree.ta_append_singleton, ih, List.length_append, List.length_singleton, range_add_one, biUnion_insert,
      union_comm]
    congr 1
    · simp
    · exact biUnion_congr rfl fun i hi => by
        have := mem_range.1 hi
        rw [List.getElem?_append_left this, List.take_append_of_le_length this.le]

omit [∀ a, Fintype (X a)] in
/-- The union of the windows along a path is computable if the window of each step is. -/
theorem ptime_ta {Pr Co : α → Type} [∀ a, Coded (Co a)] {T : ∀ a, QTree (X a) (Pr a) (Co a)} {β : ∀ a, List (Co a)}
    (hT : PTime (ext e fun a => List (Co a) × Co a) fun q => (T q.1).win q.2.1 q.2.2) (hβ : PTime e β) :
    PTime e fun a => (T a).ta (β a) := by
  simp only [QTree.ta_eq_biUnion]
  ptime

section Forest
variable {Rt Rc : α → Type} [∀ a, Coded (Rc a)]

/-- The data of the tree under the root `r` are computable in polynomial time: the class and prescribed cut of the root,
the names of the vertices, and the sources and codes of the classes. The window of the root is left out, because it may
be defined from earlier trees. -/
structure UForestAt (e : α → Unif.Tree) (F : ∀ a, Forest (L a) (Rt a) (Rc a)) (r : ∀ a, Rt a) : Prop where
  law : UCutWindows e L
  cls : PTime e fun a => (F a).cls (r a)
  rootCut : PTime e fun a => (F a).rootCut (r a)
  name : PTime (ext e fun a => List (Role (Ty a) × Cmp a)) fun q => (F q.1).name (r q.1, q.2)
  src : PTime (ext e fun a => NodeClass (Rc a) (Ty a)) fun q => (F q.1).src q.2
  code : PTime (ext e fun a => NodeClass (Rc a) (Ty a)) fun q => (F q.1).code q.2

namespace UForestAt
variable {F : ∀ a, Forest (L a) (Rt a) (Rc a)} {r : ∀ a, Rt a} (h : UForestAt e F r)
  {β : ∀ a, List (Role (Ty a) × Cmp a)}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UForestAt e' (fun a => F (φ a)) fun a => r (φ a) :=
  ⟨h.law.pull φ hφ, h.cls.pull φ hφ, h.rootCut.pull φ hφ, h.name.pull _ (hφ.ext_map _), h.src.pull _ (hφ.ext_map _),
    h.code.pull _ (hφ.ext_map _)⟩

theorem name_of (hβ : PTime e β) : PTime e fun a => (F a).name (r a, β a) :=
  h.name.pull (fun a => ⟨a, β a⟩) hβ.ptree_ext

/-- The class of a vertex. -/
theorem cl (hβ : PTime e β) : PTime e fun a => (F a).cl (r a, β a) := h.cls.pair (hβ.map PTime.var.fst)

/-- The cut at which a vertex is opened: the prescribed one, or else the set of its name. -/
theorem cut (hβ : PTime e β) : PTime e fun a => (F a).cut (r a, β a) :=
  (PTime.ite (.eq hβ .nil) h.rootCut .none).optionGetD
    (h.law.sys.coded (.const _) (.subst (f := fun a => (F a).code) h.code (h.cl hβ)) (h.name_of hβ))

/-- The window that one step from a vertex adds. -/
theorem treeWin (hβ : PTime e β) (hc : PTime e c) : PTime e fun a => ((F a).tree (r a)).win (β a) (c a) :=
  h.law.win_of (.subst (f := fun a => (F a).src) h.src (h.cl hβ)) (h.name_of hβ) (h.cut hβ) hc

/-- The union of the windows added along a path. -/
theorem ta (hβ : PTime e β) : PTime e fun a => ((F a).tree (r a)).ta (β a) :=
  ptime_ta ((h.pull _ ptree_ext).treeWin PTime.var.fst PTime.var.snd) hβ
end UForestAt
end Forest

/-! ## Renamings -/

section Renaming
variable {Cell : α → Type} {m : α → ℕ}

/-- The data of a renaming at the subject `κ` are computable in polynomial time: the source and code of each phase, and
the name at each string. -/
structure URenamingAt (e : α → Unif.Tree) (ρ : ∀ a, (L a).Renaming (Cell a) (m a)) (κ : ∀ a, Cell a) : Prop where
  law : UCutWindows e L
  src : PTime e fun a => (ρ a).src
  code : PTime e fun a => (ρ a).code
  name : PTime (ext e fun a => Word (m a)) fun q => (ρ q.1).name (κ q.1) q.2

variable {ρ : ∀ a, (L a).Renaming (Cell a) (m a)}

/-- The pool of a renaming is decidable. -/
theorem UCutWindows.renamingOwn (h : UCutWindows e L) (src : PTime e fun a => (ρ a).src)
    (code : PTime e fun a => (ρ a).code) (hl : PTime e l) : PDec e fun a => (ρ a).Own (l a) := by
  unfold CutLaw.Renaming.Own
  ptime

namespace URenamingAt
variable {κ : ∀ a, Cell a} (h : URenamingAt e ρ κ) {x : ∀ a, Word (m a)} (hx : PTime e x)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : URenamingAt e' (fun a => ρ (φ a)) fun a => κ (φ a) :=
  ⟨h.law.pull φ hφ, h.src.pull φ hφ, h.code.pull φ hφ, h.name.pull _ (hφ.ext_map _)⟩

include hx

/-- The cut of a renaming at a string. -/
theorem cut : PTime e fun a => (ρ a).cut (κ a) (x a) :=
  h.law.sys.coded (.const _) (h.code.app _ _ (ptime_phase hx.subtypeVal.length))
    (h.name.pull (fun a => ⟨a, x a⟩) hx.ptree_ext)

/-- What a renaming adds to the window of a right factor at a string. -/
theorem right {N : ∀ a, Nodes (Nd a) (L a).size} (hty : PTime e ty) (hN : PTime e N) :
    PTime e fun a => (ρ a).right (κ a) (x a) (ty a) (N a) :=
  (h.law.sys.meet (h.law.co (h.src.app _ _ (ptime_phase hx.subtypeVal.length)) hty hN)).inter (h.cut hx)

/-- What it adds to the window of a left factor. This reads only the string and its predecessor, so there is no
recursion along the string. -/
theorem left {k : ∀ a, CutLaw.Renaming.Comp (L a)} (hty : PTime e ty) (hk : PTime e k) :
    PTime e fun a => (ρ a).left (κ a) (x a) (ty a) (k a) := by
  have points := h.law.sys.points
  have earlier := PTime.ite (.eq hx.subtypeVal .nil) (.univ points)
    (h.right (x := fun a => ⟨(x a).1.tail, List.length_tail.trans_le ((Nat.sub_le ..).trans (x a).2)⟩)
      hx.subtypeVal.tail hk.fst hk.snd.fst)
  refine .inter (earlier.congr fun a => ?_) ((h.law.sys.meet
    (h.law.co (h.src.app _ _ (ptime_phase hx.subtypeVal.length)) hty hk.snd.snd)).inter (.compl points (h.cut hx)))
  obtain ⟨_ | _, _⟩ := x a <;> simp

end URenamingAt
end Renaming

end Pke.IndependentFactors.Time
