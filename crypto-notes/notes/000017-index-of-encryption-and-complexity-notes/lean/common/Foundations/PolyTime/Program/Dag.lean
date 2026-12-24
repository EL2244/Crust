import Mathlib
import Foundations.Program.Closure
import Foundations.PolyTime.Bits.Affine

/-! Uniform families of parity branching programs: their definition, reparametrization, case distinction, and
the programs defined by a recurrence with affine labels. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y ι κ : α → Type} [∀ a, Bits (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
variable {S T : α → ℕ}

/-- A program with a source and further nodes `N`; a label is given by the coefficients of an affine form. -/
structure Dag (X : Type) [Bits X] (N : Type) : Type where
  /-- The rank increases along each edge. -/
  rank : N → ℕ
  /-- The label on the edge from the source to a node. -/
  src : N → Option (Idx X) → F2
  /-- The label on the edge from one node to another. -/
  lab : N → N → Option (Idx X) → F2
  /-- The output node, where `none` stands for the source. -/
  out : Option N

/-- `p` gives the function at each node, and `f` is the function at the output. -/
def Dag.Computes {X : Type} [Bits X] {N : Type} [Fintype N] (D : Dag X N) (p : N → X → F2) (f : X → F2) : Prop :=
  (∀ v x, p v x = affForm (D.src v) (bits x) + ∑ u with D.rank u < D.rank v, p u x * affForm (D.lab u v) (bits x)) ∧
    f = D.out.elim 1 p

/-- Programs that are written in polynomial time and have at most `S a` nodes other than the source. -/
def UProg (e : α → Tree) (f : ∀ a, X a → F2) (S : α → ℕ) : Prop :=
  ∃ (N : α → Type) (_ : ∀ a, Coded (N a)) (_ : ∀ a, Fintype (N a)) (D : ∀ a, Dag (X a) (N a)),
    (Listed e fun a => Idx (X a)) ∧ (PTime e fun a => (D a).rank) ∧ (PTime e fun a => (D a).src) ∧
    (PTime e fun a => (D a).lab) ∧ (PTime e fun a => (D a).out) ∧
    ∀ a, Fintype.card (N a) ≤ S a ∧ ∃ p, (D a).Computes p (f a)

/-! ## Programs bundled with their node type -/

/-- A program whose nodes form some coded finite type. -/
structure Program (X : Type) [Bits X] : Type 1 where
  /-- The nodes other than the source. -/
  N : Type
  [coded : Coded N]
  [fintype : Fintype N]
  /-- The graph with its labels. -/
  dag : Dag X N

attribute [instance] Program.coded Program.fintype

/-- The code of a program, which includes the list of input positions. -/
noncomputable def Program.code {X : Type} [Bits X] [Coded (Idx X)] (P : Program X) : Tree :=
  enc (allOf (Idx X), P.dag.rank, P.dag.src, P.dag.lab, P.dag.out)

/-- The program has at most `S` nodes other than the source and computes `f`. -/
def Program.Good {X : Type} [Bits X] (P : Program X) (f : X → F2) (S : ℕ) : Prop :=
  Fintype.card P.N ≤ S ∧ ∃ p, P.dag.Computes p f

/-- There are programs with the given property whose codes are computed in polynomial time. -/
def Written (e : α → Tree) (G : ∀ a, Program (X a) → Prop) : Prop :=
  ∃ P : ∀ a, Program (X a), (PTree e fun a => (P a).code) ∧ ∀ a, G a (P a)

theorem ptree_code_iff {P : ∀ a, Program (X a)} : (PTree e fun a => (P a).code) ↔
    (Listed e fun a => Idx (X a)) ∧ (PTime e fun a => (P a).dag.rank) ∧ (PTime e fun a => (P a).dag.src) ∧
      (PTime e fun a => (P a).dag.lab) ∧ PTime e fun a => (P a).dag.out :=
  ⟨fun h => ⟨h.fst, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd.fst, h.snd.snd.snd.snd⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => PTree.node h₁ (PTree.node h₂ (PTree.node h₃ (PTree.node h₄ h₅)))⟩

theorem uProg_iff_written {f : ∀ a, X a → F2} : UProg e f S ↔ Written e fun a P => P.Good (f a) (S a) :=
  ⟨fun ⟨N, _, _, D, h₁, h₂, h₃, h₄, h₅, good⟩ =>
    ⟨fun a => ⟨N a, D a⟩, ptree_code_iff.2 ⟨h₁, h₂, h₃, h₄, h₅⟩, good⟩,
  fun ⟨P, code, good⟩ =>
    let ⟨h₁, h₂, h₃, h₄, h₅⟩ := ptree_code_iff.1 code
    ⟨_, _, _, fun a => (P a).dag, h₁, h₂, h₃, h₄, h₅, good⟩⟩

section Written
variable {G G' : ∀ a, Program (X a) → Prop}

theorem Written.imp (h : Written e G) (imp : ∀ a P, G a P → G' a P) : Written e G' :=
  let ⟨P, code, good⟩ := h
  ⟨P, code, fun a => imp a _ (good a)⟩
theorem Written.pull (h : Written e G) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Written e' fun a => G (φ a) :=
  let ⟨P, code, good⟩ := h
  ⟨fun a => P (φ a), code.pull φ hφ, fun a => good (φ a)⟩
theorem Written.branch {c : α → Prop} (hc : PDec e c) (yes : Written (sub e c) fun p => G p.1)
    (no : Written (sub e fun a => ¬c a) fun p => G p.1) : Written e G := by
  classical
  obtain ⟨P, hP, good⟩ := yes
  obtain ⟨Q, hQ, good'⟩ := no
  refine ⟨fun a => if h : c a then P ⟨a, h⟩ else Q ⟨a, h⟩,
    hc.branch (hP.congr fun p => congrArg Program.code (dite_eq_left p.2))
      (hQ.congr fun p => congrArg Program.code (dite_eq_right p.2)), fun a => ?_⟩
  dsimp only
  split
  exacts [good ⟨a, ‹_›⟩, good' ⟨a, ‹_›⟩]
theorem Written.optionCases {G : ∀ a, Option (ι a) → Program (X a) → Prop} {o : ∀ a, Option (ι a)} (ho : PTime e o)
    (hn : Written e fun a => G a none) (hs : Written (ext e ι) fun p => G p.1 (some p.2)) :
    Written e fun a => G a (o a) := by
  obtain ⟨P, hP, good⟩ := hn
  obtain ⟨Q, hQ, good'⟩ := hs
  refine ⟨fun a => (o a).elim (P a) fun i => Q ⟨a, i⟩,
    PTime.optionCases (f := fun a o => (Option.elim o (P a) fun i => Q ⟨a, i⟩).code) ho hP hQ, fun a => ?_⟩
  dsimp only
  cases o a with
  | none => exact good a
  | some i => exact good' ⟨a, i⟩
theorem Written.sumCases {G : ∀ a, ι a ⊕ κ a → Program (X a) → Prop} {s : ∀ a, ι a ⊕ κ a} (hs : PTime e s)
    (hl : Written (ext e ι) fun p => G p.1 (.inl p.2)) (hr : Written (ext e κ) fun p => G p.1 (.inr p.2)) :
    Written e fun a => G a (s a) := by
  obtain ⟨P, hP, good⟩ := hl
  obtain ⟨Q, hQ, good'⟩ := hr
  let R (a : α) (s : ι a ⊕ κ a) : Program (X a) := s.elim (fun i => P ⟨a, i⟩) fun k => Q ⟨a, k⟩
  refine ⟨fun a => R a (s a), PTime.sumCases (f := fun a s => (R a s).code) hs hP hQ, fun a => ?_⟩
  dsimp only
  cases s a with
  | inl i => exact good ⟨a, i⟩
  | inr k => exact good' ⟨a, k⟩
/-- Families whose index type is an option type or a sum type. -/
theorem Written.option {G : ∀ a, Option (ι a) → Program (X a) → Prop} (hn : Written e fun a => G a none)
    (hs : Written (ext e ι) fun p => G p.1 (some p.2)) : Written (ext e fun a => Option (ι a)) fun p => G p.1 p.2 :=
  .optionCases (G := fun p : Σ a, Option (ι a) => G p.1) .var (hn.pull _ ptree_ext)
    (hs.pull (fun p : Σ p : Σ a, Option (ι a), ι p.1 => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map _))
theorem Written.sum {G : ∀ a, ι a ⊕ κ a → Program (X a) → Prop} (hl : Written (ext e ι) fun p => G p.1 (.inl p.2))
    (hr : Written (ext e κ) fun p => G p.1 (.inr p.2)) : Written (ext e fun a => ι a ⊕ κ a) fun p => G p.1 p.2 :=
  .sumCases (G := fun p : Σ a, ι a ⊕ κ a => G p.1) .var
    (hl.pull (fun p : Σ p : Σ a, ι a ⊕ κ a, ι p.1 => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map _))
    (hr.pull (fun p : Σ p : Σ a, ι a ⊕ κ a, κ p.1 => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map _))
end Written

/-! ## Recurrences whose labels are affine -/

/-- Programs defined by a recurrence along a rank; the output may be any node or the source. -/
theorem Written.of_rank [∀ a, Fintype (ι a)] {rk : ∀ a, ι a → ℕ} {p src : ∀ a, ι a → X a → F2}
    {A : ∀ a, ι a → ι a → X a → F2} {o : ∀ a, Option (ι a)} (hX : Listed e fun a => Idx (X a)) (hrk : PTime e rk)
    (hsrc : UAffine (ext e ι) fun q => src q.1 q.2)
    (hA : UAffine (ext e fun a => ι a × ι a) fun q => A q.1 q.2.1 q.2.2) (ho : PTime e o)
    (eq : ∀ a v x, p a v x = src a v x + ∑ u with rk a u < rk a v, p a u x * A a u v x) :
    Written e fun a P => P.Good ((o a).elim 1 (p a)) (Fintype.card (ι a)) ∧ P.dag.out.isSome = (o a).isSome := by
  have hι := hrk.listed
  obtain ⟨c, hc, eqc⟩ := hsrc.exists_table hι
  obtain ⟨d, hd, eqd⟩ := hA.exists_table (f := fun a q => A a q.1 q.2) (hι.prod hι)
  refine ⟨fun a => ⟨ι a, rk a, c a, fun u v => d a (u, v), o a⟩, ptree_code_iff.2 ⟨hX, hrk, hc, by ptime, ho⟩,
    fun a => ⟨⟨le_rfl, p a, fun v x => ?_, rfl⟩, rfl⟩⟩
  rw [eq, eqc]
  exact congrArg _ (Finset.sum_congr rfl fun u _ => by rw [eqd a (u, v)])

/-! ## Programs with an output other than the source -/

/-- Programs that have a node as their output. -/
def UNode (e : α → Tree) (f : ∀ a, X a → F2) (S : α → ℕ) : Prop :=
  Written e fun a P => P.Good (f a) (S a) ∧ P.dag.out.isSome

variable {f g : ∀ a, X a → F2}

theorem UNode.uProg (h : UNode e f S) : UProg e f S := uProg_iff_written.2 (h.imp fun _ _ => And.left)

/-- A decided predicate separates two cases: where it holds, the output of the program is a node; where it
fails, the function computed is the constant 1. -/
theorem UProg.exists_uNode (h : UProg e f S) :
    ∃ c : α → Prop, PDec e c ∧ (∀ a, ¬c a → f a = 1) ∧ UNode (sub e c) (fun p => f p.1) fun p => S p.1 := by
  obtain ⟨P, code, good⟩ := uProg_iff_written.1 h
  refine ⟨fun a => (P a).dag.out ≠ none, .ne (ptree_code_iff.1 code).2.2.2.2 .none, fun a out => ?_,
    fun p => P p.1, code.pull _ ptree_sub, fun p => ⟨good p.1, Option.isSome_iff_ne_none.2 p.2⟩⟩
  obtain ⟨-, p, -, eq⟩ := good a
  rw [eq, not_not.1 out, Option.elim_none]

section
variable [∀ a, Fintype (ι a)] {rk : ∀ a, ι a → ℕ} {p src : ∀ a, ι a → X a → F2} {A : ∀ a, ι a → ι a → X a → F2}
  {v : ∀ a, ι a}
theorem UNode.of_rank (hrk : PTime e rk) (hsrc : UAffine (ext e ι) fun q => src q.1 q.2)
    (hA : UAffine (ext e fun a => ι a × ι a) fun q => A q.1 q.2.1 q.2.2) (hv : PTime e v)
    (eq : ∀ a v x, p a v x = src a v x + ∑ u with rk a u < rk a v, p a u x * A a u v x) :
    UNode e (fun a => p a (v a)) fun a => Fintype.card (ι a) :=
  Written.of_rank (hsrc.listed.pull (fun a => ⟨a, v a⟩) hv.ptree_ext) hrk hsrc hA hv.some eq
/-- Programs for all nodes simultaneously. -/
theorem UNode.of_rank_ext (hrk : PTime e rk) (hsrc : UAffine (ext e ι) fun q => src q.1 q.2)
    (hA : UAffine (ext e fun a => ι a × ι a) fun q => A q.1 q.2.1 q.2.2)
    (eq : ∀ a v x, p a v x = src a v x + ∑ u with rk a u < rk a v, p a u x * A a u v x) :
    UNode (ext e ι) (fun q => p q.1 q.2) fun q => Fintype.card (ι q.1) :=
  .of_rank (ι := fun q : Σ a, ι a => ι q.1) (p := fun q => p q.1) hrk.weaken
    (hsrc.pull (fun q : Σ q : Σ a, ι a, ι q.1 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map _))
    (hA.pull (fun q : Σ q : Σ a, ι a, ι q.1 × ι q.1 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map fun a => ι a × ι a))
    .var fun q => eq q.1
theorem UProg.of_rank (hrk : PTime e rk) (hsrc : UAffine (ext e ι) fun q => src q.1 q.2)
    (hA : UAffine (ext e fun a => ι a × ι a) fun q => A q.1 q.2.1 q.2.2) (hv : PTime e v)
    (eq : ∀ a v x, p a v x = src a v x + ∑ u with rk a u < rk a v, p a u x * A a u v x) :
    UProg e (fun a => p a (v a)) fun a => Fintype.card (ι a) := (UNode.of_rank hrk hsrc hA hv eq).uProg
end

theorem UAffine.uNode (h : UAffine e f) : UNode e f fun _ => 1 :=
  have hX := h.listed
  have r : UNode e f fun _ => Fintype.card Unit :=
    UNode.of_rank (ι := fun _ => Unit) (rk := fun _ _ => 0) (p := fun a _ => f a) (src := fun a _ => f a)
      (A := fun _ _ _ _ => 0) (v := fun _ => ()) (.const _) (by ptime) (by ptime) (.const _) (by simp)
  (Fintype.card_unique (α := Unit)) ▸ r

/-! ## Elementary rules -/

theorem UProg.mono (h : UProg e f S) (le : ∀ a, S a ≤ T a) : UProg e f T :=
  uProg_iff_written.2 ((uProg_iff_written.1 h).imp fun a _ good => ⟨good.1.trans (le a), good.2⟩)
theorem UProg.congr (h : UProg e f S) (eq : ∀ a x, g a x = f a x) : UProg e g S :=
  (funext fun a => funext (eq a) : g = f) ▸ h
theorem UProg.hasProg (h : UProg e f S) (a : α) : HasProg (f a) (S a) := by
  obtain ⟨N, _, _, D, -, -, -, -, -, good⟩ := h
  obtain ⟨le, p, eq, out⟩ := good a
  rw [out]
  cases (D a).out with
  | none => exact HasProg.one
  | some v =>
    have label (c) : IsAffine fun x : X a => affForm c (bits x) := IsProj.id.bits.isAffine.affForm c
    exact (HasProg.of_rank (D a).rank (fun _ => label _) (fun _ _ => label _) eq v).mono le
theorem UProg.listed (h : UProg e f S) : Listed e fun a => Idx (X a) :=
  let ⟨_, _, _, _, hX, _⟩ := h
  hX
theorem UProg.pull (h : UProg e f S) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UProg e' (fun a => f (φ a)) fun a => S (φ a) := uProg_iff_written.2 ((uProg_iff_written.1 h).pull φ hφ)
/-- The size bound can be replaced by one that is no larger and is computed in polynomial time. -/
theorem UProg.exists_ptime_size (h : UProg e f S) : ∃ T, PTime e T ∧ (∀ a, T a ≤ S a) ∧ UProg e f T :=
  let ⟨N, _, _, D, hX, hrk, hsrc, hlab, hout, good⟩ := h
  ⟨fun a => Fintype.card (N a), .fintypeCard hrk.listed, fun a => (good a).1,
    N, _, _, D, hX, hrk, hsrc, hlab, hout, fun a => ⟨le_rfl, (good a).2⟩⟩

/-- Case distinction according to a decided predicate on the parameters. -/
theorem UProg.branch {c : α → Prop} (hc : PDec e c) (yes : UProg (sub e c) (fun p => f p.1) fun p => S p.1)
    (no : UProg (sub e fun a => ¬c a) (fun p => f p.1) fun p => S p.1) : UProg e f S :=
  uProg_iff_written.2 (.branch hc (uProg_iff_written.1 yes) (uProg_iff_written.1 no))
theorem UProg.optionCases {o : ∀ a, Option (ι a)} {f : ∀ a, Option (ι a) → X a → F2} (ho : PTime e o)
    (hn : UProg e (fun a => f a none) S) (hs : UProg (ext e ι) (fun p => f p.1 (some p.2)) fun p => S p.1) :
    UProg e (fun a => f a (o a)) S :=
  uProg_iff_written.2 (.optionCases (G := fun a o P => P.Good (f a o) (S a)) ho (uProg_iff_written.1 hn)
    (uProg_iff_written.1 hs))
theorem UProg.sumCases {s : ∀ a, ι a ⊕ κ a} {f : ∀ a, ι a ⊕ κ a → X a → F2} (hs : PTime e s)
    (hl : UProg (ext e ι) (fun p => f p.1 (.inl p.2)) fun p => S p.1)
    (hr : UProg (ext e κ) (fun p => f p.1 (.inr p.2)) fun p => S p.1) : UProg e (fun a => f a (s a)) S :=
  uProg_iff_written.2 (.sumCases (G := fun a s P => P.Good (f a s) (S a)) hs (uProg_iff_written.1 hl)
    (uProg_iff_written.1 hr))

/-- Families whose index type is an option type or a sum type. -/
theorem UProg.ext_option {f : ∀ a, Option (ι a) → X a → F2} {S : ∀ a, Option (ι a) → ℕ}
    (hn : UProg e (fun a => f a none) fun a => S a none)
    (hs : UProg (ext e ι) (fun p => f p.1 (some p.2)) fun p => S p.1 (some p.2)) :
    UProg (ext e fun a => Option (ι a)) (fun p => f p.1 p.2) fun p => S p.1 p.2 :=
  uProg_iff_written.2 (.option (G := fun a o P => P.Good (f a o) (S a o)) (uProg_iff_written.1 hn)
    (uProg_iff_written.1 hs))
theorem UProg.ext_sum {f : ∀ a, ι a ⊕ κ a → X a → F2} {S : ∀ a, ι a ⊕ κ a → ℕ}
    (hl : UProg (ext e ι) (fun p => f p.1 (.inl p.2)) fun p => S p.1 (.inl p.2))
    (hr : UProg (ext e κ) (fun p => f p.1 (.inr p.2)) fun p => S p.1 (.inr p.2)) :
    UProg (ext e fun a => ι a ⊕ κ a) (fun p => f p.1 p.2) fun p => S p.1 p.2 :=
  uProg_iff_written.2 (.sum (G := fun a s P => P.Good (f a s) (S a s)) (uProg_iff_written.1 hl)
    (uProg_iff_written.1 hr))

theorem UProg.one (hX : Listed e fun a => Idx (X a)) : UProg e (fun a (_ : X a) => 1) S :=
  ⟨fun _ => Empty, inferInstance, inferInstance, fun _ => ⟨nofun, nofun, nofun, none⟩, hX,
    .lam (.const _) (PTree.congr .self nofun), .lam (.const _) (PTree.congr .self nofun),
    .lam (.const _) (PTree.congr .self nofun), .none, fun _ => ⟨(Fintype.card_eq_zero.trans_le (Nat.zero_le _)), nofun, nofun, rfl⟩⟩
theorem UAffine.uProg (h : UAffine e f) : UProg e f fun _ => 1 := h.uNode.uProg

theorem UProg.comp_affine {g : ∀ a, Y a → F2} {f : ∀ a, X a → Y a} (hg : UProg e g S) (hf : UAffine e f)
    (hX : Listed e fun a => Idx (X a)) : UProg e (fun a x => g a (f a x)) S := by
  obtain ⟨N, _, _, D, -, hrk, hsrc, hlab, hout, good⟩ := hg
  choose le p eq out using good
  refine uProg_iff_written.2 ((Written.of_rank (p := fun a v x => p a v (f a x))
    (src := fun a v x => affForm ((D a).src v) (bits (f a x)))
    (A := fun a u v x => affForm ((D a).lab u v) (bits (f a x))) hX hrk (by ptime) (by ptime) hout
    fun a v x => eq a v _).imp fun a P good => ⟨good.1.1.trans (le a), ?_⟩)
  convert good.1.2 using 3
  rw [out]
  cases (D a).out <;> rfl

end Pke.Unif
