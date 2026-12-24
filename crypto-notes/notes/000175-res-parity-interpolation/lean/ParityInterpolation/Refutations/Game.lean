import ParityInterpolation.Definitions
import ParityInterpolation.Refutations.Equations

/-!
# The game of a refutation (Sections 2 and 5.3)

A referee walks backward from the empty clause. A position records the current line and how it is false. Alice and Bob announce
their shares of one parity, which tells which premise is false, and whoever owns the clause at the end has lost. A player
who has a solution wins by telling the truth, and then there is only one way for each line to be false.
-/

noncomputable section

namespace ParityInterpolation

open Finset Complexity ProofSystems
open Classical

/-- The input of interpolation. Here the clauses of `A` and `B` may themselves be linear. -/
structure Dispute where
  (A B lines : List (LinearClause ℕ))
  x : List Bool

instance : Coded Dispute :=
  .comap (fun D => (D.A, D.B, D.lines, D.x)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- The place `k` of a line, the common value `w`, and Alice's answer if she has given it. -/
abbrev Position := ℕ × List Bool × Option Bool

namespace Dispute

variable (D : Dispute)

/-- `A` and `B` share only the variables of `x`, and the lines refute them. -/
structure Valid : Prop where
  shared : ∀ v ∈ variablesOf D.A, v ∈ variablesOf D.B → v < D.x.length
  refutation : ParityResolution.Refutation (D.A ++ D.B) D.lines

/-- The assignment gives the shared variables the values `x`. -/
def Extends (a : ℕ → Bool) : Prop := ∀ v < D.x.length, a v = D.x.getD v false

/-- Player `b` has a solution. -/
def Honest (b : Bool) : Prop := ∃ a, D.Extends a ∧ ∀ C ∈ if b then D.A else D.B, LinearClause.Holds C a

/-! ## A line is false when two strings are equal -/

/-- Alice's assignment to the variables of `A`, with Bob's to all others. -/
def joint (y z : ℕ → Bool) (v : ℕ) : Bool := if v ∈ variablesOf D.A then y v else z v

/-- The variables of a form that belong to player `b`. -/
def part (b : Bool) (h : List ℕ) : List ℕ := h.filter fun v => decide (v ∈ variablesOf D.A) = b

/-- A player's share of an equation, so arranged that the equation is false when the two shares are equal. The paper's `f_C(y)`
is `C.map (D.share true y)`, and its `g_C(z)` is `C.map (D.share false z)`. -/
def share (b : Bool) (a : ℕ → Bool) (e : LinearEquation ℕ) : Bool := parity a (D.part b e.1) ^^ (!b && !e.2)

/-- Some assignment of player `b` has the shares `w` of the equations `C`. -/
def Possible (b : Bool) (C : LinearClause ℕ) (w : List Bool) : Prop := ∃ a, D.Extends a ∧ C.map (D.share b a) = w

theorem parity_joint (y z : ℕ → Bool) (h : List ℕ) :
    parity (D.joint y z) h = (parity y (D.part true h) ^^ parity z (D.part false h)) := by
  induction h with
  | nil => rfl
  | cons v h ih =>
    rw [parity, ih]
    by_cases alice : v ∈ variablesOf D.A <;> simp [part, joint, parity, alice, Bool.xor_left_comm (z v)]

theorem not_holds_joint {y z : ℕ → Bool} {C : LinearClause ℕ} :
    ¬C.Holds (D.joint y z) ↔ C.map (D.share true y) = C.map (D.share false z) := by
  rw [not_holds_iff, List.map_inj_left]
  refine forall₂_congr fun e _ => ?_
  rw [parity_joint, share, share]
  cases parity y _ <;> cases parity z _ <;> cases e.2 <;> decide

/-! ## The rules -/

/-- The line in place `k`. Premises have higher places than their conclusion. -/
def line (k : ℕ) : LinearClause ℕ := D.lines.getD k []

/-- An earlier line that is false wherever the line `k` is false and the form `h` has the value `b`. -/
def premise (k : ℕ) (h : List ℕ) (b : Bool) : Option ℕ :=
  (List.range D.lines.length).find? fun k' => k < k' ∧ Leads (D.line k) h b (D.line k')

/-- The parity for which the referee asks at the line `k`. -/
def question (k : ℕ) : LinearEquation ℕ :=
  ((([] :: D.lines.flatMap (·.map Prod.fst)).find? fun h => ∀ b, (D.premise k h b).isSome).getD [], true)

/-- The line to which the referee moves if the shares add up to `b`. -/
def next (k : ℕ) (b : Bool) : ℕ := (D.premise k (D.question k).1 b).getD 0

/-- The answer `i` if it is consistent with `w`, and otherwise the other one. -/
def answer (b : Bool) (k : ℕ) (w : List Bool) (i : Bool) : Bool :=
  if D.Possible b (D.question k :: D.line k) (i :: w) then i else !i

/-- The position after the answers `i` and `j`. The new common value is read off from what Alice has said. -/
def after (k : ℕ) (w : List Bool) (i j : Bool) : Position :=
  (D.next k (i ^^ j), (D.line (D.next k (i ^^ j))).map fun e =>
    D.Possible true (e :: D.question k :: D.line k) (true :: i :: w), none)

/-- The moves. At an axiom its owner has lost. At any other line Alice answers the referee's question, and then Bob does. -/
def node : Position → Node Position
  | (k, w, none) =>
    if D.line k ∈ D.A then .terminal false
    else if D.line k ∈ D.B then .terminal true
    else .move true (k, w, some (D.answer true k w false)) (k, w, some (D.answer true k w true))
  | (k, w, some i) => .move false (D.after k w i (D.answer false k w false)) (D.after k w i (D.answer false k w true))

/-- The line `k` has premises. -/
structure Derived (k : ℕ) : Prop where
  lt : k < D.lines.length
  notA : D.line k ∉ D.A
  notB : D.line k ∉ D.B

/-- Each player has an assignment that is consistent with what `p` records. -/
structure IsPosition (p : Position) : Prop where
  lt : p.1 < D.lines.length
  possible : ∀ b, D.Possible b (D.line p.1) p.2.1
  answered : ∀ i ∈ p.2.2, D.Derived p.1 ∧ D.Possible true (D.question p.1 :: D.line p.1) (i :: p.2.1)

variable {D} {k : ℕ} {w : List Bool} {b i j : Bool} {a y z : ℕ → Bool} {p q : Position}

theorem Valid.exists_premises (h : D.Valid) (derived : D.Derived k) : ∃ k₁ k₂, (k < k₁ ∧ k₁ < D.lines.length) ∧
    (k < k₂ ∧ k₂ < D.lines.length) ∧ ∀ a, (D.line k₁).Holds a → (D.line k₂).Holds a → (D.line k).Holds a := by
  have suffix (k : ℕ) : Derivation (ParityResolution.Infers (D.A ++ D.B)) (D.lines.drop k) := by
    induction k with
    | zero => exact h.refutation.1
    | succ k ih =>
      rw [← List.tail_drop]
      generalize D.lines.drop k = rest at ih
      obtain _ | ⟨earlier⟩ := ih
      exacts [.nil, earlier]
  have earlier {P} (hP : P ∈ D.lines.drop (k + 1)) : ∃ k', (k < k' ∧ k' < D.lines.length) ∧ D.line k' = P := by
    obtain ⟨n, hn, rfl⟩ := List.mem_drop_iff_getElem.1 hP
    exact ⟨k + 1 + n, by omega, (List.getElem_eq_getD _).symm⟩
  have inferred := suffix k
  rw [List.drop_eq_getElem_cons derived.lt, show D.lines[k]'derived.lt = D.line k from List.getElem_eq_getD _] at inferred
  obtain _ | ⟨-, clause | follows, sub⟩ := inferred
  · exact ((List.mem_append.1 clause).elim derived.notA derived.notB).elim
  obtain ⟨k₁, h₁, rfl⟩ := earlier (sub (.head _))
  obtain ⟨k₂, h₂, rfl⟩ := earlier (sub (.tail _ (.head _)))
  exact ⟨k₁, k₂, h₁, h₂, follows⟩

/-- The search for a question succeeds, by Lemma 5.2. -/
theorem Valid.next_spec (h : D.Valid) (derived : D.Derived k) (b : Bool) :
    D.next k b < D.lines.length ∧ k < D.next k b ∧ Leads (D.line k) (D.question k).1 b (D.line (D.next k b)) := by
  obtain ⟨k₁, k₂, h₁, h₂, follows⟩ := h.exists_premises derived
  obtain ⟨form, occurs, splits⟩ := exists_splitting_form follows
  have found : (([] :: D.lines.flatMap (·.map Prod.fst)).find? fun h => ∀ b, (D.premise k h b).isSome).isSome :=
    List.find?_isSome.2 ⟨form,
      List.cons_subset_cons _ (fun _ h => List.mem_flatMap.2 ⟨D.line k₁, by simp [line, h₁.2], h⟩) occurs,
      decide_eq_true fun b => List.find?_isSome.2 <| (splits b).elim
        (fun leads => ⟨k₁, List.mem_range.2 h₁.2, decide_eq_true ⟨h₁.1, leads⟩⟩)
        fun leads => ⟨k₂, List.mem_range.2 h₂.2, decide_eq_true ⟨h₂.1, leads⟩⟩⟩
  obtain ⟨form, found⟩ := Option.isSome_iff_exists.1 found
  have works := List.find?_some found
  obtain ⟨k', chosen⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true works b)
  have leads := List.find?_some chosen
  simp only [next, question, found, chosen, Option.getD_some]
  exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some chosen), of_decide_eq_true leads⟩

theorem Possible.answer (h : D.Possible b (D.line k) w) (i : Bool) :
    D.Possible b (D.question k :: D.line k) (D.answer b k w i :: w) := by
  unfold Dispute.answer
  split_ifs with possible
  · exact possible
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, congrArg (· :: _) (Bool.eq_not.2 fun eq => possible ⟨a, ha, eq ▸ rfl⟩)⟩

theorem Extends.answer (ha : D.Extends a) :
    D.answer b k ((D.line k).map (D.share b a)) (D.share b a (D.question k)) = D.share b a (D.question k) := ite_eq_left ⟨a, ha, rfl⟩

/-- **The answers determine the next common value.** The premise is false on the whole rectangle of the assignments that are
consistent with what has been said. So all of these, whether Alice's or Bob's, have the same shares of it. -/
theorem Valid.after_eq (h : D.Valid) (derived : D.Derived k) (alice : D.Possible true (D.question k :: D.line k) (i :: w))
    (bob : D.Possible false (D.question k :: D.line k) (j :: w)) (ha : D.Extends a)
    (said : (D.question k :: D.line k).map (D.share b a) = (if b then i else j) :: w) :
    (D.line (D.after k w i j).1).map (D.share b a) = (D.after k w i j).2.1 := by
  have rectangle {y z : ℕ → Bool} (hy : (D.question k :: D.line k).map (D.share true y) = i :: w)
      (hz : (D.question k :: D.line k).map (D.share false z) = j :: w) :
      ∀ e ∈ D.line (D.next k (i ^^ j)), D.share true y e = D.share false z e := by
    obtain ⟨rfl, rfl⟩ := List.cons.inj hy
    obtain ⟨rfl, same⟩ := List.cons.inj hz
    exact List.map_inj_left.1 <| D.not_holds_joint.1 <|
      (h.next_spec derived _).2.2 _ (D.not_holds_joint.2 same.symm) (by simp [parity_joint, share, question])
  obtain ⟨y, hy, saidY⟩ := alice
  obtain ⟨z, -, saidZ⟩ := bob
  refine List.map_congr_left fun e he => ?_
  have same : D.share b a e = D.share true y e := by
    cases b
    exacts [(rectangle saidY said e he).symm, (rectangle said saidZ e he).trans (rectangle saidY saidZ e he).symm]
  rw [same, Bool.eq_iff_iff, decide_eq_true_iff]
  refine ⟨fun one => ⟨y, hy, by rw [List.map_cons, one, saidY]⟩, fun ⟨y', _, said'⟩ => ?_⟩
  rw [rectangle saidY saidZ e he, ← rectangle (List.cons.inj said').2 saidZ e he, (List.cons.inj said').1]

/-- A number that grows with each move, which is why the game has no cycle. -/
def progress (p : Position) : ℕ := 2 * p.1 + p.2.2.elim 0 fun _ => 1

theorem Valid.child (h : D.Valid) (hp : D.IsPosition p) (hq : q ∈ (D.node p).children) :
    D.IsPosition q ∧ progress p < progress q := by
  obtain ⟨k, w, _ | i⟩ := p
  · simp only [node] at hq
    split_ifs at hq with inA inB
    iterate 2 cases hq
    obtain ⟨i, rfl⟩ : ∃ i, q = (k, w, some (D.answer true k w i)) := by simpa [Node.children] using hq
    exact ⟨⟨hp.lt, hp.possible, by rintro _ ⟨⟩; exact ⟨⟨hp.lt, inA, inB⟩, (hp.possible true).answer i⟩⟩, Nat.lt_succ_self _⟩
  · obtain ⟨j, rfl⟩ : ∃ j, q = D.after k w i (D.answer false k w j) := by simpa [node, Node.children] using hq
    obtain ⟨derived, alice⟩ := hp.answered i rfl
    have bob := (hp.possible false).answer j
    obtain ⟨lt, later, -⟩ := h.next_spec derived (i ^^ D.answer false k w j)
    refine ⟨⟨lt, Bool.forall_bool.2 ⟨?_, ?_⟩, nofun⟩, by simp only [progress, after, Option.elim] at later ⊢; omega⟩
    exacts [bob.imp fun _ ⟨ha, said⟩ => ⟨ha, h.after_eq derived alice bob ha said⟩,
      alice.imp fun _ ⟨ha, said⟩ => ⟨ha, h.after_eq derived alice bob ha said⟩]

theorem finite_positions : {p | D.IsPosition p}.Finite := by
  refine (Set.finite_range fun t : (Σ k : Fin D.lines.length, Fin (D.line k).length → Bool) × Option Bool =>
    ((t.1.1.val, List.ofFn t.1.2, t.2) : Position)).subset fun (k, w, o) hp => ?_
  obtain ⟨a, -, rfl : (D.line k).map (D.share true a) = w⟩ := IsPosition.possible hp true
  exact ⟨(⟨⟨k, IsPosition.lt hp⟩, fun n => D.share true a (D.line k)[n.val]⟩, o), by simp⟩

/-- **The game of a refutation.** -/
def Valid.game (h : D.Valid) : Game Position where
  positions := D.finite_positions.toFinset
  root := (D.lines.idxOf [], [], none)
  node := D.node
  root_mem := by
    have lt := List.idxOf_lt_length_of_mem h.refutation.2
    exact (Set.Finite.mem_toFinset _).2 ⟨lt, fun _ => ⟨(D.x.getD · false), fun _ _ => rfl, by simp [line, lt]⟩, nofun⟩
  children_mem _ hp _ hq := (Set.Finite.mem_toFinset _).2 (h.child ((Set.Finite.mem_toFinset _).1 hp) hq).1
  acyclic p hp cycle := by
    suffices ∀ q, Relation.TransGen (fun p q => q ∈ (D.node p).children) p q → D.IsPosition q ∧ progress p < progress q from
      (this p cycle).2.false
    intro q path
    induction path with
    | single move => exact h.child ((Set.Finite.mem_toFinset _).1 hp) move
    | tail _ move ih => exact (h.child ih.1 move).imp_right ih.2.trans

theorem Valid.mem_positions (h : D.Valid) : p ∈ h.game.positions ↔ D.IsPosition p := Set.Finite.mem_toFinset _

/-! ## An honest player needs few positions -/

/-- A line that is false is not a clause of a player who tells the truth about a solution. -/
theorem Valid.not_own_clause (h : D.Valid) {C : LinearClause ℕ} (ha : D.Extends a) (holds : C.Holds a)
    (other : D.Possible (!b) C (C.map (D.share b a))) : C ∉ if b then D.A else D.B := fun own => by
  have same {a' : ℕ → Bool} (agree : ∀ v ∈ variablesOf (if b then D.A else D.B), a' v = a v) : C.Holds a' := by
    obtain ⟨e, he, value⟩ := holds
    exact ⟨e, he, (parity_congr fun v hv => agree v (List.mem_flatMap.2 ⟨C, own, List.mem_flatMap.2 ⟨e, he, hv⟩⟩)).trans value⟩
  obtain ⟨a', ha', eq⟩ := other
  cases b
  · refine D.not_holds_joint.2 eq (same fun v inB => ite_eq_right_iff.2 fun inA => ?_)
    rw [ha v (h.shared v inA inB), ha' v (h.shared v inA inB)]
  · exact D.not_holds_joint.2 eq.symm (same fun _ inA => ite_eq_left inA)

/-- The positions that are consistent with the assignment `a` of player `b`. -/
def Valid.truthful (h : D.Valid) (b : Bool) (a : ℕ → Bool) : Finset Position :=
  {p ∈ h.game.positions | (D.line p.1).map (D.share b a) = p.2.1 ∧ ∀ i ∈ p.2.2, b = true → i = D.share b a (D.question p.1)}

theorem Valid.mem_truthful (h : D.Valid) {o : Option Bool} : (k, w, o) ∈ h.truthful b a ↔
    D.IsPosition (k, w, o) ∧ (D.line k).map (D.share b a) = w ∧ ∀ i ∈ o, b = true → i = D.share b a (D.question k) :=
  mem_filter.trans (and_congr_left' h.mem_positions)

/-- **The size in Lemma 5.4.** For each line, a truthful player allows one common value and at most two answers of Alice. -/
theorem Valid.card_truthful (h : D.Valid) : #(h.truthful b a) ≤ (if b then 2 else 3) * D.lines.length := by
  let answers (k : ℕ) : Finset (Option Bool) := if b then {none, some (D.share b a (D.question k))} else univ
  rw [mul_comm, ← card_range D.lines.length]
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul _
    (fun k => (answers k).image fun o => (k, (D.line k).map (D.share b a), o)) _ fun k _ => card_image_le.trans ?_)
  · rintro ⟨k, w, o⟩ hp
    obtain ⟨position, rfl, said⟩ := h.mem_truthful.1 hp
    refine mem_biUnion.2 ⟨k, mem_range.2 position.lt, mem_image_of_mem _ ?_⟩
    cases b
    · exact mem_univ o
    cases o with
    | none => exact mem_insert_self ..
    | some i => simp [answers, ← said i rfl rfl]
  · cases b
    exacts [le_rfl, card_le_two]

/-- **Lemma 5.4.** Telling the truth about a solution is a winning strategy. -/
theorem Valid.truthful_wins (h : D.Valid) (ha : D.Extends a) (solves : ∀ C ∈ if b then D.A else D.B, LinearClause.Holds C a) :
    h.game.WinningStrategy b (h.truthful b a) := by
  have legal {p q : Position} (hp : p ∈ h.truthful b a) (hq : q ∈ (D.node p).children) :=
    h.game.children_mem p (mem_filter.1 hp).1 q hq
  -- Alice's answer keeps the play in the set if it is true or if the strategy is Bob's. Likewise for Bob's answer.
  have moves (p) (hp : p ∈ h.truthful b a) (o l r) (eq : D.node p = .move o l r) (c : Bool)
      (honest : o = b → c = D.share b a (D.question p.1)) : (if c then r else l) ∈ h.truthful b a := by
    refine mem_filter.2 ⟨legal hp (by cases c <;> simp [eq, Node.children]), ?_⟩
    obtain ⟨k, w, _ | i⟩ := p <;> obtain ⟨position, rfl, said⟩ := h.mem_truthful.1 hp
    · simp only [node] at eq
      split_ifs at eq
      obtain ⟨rfl, rfl, rfl⟩ := Node.move.inj eq
      have answer (own : b = true) := own ▸ honest own.symm ▸ ha.answer (b := b) (k := k)
      cases c <;> exact ⟨rfl, by rintro _ ⟨⟩ rfl; exact (answer rfl).trans (honest rfl)⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Node.move.inj eq
      obtain ⟨derived, alice⟩ := position.answered i rfl
      have value := h.after_eq (b := b) derived alice ((position.possible false).answer c) ha <| congrArg (· :: _) <| by
        cases b
        exacts [honest rfl ▸ ha.answer.symm, (said i rfl rfl).symm]
      cases c <;> exact ⟨value, nofun⟩
  refine ⟨filter_subset .., mem_filter.2 ⟨h.game.root_mem, ?_, nofun⟩, ?_, fun p hp l r eq => ?_, fun p hp l r eq =>
    ⟨moves p hp _ l r eq false (by simp), moves p hp _ l r eq true (by simp)⟩⟩
  · simp [game, line, List.idxOf_lt_length_of_mem h.refutation.2]
  · rintro ⟨k, w, _ | i⟩ hp winner eq
    swap
    · cases eq
    obtain ⟨position, rfl, -⟩ := h.mem_truthful.1 hp
    have notOwn : D.line k ∉ if b then D.A else D.B := fun own =>
      h.not_own_clause ha (solves _ own) (position.possible _) own
    simp only [game, node] at eq
    split_ifs at eq with inA inB <;> cases eq <;> cases b <;> first | rfl | contradiction
  · have := moves p hp _ l r eq _ fun _ => rfl
    split_ifs at this
    exacts [.inr this, .inl this]

/-! ## The oracle takes polynomial time -/

theorem possible_iff {C : LinearClause ℕ} : D.Possible b C w ↔ C.length = w.length ∧
    Solvable ((List.range D.x.length).map (fun v => ([v], D.x.getD v false)) ++
      (C.zip w).map fun t => (D.part b t.1.1, t.2 ^^ (!b && !t.1.2))) := by
  have shares (a : ℕ → Bool) : C.map (D.share b a) = w ↔
      C.length = w.length ∧ ∀ t ∈ C.zip w, parity a (D.part b t.1.1) = (t.2 ^^ (!b && !t.1.2)) := by
    induction C generalizing w with
    | nil => cases w <;> simp
    | cons e C ih =>
      obtain _ | ⟨i, w⟩ := w
      · simp
      have : ∀ s t u : Bool, (s ^^ t) = u ↔ s = (u ^^ t) := by decide
      simp only [List.map_cons, List.cons.injEq, ih, List.zip_cons_cons, List.forall_mem_cons, List.length_cons, share, this]
      grind
  simp only [Possible, Solvable, Extends, shares, List.forall_mem_append, List.forall_mem_map,
    List.mem_range, parity, Bool.xor_false]
  exact (exists_congr fun _ => and_left_comm).trans exists_and_left

variable {α : Type} {e : α → Tree} {D : α → Dispute} {k : α → ℕ} {w : α → List Bool} {b i j : α → Bool}

@[ptime] theorem pdec_possible {C : α → LinearClause ℕ} (hD : PTime e D) (hb : PTime e b) (hC : PTime e C) (hw : PTime e w) :
    PDec e fun a => (D a).Possible (b a) (C a) (w a) := by
  simp only [possible_iff]
  polytime

@[ptime] theorem ptime_premise {h : α → List ℕ} (hD : PTime e D) (hk : PTime e k) (hh : PTime e h) (hb : PTime e b) :
    PTime e fun a => (D a).premise (k a) (h a) (b a) := by polytime

@[ptime] theorem ptime_question (hD : PTime e D) (hk : PTime e k) : PTime e fun a => (D a).question (k a) := by polytime

@[ptime] theorem ptime_answer (hD : PTime e D) (hb : PTime e b) (hk : PTime e k) (hw : PTime e w) (hi : PTime e i) :
    PTime e fun a => (D a).answer (b a) (k a) (w a) (i a) := by polytime

@[ptime] theorem ptime_after (hD : PTime e D) (hk : PTime e k) (hw : PTime e w) (hi : PTime e i) (hj : PTime e j) :
    PTime e fun a => (D a).after (k a) (w a) (i a) (j a) := by polytime

theorem ptime_node {p : α → Position} (hD : PTime e D) (hp : PTime e p) : PTime e fun a => (D a).node (p a) := by
  have move {α : Type} {e : α → Tree} {b : α → Bool} {l r : α → Position} (hb : PTime e b) (hl : PTime e l) (hr : PTime e r) :
    PTime e fun a => Node.move (b a) (l a) (r a) := hb.pair (hl.cons (hr.cons .nil))
  polytime

end Dispute

end ParityInterpolation
