import ShortCollisions.Sponge.Trees

/-!
# Trees and accidents, with inverse queries

Each query of a sequence belongs to the family of a *source*: follow its query vertex back to the query that returned it, and so
on. Below a root, and until an accident intervenes, all edges were first queried forwards and are of the root's own family. So the
trees below different roots are disjoint, and their labels are random. This is the part of the paper's lemma on query graphs that
the sponge needs.
-/

noncomputable section
namespace ShortCollisions.Sponge
open Cryptography Fintype

variable {G V I : Type} [Fintype G] [Fintype V] [Nonempty G] [Nonempty V] (E : Exploration (randomPermutation G V) I)
  (π : Equiv.Perm (G × V))

/-- The vertex `v` has occurred before the answer at position `i`. -/
def Occurred (i : I) (v : V) : Prop :=
  (∃ j, E.rank j < E.rank i ∧ v = (E.answer π j).2) ∨ ∃ j, E.rank j ≤ E.rank i ∧ v = (E.query π j).2.2

/-- A new query whose answer vertex has occurred before. -/
def Accident (i : I) : Prop := E.New π i ∧ Occurred E π i (E.answer π i).2

/-- The query at `i` is new, and its answer is the first occurrence of `v`. -/
def Introduces (i : I) (v : V) : Prop := E.New π i ∧ (E.answer π i).2 = v ∧ ¬Occurred E π i v

/-- The answer vertex of an accident. -/
def Spoiled (v : V) : Prop := ∃ i, Accident E π i ∧ v = (E.answer π i).2

/-- The source of the query at a position. -/
inductive Source : I → V → Prop
  | free {i : I} : (∀ j, E.rank j < E.rank i → ¬Introduces E π j (E.query π i).2.2) → Source i (E.query π i).2.2
  | child {j i : I} {y : V} : Source j y → E.rank j < E.rank i → Introduces E π j (E.query π i).2.2 → Source i y

/-- The edge `e` is first queried at `i`, forwards, in the family of `y`. -/
structure Grown (y : V) (e : Edge G V) (i : I) : Prop where
  new : E.New π i
  query : E.query π i = (true, e.1)
  answer : E.answer π i = e.2
  source : Source E π i y

/-- `v` is the root `y`, or is returned by a forward query of its family and by no accident. -/
def Belongs (y v : V) : Prop := (v = y ∧ ¬E.IsAnswer π y) ∨ (¬Spoiled E π v ∧ ∃ e i, Grown E π y e i ∧ v = e.2.2)

variable {E π} {π' : Equiv.Perm (G × V)} {i j : I} {v y y' : V} {e e' : Edge G V}

theorem Introduces.unique (h : Introduces E π i v) (h' : Introduces E π j v) : i = j := by
  rcases lt_trichotomy (E.rank i) (E.rank j) with lt | eq | lt
  · exact (h'.2.2 (.inl ⟨i, lt, h.2.1.symm⟩)).elim
  · exact E.rank_injective eq
  · exact (h.2.2 (.inl ⟨j, lt, h'.2.1.symm⟩)).elim

theorem introduces_of_not_spoiled (clean : ¬Spoiled E π v) (new : E.New π i) (h : (E.answer π i).2 = v) : Introduces E π i v :=
  ⟨new, h, fun old => clean ⟨i, ⟨new, h ▸ old⟩, h.symm⟩⟩

theorem Source.unique (h : Source E π i y) (h' : Source E π i y') : y = y' := by
  induction h with
  | free none =>
    cases h' with
    | free => rfl
    | child _ lt parent => exact (none _ lt parent).elim
  | child _ lt parent ih =>
    cases h' with
    | free none => exact (none _ lt parent).elim
    | child source _ parent' => exact ih (parent.unique parent' ▸ source)

theorem Grown.isAnswer (h : Grown E π y e i) : E.IsAnswer π e.2.2 := ⟨i, h.new, congrArg Prod.snd h.answer⟩

theorem Grown.edge_eq (h : Grown E π y e i) (h' : Grown E π y' e' i) : e = e' :=
  Prod.ext (congrArg Prod.snd (h.query.symm.trans h'.query)) (h.answer.symm.trans h'.answer)

theorem Grown.introduces (h : Grown E π y e i) (clean : ¬Spoiled E π e.2.2) : Introduces E π i e.2.2 :=
  introduces_of_not_spoiled clean h.new (congrArg Prod.snd h.answer)

/-- The trees below different roots are disjoint. -/
theorem Belongs.unique (h : Belongs E π y v) (h' : Belongs E π y' v) : y = y' := by
  rcases h with ⟨rfl, root⟩ | ⟨clean, e, i, grown, rfl⟩ <;> rcases h' with ⟨top, root'⟩ | ⟨_, e', j, grown', head⟩
  · exact top
  · exact (root (head ▸ grown'.isAnswer)).elim
  · exact (root' (top ▸ grown.isAnswer)).elim
  · obtain rfl : i = j := (grown.introduces clean).unique (head ▸ grown'.introduces (head ▸ clean))
    exact grown.source.unique grown'.source

/-- A query for the edge with input `x` is the forward query `x`, or is an inverse query that returns `x`. -/
theorem forward_or_inverse {q : Bool × (G × V)} {x : G × V} (same : (randomPermutation G V).SameEdge π q (true, x)) :
    q = (true, x) ∨ (q.1 = false ∧ bothWays π q = x) :=
  same.imp Eq.symm fun (h : (true, x) = (!q.1, bothWays π q)) =>
    ⟨by simpa using (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

/-- **An edge out of the tree of a root was first queried forwards**, and in the root's own family. -/
theorem Belongs.grown (h : Belongs E π y e.1.2) (edge : graph E π e) : ∃ i, Grown E π y e i := by
  obtain ⟨k, same⟩ := edge.1
  obtain ⟨i, -, new, same'⟩ := E.exists_new π k
  rcases forward_or_inverse (same'.trans same) with forward | ⟨inverse, answer⟩
  -- A forward query inherits the source of the query that introduced its tail.
  · have tail : (E.query π i).2.2 = e.1.2 := by rw [forward]
    refine ⟨i, new, forward, by rw [Exploration.answer, forward]; exact edge.2, ?_⟩
    rcases h with ⟨top, root⟩ | ⟨clean, e', j, grown, head⟩
    · rw [← top, ← tail] at root ⊢
      exact .free fun j _ parent => root ⟨j, parent.1, parent.2.1⟩
    · have parent : Introduces E π j (E.query π i).2.2 := by rw [tail, head]; exact grown.introduces (head ▸ clean)
      exact grown.source.child (not_le.1 fun le => parent.2.2 (.inr ⟨i, le, rfl⟩)) parent
  -- An inverse query would return the tail, which is a root or is returned only by a forward query.
  · have tail : (E.answer π i).2 = e.1.2 := congrArg Prod.snd answer
    rcases h with ⟨top, root⟩ | ⟨clean, e', j, grown, head⟩
    · exact (root ⟨i, new, tail.trans top⟩).elim
    · obtain rfl : i = j := (introduces_of_not_spoiled clean new tail).unique (head ▸ grown.introduces (head ▸ clean))
      rw [grown.query] at inverse
      cases inverse

variable (E π) in
/-- Some new query of the family of `y` returns a spoiled vertex. -/
def Unlucky (y : V) : Prop := ∃ i, (E.New π i ∧ Spoiled E π (E.answer π i).2) ∧ Source E π i y

/-- Unless a root is unlucky, everything below it belongs to it. At distance zero there is nothing to check. -/
theorem Reaches.belongs {D : Edge G V → Prop} {d : ℕ} (h : Reaches D y d v) (sub : ∀ e, D e → graph E π e)
    (root : ¬E.IsAnswer π y) (lucky : d ≠ 0 → ¬Unlucky E π y) : Belongs E π y v := by
  induction h with
  | refl => exact .inl ⟨rfl, root⟩
  | step _ edge ih =>
    have lucky := lucky (Nat.succ_ne_zero _)
    obtain ⟨i, grown⟩ := (ih fun _ => lucky).grown (sub _ edge)
    exact .inr ⟨fun spoiled => lucky ⟨i, ⟨grown.new, grown.answer ▸ spoiled⟩, grown.source⟩, _, i, grown, rfl⟩

/-- **At most two roots for each accident** are unlucky. -/
theorem count_unlucky_le [Fintype I] : count (Unlucky E π) ≤ 2 * count (Accident E π) := by
  have sources := count_le_mul (p := Unlucky E π) (fun _ h => h) fun i _ => count_le_one fun _ _ => Source.unique
  have split := count_le_add (p := fun i => E.New π i ∧ Spoiled E π (E.answer π i).2) (q := Accident E π)
    (r := fun i => ∃ j, Accident E π j ∧ Introduces E π i (E.answer π j).2) fun i ⟨new, j, accident, same⟩ =>
      (em (Occurred E π i (E.answer π i).2)).imp (fun old => ⟨new, old⟩) fun first => ⟨j, accident, new, same, same ▸ first⟩
  have firsts := count_le_mul (p := fun i => ∃ j, Accident E π j ∧ Introduces E π i (E.answer π j).2) (fun _ h => h)
    fun j _ => count_le_one fun _ _ => Introduces.unique
  linarith

/-! ## The source of a query is known before its answer -/

theorem occurred_congr (same : E.SameBefore i π π') : Occurred E π' i v ↔ Occurred E π i v :=
  or_congr (exists_congr fun _ => and_congr_right fun lt => by rw [same.answer_eq lt])
    (exists_congr fun _ => and_congr_right fun le => by rw [same.query_eq le])

theorem introduces_congr (same : E.SameBefore i π π') (lt : E.rank j < E.rank i) : Introduces E π' j v ↔ Introduces E π j v := by
  rw [Introduces, Introduces, same.new_iff lt.le, same.answer_eq lt, occurred_congr (same.mono lt.le)]

theorem Source.congr (h : Source E π i y) (same : E.SameBefore i π π') : Source E π' i y := by
  induction h with
  | free none =>
    rw [← same.query_eq le_rfl] at none ⊢
    exact .free fun j lt parent => none j lt ((introduces_congr same lt).1 parent)
  | child _ lt parent ih =>
    exact (ih (same.mono lt.le)).child lt (by rwa [same.query_eq le_rfl, introduces_congr same lt])

theorem source_congr (same : E.SameBefore i π π') : Source E π' i y ↔ Source E π i y :=
  ⟨fun h => h.congr fun j lt => by rw [same.query_eq lt.le, same j lt], fun h => h.congr same⟩

end ShortCollisions.Sponge
