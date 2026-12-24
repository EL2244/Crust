import TractableCSP.Statements
import TractableCSP.Deletion
import TractableCSP.RunningTime.Constraints
import TractableCSP.RunningTime.LinearSystem
import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Complexity.Machines.Time
import Shared.Complexity.Classes.Membership

/-!
# The algorithm takes time n^O(k) (Section 1.1)

With q values, there are at most (qn + 1)^k assignments to at most k of the n variables. So there are at most that many
unknowns in a linear system, at most that many systems for each prime in a round, and at most that many rounds.

The proofs use the library's calculus of polynomial time. There `a` ranges over the inputs and `e a` is the code of `a`.
Then `PTime e f` says that `f a` is computed from that code in polynomial time, `PDec` says the same of a predicate, and
`Listed` says it of the list of all elements of a type.
-/

noncomputable section
namespace TractableCSP
open Finset Complexity

/-! ## The algorithm, on finite sets of small assignments -/

section
variable {D V : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] {Γ : ConstraintLanguage D} {k : ℕ}

open Classical in
/-- Step 1 of the algorithm. -/
def initialList (k : ℕ) (I : Instance Γ V) : Finset (Small k V D) := {y | y.1 ∈ partialSolutions k I}

open Classical in
/-- One round of step 2. -/
def nextList (d : ℕ) (Z : Finset (Small k V D)) : Finset (Small k V D) :=
  {z ∈ Z | ∀ p, p.Prime → p ≤ d → Extendable (ZMod p) k (Subtype.val '' (Z : Set (Small k V D))) z.1}

/-- As many rounds as there are small assignments are enough. -/
theorem accepts_iff_lastList (d : ℕ) (I : Instance Γ V) :
    Accepts k d I ↔ ((nextList d)^[Fintype.card (Small k V D)] (initialList k I)).Nonempty := by
  let members (Z : Finset (Small k V D)) := Subtype.val '' (Z : Set (Small k V D))
  have start : partialSolutions k I = members (initialList k I) := by
    ext y
    simpa [members, initialList] using fun (mem : y ∈ partialSolutions k I) => mem.1
  have round : Function.Semiconj members (nextList d)
      (prune fun Z z => ∀ p, p.Prime → p ≤ d → Extendable (ZMod p) k Z z) := fun Z => by
    ext y
    simp [members, nextList, prune]
  have few : (members (initialList k I)).ncard ≤ Fintype.card (Small k V D) :=
    (Set.ncard_image_le (Set.toFinite _)).trans (by simpa using card_le_univ _)
  rw [Accepts, start, somethingSurvives_iff_iterate few, ← round.iterate_right]
  simp [members]

end

/-! ## Each step takes polynomial time -/

section
variable {α : Type} {e : α → Tree} {n k d : α → ℕ} {D : α → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
  [∀ a, Coded (D a)]

/-- The small assignments can be listed in time polynomial in (qn + 1)^k. -/
theorem listed_small (hD : Listed e D) (hn : PTime e n) (hk : PTime e k)
    (bound : PBound e fun a => (Fintype.card (D a) * n a + 1) ^ k a) : Listed e fun a => Small (k a) (Fin (n a)) (D a) := by
  -- Go through the sets of at most k pairs (variable, value), and read an assignment from each.
  have graphs : Listed e fun a => {G : Finset (Fin (n a) × D a) // #G ≤ k a} :=
    .card_le (by polytime) hk (bound.of_le fun a => by simp [mul_comm])
  let read {a : α} (G : Finset (Fin (n a) × D a)) : Partial (Fin (n a)) (D a) :=
    fun v => (allOf (D a)).find? fun x => (v, x) ∈ G
  have size {a : α} (G : Finset (Fin (n a) × D a)) : #(vars (read G)) ≤ #G := by
    have : vars (read G) = G.image Prod.fst := by ext v; simp [vars, read]
    exact this ▸ card_image_le
  refine graphs.of_surjective (f := fun a G => ⟨read G.1, (size _).trans G.2⟩) (by polytime) fun a y => ?_
  refine ⟨⟨({x | y.1 x.1 = some x.2} : Finset _), le_trans ?_ y.2⟩, Subtype.ext (funext fun v => ?_)⟩
  · refine card_le_card_of_injOn Prod.fst (fun x mem => ?_) fun x mem x' mem' same => Prod.ext same ?_ <;> simp_all [vars]
  · cases found : read _ v with
    | none => exact found.trans (Option.eq_none_iff_forall_ne_some.2 (by simpa [read] using found)).symm
    | some x => exact found.trans (Eq.symm (by simpa using List.find?_some found))

/-- **The test of one partial solution modulo one prime is a Gaussian elimination.** -/
theorem pdec_extendable {p : α → ℕ} (prime : ∀ a, (p a).Prime) (hp : PTime e p) (hD : Listed e D) (hn : PTime e n)
    (hk : PTime e k) (unknowns : Listed e fun a => Small (k a) (Fin (n a)) (D a))
    {Z : ∀ a, Finset (Small (k a) (Fin (n a)) (D a))} {z : ∀ a, Small (k a) (Fin (n a)) (D a)} (hZ : PTime e Z)
    (hz : PTime e z) :
    PDec e fun a => Extendable (ZMod (p a)) (k a) (Subtype.val '' (Z a : Set (Small (k a) (Fin (n a)) (D a)))) (z a).1 := by
  have (a : α) := Fact.mk (prime a)
  refine (PDec.solvable (K := fun a => ZMod (p a)) (A := fun a => LinearSystem.matrix (Z a) (z a))
    (b := fun a => LinearSystem.right (z a)) ?field unknowns ?matrix ?right).congr
    fun a => LinearSystem.extendable_iff (Z a) (z a)
  all_goals polytime

/-- A round tries every member of the list with every prime up to d. -/
theorem ptime_nextList (hd : PTime e d) (hD : Listed e D) (hn : PTime e n) (hk : PTime e k)
    (unknowns : Listed e fun a => Small (k a) (Fin (n a)) (D a)) {Z : ∀ a, Finset (Small (k a) (Fin (n a)) (D a))}
    (hZ : PTime e Z) : PTime e fun a => nextList (d a) (Z a) := by
  classical
  refine hZ.finsetFilter (PDec.congr ?_ fun _ => forall_congr' fun _ => imp.swap)
  refine PDec.ballLE (by polytime) (PDec.dimp (by polytime) ?_)
  apply pdec_extendable
  case prime => exact fun x => x.2
  all_goals polytime

/-- The algorithm runs in time polynomial in its input and in (qn + 1)^k, provided that a partial assignment can be checked
against the constraints. That check is all that it asks of the language. -/
theorem pdec_accepts {Γ : ∀ a, ConstraintLanguage (D a)} (I : ∀ a, Instance (Γ a) (Fin (n a))) (hd : PTime e d)
    (hD : Listed e D) (hn : PTime e n) (hk : PTime e k) (bound : PBound e fun a => (Fintype.card (D a) * n a + 1) ^ k a)
    (check : PDec (ext e fun a => Partial (Fin (n a)) (D a)) fun x =>
      ∀ c ∈ I x.1, ∀ t, (∀ j, x.2 (c.2 j) = some (t j)) → t ∈ (Γ x.1).rel c.1) :
    PDec e fun a => Accepts (k a) (d a) (I a) := by
  classical
  have unknowns := listed_small hD hn hk bound
  have start : PTime e fun a => initialList (k a) (I a) :=
    (PTime.univ unknowns).finsetFilter <| PDec.and (by polytime) <|
      check.pull (fun x : Σ a, Small (k a) (Fin (n a)) (D a) => ⟨x.1, x.2.1⟩) .self
  refine PDec.congr ?_ fun a => accepts_iff_lastList (d a) (I a)
  polytime [ptime_nextList]

/-- If the relations are written out, then a constraint is checked by going through the tuples of its relation. -/
theorem pdec_written {q : α → ℕ} {T : ∀ a, WrittenLanguage (q a)} (hq : PTime e q) (hT : PTime e T)
    {I : ∀ a, List (Σ i : Fin (T a).length, Fin ((T a).get i).1 → Fin (n a))} (hI : PTime e I) :
    PDec (ext e fun a => Partial (Fin (n a)) (Fin (q a))) fun x =>
      ∀ c ∈ I x.1, ∀ t, (∀ j, x.2 (c.2 j) = some (t j)) → t ∈ ((T x.1).get c.1).2 := by
  have search : PDec (ext e fun a => Partial (Fin (n a)) (Fin (q a))) fun x =>
      ∀ c ∈ I x.1, (∀ j, (x.2 (c.2 j)).isSome) → ∃ t ∈ ((T x.1).get c.1).2, ∀ j, x.2 (c.2 j) = some (t j) := by
    refine .ballList hI.weaken (.imp ?assigned (.bex ?relation ?same))
    all_goals polytime
  refine search.congr fun x => forall₂_congr fun c _ => ⟨fun allowed assigned => ?_, fun found t values => ?_⟩
  · exact ⟨fun j => (x.2 (c.2 j)).get (assigned j), allowed _ (by simp), by simp⟩
  · obtain ⟨t', mem, values'⟩ := found fun j => by rw [values j]; rfl
    rwa [funext fun j => Option.some.inj ((values j).symm.trans (values' j))]

end

/-! ## The theorems -/

theorem running_time : RunningTime := by
  classical
  -- The parts of an input.
  let α := ℕ × ℕ × Σ (q : ℕ) (T : WrittenLanguage q) (n : ℕ), List (Σ i : Fin T.length, Fin (T.get i).1 → Fin n)
  let k (x : α) := x.1
  let d (x : α) := x.2.1
  let q (x : α) := x.2.2.1
  let T (x : α) := x.2.2.2.1
  let n (x : α) := x.2.2.2.2.1
  let I (x : α) := x.2.2.2.2.2
  refine (polyTimeIn_pow_iff (b := fun x => q x * n x + 1) (k := k) (by polytime) (by polytime)).2 (PTime.decide ?_)
  refine pdec_accepts (Γ := fun x => languageOf (T x)) (k := k) (d := d) I ?_ ?_ ?_ ?_
    ((PTime.paddedBy_bound _).pbound.of_le fun x => by rw [Fintype.card_fin]) (pdec_written (T := T) (I := I) ?_ ?_ ?_)
  all_goals polytime

theorem polynomial_time : PolynomialTime := by
  intro D _ _ Γ k d
  classical
  let _ : Coded D := .comap _ (Fintype.equivFin D).injective
  have base : PTime enc fun I : Input Γ => Fintype.card D * I.1 + 1 := by polytime
  refine (pdec_accepts (fun I : Input Γ => I.2) (.const d) (.const D) ?_ (.const k) (base.pbound.pow k)
    (pdec_constraints (fun i y => ∀ t : Fin _ → D, (∀ j, y j = some (t j)) → t ∈ Γ.rel i) ?_ .var)).polyDecidable
  all_goals polytime

/-- The codes of instances can be told from other strings, so a polynomial-time algorithm puts the problem in P. -/
theorem csp_mem_P {D : Type} {Γ : ConstraintLanguage D} (fast : PolyDecidable (CSP Γ)) : language (CSP Γ) ∈ P :=
  (pIn_P.2 fast.pdec).language_mem (by polytime)

end TractableCSP
