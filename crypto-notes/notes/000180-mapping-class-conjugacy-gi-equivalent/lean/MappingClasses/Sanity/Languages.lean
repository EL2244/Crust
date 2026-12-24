import Shared.Complexity.Classes.Membership
import Shared.Complexity.Machines.StackEquivalence
import MappingClasses.Main
import MappingClasses.Sanity.Coordinates

/-!
# The equivalence needs no promise

`Statements` asks nothing of an algorithm on inputs that describe no mapping class. In their textbook form the two
problems are sets of bit strings, and every other string must get the answer no. Theorem 1.1(a) holds in that form too.
-/

noncomputable section

namespace MappingClasses.Sanity

open Complexity

/-- The pairs of inputs that describe conjugate classes. -/
def conjugatePairs : Set (Input × Input) := {I | ∃ f f' : MappingClass, I = (f.input, f'.input) ∧ Conjugate f f'}

/-- The pairs of isomorphic graphs. -/
def isomorphicPairs : Set (GraphCode × GraphCode) := {p | Isomorphic p.1 p.2}

/-- The reduction to graphs can reject coordinates that describe no class. -/
private theorem pairs_equivalent : conjugatePairs ≤ₚ isomorphicPairs ∧ isomorphicPairs ≤ₚ conjugatePairs := by
  obtain ⟨⟨toGraphs, fast, right⟩, hard⟩ := equivalent_to_graph_isomorphism
  have mem (f f' : MappingClass) : (f.input, f'.input) ∈ conjugatePairs ↔ Conjugate f f' :=
    ⟨fun ⟨g, g', eq, h⟩ => by rwa [right, eq, ← right], fun h => ⟨f, f', rfl, h⟩⟩
  constructor
  · obtain ⟨valid, quick, spec⟩ :
        ∃ valid : Input → Bool, PolyTime valid ∧ ∀ I, valid I ↔ I ∈ Set.range MappingClass.input :=
      ⟨_, polyDecidable_input, fun I => by simp⟩
    refine ⟨fun I => if valid I.1 && valid I.2 then toGraphs I else graphsOfAnswer false, by polytime, fun (a, b) => ?_⟩
    dsimp only
    split_ifs with both <;> simp only [Bool.and_eq_true, spec] at both
    · obtain ⟨⟨f, rfl⟩, f', rfl⟩ := both
      exact (mem f f').trans (right f f')
    · refine iff_of_false ?_ (mt (isomorphic_graphsOfAnswer false).1 nofun)
      rintro ⟨f, f', ⟨⟩, -⟩
      exact both ⟨⟨f, rfl⟩, f', rfl⟩
  · obtain ⟨toClasses, fast, right⟩ := hard true
    refine ⟨toClasses, fast, fun (G, H) => ?_⟩
    obtain ⟨f, f', eq, -, -, iff⟩ := right G H
    rwa [eq, mem]

/-- A reduction can also reject the strings that are not codes. -/
private theorem language_karpReduces {X : Type} [Coded X] {A : Set X} {x₀ : X} (no : x₀ ∉ A)
    (known : Recognized (enc : List Bool → Complexity.Tree) fun _ => X := by ptime) : language A ≤ₚ A := by
  have read := PTime.ofPrefix known .self
  refine ⟨fun s => if encode ((ofPrefix X s).getD x₀) = s then (ofPrefix X s).getD x₀ else x₀, by polytime,
    fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨x, h, rfl⟩
    simpa using h
  · dsimp only
    split_ifs with eq
    exacts [fun h => ⟨_, h, eq⟩, fun h => (no h).elim]

/-- Each of the two languages has a polynomial-time many-one reduction to the other. -/
theorem karp_equivalent :
    language conjugatePairs ≤ₚ language isomorphicPairs ∧ language isomorphicPairs ≤ₚ language conjugatePairs := by
  have no : graphsOfAnswer false ∉ isomorphicPairs := mt (isomorphic_graphsOfAnswer false).1 nofun
  obtain ⟨_, -, right⟩ := pairs_equivalent.2
  exact ⟨((language_karpReduces (mt (right _).2 no)).trans pairs_equivalent.1).trans (karpReduces_language _),
    ((language_karpReduces no).trans pairs_equivalent.2).trans (karpReduces_language _)⟩

/-- With `hard_for_words`, this is Theorem 1.1(a) for classes that are given as words in Dehn twists. -/
theorem words_reduce_to_graph_isomorphism :
    ∃ reduce : (Triangulation × Bool × TwistWord) × Triangulation × Bool × TwistWord → GraphCode × GraphCode,
      PolyTime reduce ∧ ∀ (f f' : MappingClass) w w', f.S.T.Spells w f.lift → f'.S.T.Spells w' f'.lift →
        (Conjugate f f' ↔ Isomorphic (reduce ((f.S.T, f.S.closed, w), f'.S.T, f'.S.closed, w')).1
          (reduce ((f.S.T, f.S.closed, w), f'.S.T, f'.S.closed, w')).2) := by
  obtain ⟨convert, quick, spec⟩ := words_to_coordinates
  obtain ⟨toGraphs, fast, right⟩ := equivalent_to_graph_isomorphism.1
  refine ⟨fun p => toGraphs ((p.1.1, p.1.2.1, convert (p.1.1, p.1.2.2)), p.2.1, p.2.2.1, convert (p.2.1, p.2.2.2)),
    by polytime, fun f f' w w' spells spells' => ?_⟩
  simpa only [MappingClass.input, (spec _ _ _ spells).2, (spec _ _ _ spells').2] using right f f'

/-- By Theorem 1.1(b), conjugacy can be decided in polynomial time when the genus is bounded. -/
theorem polyTime_of_genus_le (g : ℕ) : ∃ test : {I : Input × Input // I.1.1.genus ≤ g} → Bool, PolyTime test ∧
    ∀ (f f' : MappingClass) h, test ⟨(f.input, f'.input), h⟩ ↔ Conjugate f f' := by
  obtain ⟨test, ⟨M, c, time⟩, right⟩ := bounded_genus
  refine ⟨fun I => test I.1, ⟨M, (6 * g).factorial + c, fun I => (time I.1).mono ?_⟩, fun f f' _ => right f f'⟩
  have pos : 0 < codeLength I.1 := by unfold codeLength encode; cases enc I.1 <;> simp [Tree.word]
  have := Nat.factorial_le (Nat.mul_le_mul_left 6 I.2)
  have := Nat.lt_pow_self (n := (6 * g).factorial) (Nat.succ_lt_succ pos)
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (lt_of_le_of_lt ‹_› ‹_›))).trans_eq (pow_add ..).symm

end MappingClasses.Sanity
