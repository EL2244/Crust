import TwoWayAutomata.Automata
import TwoWayAutomata.Equations

/-!
# Two bits for each letter (Section 1)

A one-way automaton reads a pair of symbols in two steps. A system of equations for the symbols gives one of the same
dimension for the pairs.
-/

namespace TwoWayAutomata

variable {α β K K' : Type}

/-- A word of pairs, written out symbol by symbol. -/
def spell (w : List (β × β)) : List β := w.flatMap fun p => [p.1, p.2]

theorem spell_cons (p : β × β) (w : List (β × β)) : spell (p :: w) = p.1 :: p.2 :: spell w := rfl

/-- The automaton that remembers the first symbol of a pair, and takes the step of `N` on the second. -/
def readPairs (N : NFA (β × β) K) : NFA β (K × Option β) where
  start := (·, none) '' N.start
  step
    | (p, none), b => {(p, some b)}
    | (p, some b), b' => (·, none) '' N.step p (b, b')
  accept := (·, none) '' N.accept

theorem spell_mem_readPairs (N : NFA (β × β) K) (w : List (β × β)) :
    spell w ∈ (readPairs N).accepts ↔ w ∈ N.accepts := by
  have same (C : Set K) : spell w ∈ (readPairs N).acceptsFrom ((·, none) '' C) ↔ w ∈ N.acceptsFrom C := by
    induction w generalizing C with
    | nil => simp [spell, readPairs]
    | cons a w ih =>
      rw [spell_cons, NFA.cons_mem_acceptsFrom, NFA.cons_mem_acceptsFrom, NFA.cons_mem_acceptsFrom, ← ih]
      simp [NFA.stepSet, readPairs, Set.image_iUnion]
  exact same N.start

/-- Unused states can be added. -/
theorem exists_nfa_of_embedding (N : NFA α K) (e : K ↪ K') : ∃ N' : NFA α K', N'.accepts = N.accepts := by
  let N' : NFA α K' := { start := e '' N.start, step q a := e '' N.stepSet (e ⁻¹' {q}) a, accept := e '' N.accept }
  have back (p : K) : e ⁻¹' {e p} = {p} := by ext; simp
  have same (w : List α) (C : Set K) : w ∈ N'.acceptsFrom (e '' C) ↔ w ∈ N.acceptsFrom C := by
    induction w generalizing C with
    | nil => simp [N']
    | cons a w ih =>
      rw [NFA.cons_mem_acceptsFrom, NFA.cons_mem_acceptsFrom, ← ih]
      simp [NFA.stepSet, N', back, Set.image_iUnion]
  exact ⟨N', Language.ext fun w => same w N.start⟩

namespace LinearSystem

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] (S : LinearSystem F β V)

/-- The equations of a pair are those of its two symbols, with the vector between them eliminated. -/
def pairs : LinearSystem F (β × β) V where
  leftEnd := S.leftEnd
  letter p := (S.relation [p.1, p.2]).pairs
  rightEnd := S.rightEnd

theorem solvable_pairs (w : List (β × β)) : S.pairs.Solvable w ↔ S.Solvable (spell w) := by
  have same : S.pairs.relation w = S.relation (spell w) := by
    induction w with
    | nil => rfl
    | cons p w ih => exact (congrArg _ ih).trans (S.relation_append [p.1, p.2] (spell w)).symm
  rw [solvable_iff, solvable_iff, same]
  rfl

end LinearSystem

end TwoWayAutomata
