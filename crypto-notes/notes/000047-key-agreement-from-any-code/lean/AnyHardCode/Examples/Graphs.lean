import AnyHardCode.Advice.Algorithms.StringIsomorphism
import Shared.Complexity.PolyTime.Machine.Circuit

/-! # Graph isomorphism is a case of string isomorphism

A colored graph is a string on the pairs of its vertices. So the hypothesis on strings implies the one on graphs, and only one
theorem of Babai is assumed in all. -/

noncomputable section
namespace AnyHardCode.Examples
open Advice Complexity Cryptography Equiv Finset PermGroups Shared

variable {v : ℕ}

/-- A letter at a pair of vertices. Permutations move the pair and keep the letter. -/
abbrev Entry (v : ℕ) : Type := Σ _ : Bool × Fin v, Fin v × Fin v

open Classical in
/-- The letter of a pair shows whether it is an edge, and the color of its first vertex. -/
def pairLetter (G : ColoredGraph v) (p : Fin v × Fin v) : Bool × Fin v := (decide (G.graph.Adj p.1 p.2), G.color p.1)

/-- The string of a graph, as the set of its entries. -/
def entries (G : ColoredGraph v) : Finset (Entry v) := {z | pairLetter G z.2 = z.1}

theorem mem_matching_entries {G H : ColoredGraph v} {π : Perm (Fin v)} :
    π ∈ matching ⊤ univ (entries G) (entries H) ↔ G.IsIso H π := calc
  _ ↔ ∀ z : Entry v, pairLetter H (π • z).2 = (π • z).1 ↔ pairLetter G z.2 = z.1 := by simp [matching, entries]
  _ ↔ ∀ i j, pairLetter H (π i, π j) = pairLetter G (i, j) :=
    ⟨fun same i j => (same ⟨_, i, j⟩).2 rfl, fun same ⟨_, i, j⟩ => (same i j).congr_left⟩
  _ ↔ _ := by
    simp only [pairLetter, Prod.mk.injEq, decide_eq_decide, ColoredGraph.IsIso, SimpleGraph.ext_iff, funext_iff, eq_iff_iff]
    exact ⟨fun same => ⟨fun i j => (same i j).1, fun i => (same i i).2⟩, fun ⟨edges, colors⟩ i j => ⟨edges i j, colors i⟩⟩

/-- The procedure that takes the first isomorphism of the two strings. -/
def viaStrings : IsoFinder where
  find G H := pick (matching ⊤ univ (entries G) (entries H))
  correct _ _ isomorphic := mem_matching_entries.1 (pick_mem (isomorphic.imp fun _ => mem_matching_entries.2))

/-- Babai's theorem for strings implies the one for graphs. -/
theorem babai_of_babaiForStrings (babai : BabaiForStrings) : Babai := by
  obtain ⟨advice, short, circuits⟩ := exists_stringIso babai
  let e (v : ℕ) : Tree := .node (enc v) (advice (2 * v * (v * v)))
  have vertices : PTime e fun v => v := (PTree.self (e := e)).fst
  have act : PAct e Fin Entry :=
    show PTime _ fun p : Σ v, Perm (Fin v) × Entry v => (p.2.2.1, p.2.1 p.2.2.2.1, p.2.1 p.2.2.2.2) by polytime
  have search : PTime (ext e fun v => ColoredGraph v × ColoredGraph v) fun p => viaStrings.find p.2.1 p.2.2 := by
    refine PTime.pick ((circuits.pull (fun p : Σ v, _ => 2 * p.1 * (p.1 * p.1)) PTree.self.fst.snd).ptime_matching
      (act.pull _ ptree_ext) ?_ ?_ ?_ ?_ (fun _ => invariant_univ) (by simp)) <;> polytime
  obtain ⟨s, ⟨k, polynomial⟩, circuit⟩ := PTime.hasCirc (f := fun _ G => viaStrings.find G.1 G.2) search
    ((ColoredGraph.pspace vertices).prod (ColoredGraph.pspace vertices)) (ColoredGraph.pspace_perm vertices)
  have := short.comp (g := fun v => 2 * v * (v * v)) (by fun_prop)
  have quasi : QuasiPolyBounded fun v => ((e v).size + 1) ^ k := by simp only [e, Complexity.Tree.size, size_enc_nat]; fun_prop
  obtain ⟨exponent, polylog, size⟩ := quasiPolyBounded_iff.1 (quasi.mono polynomial)
  obtain ⟨c, small⟩ := polylogBounded_iff_le_pow.1 polylog
  exact ⟨c, fun v => ⟨viaStrings, (circuit v).mono ((size v).trans (Nat.pow_le_pow_right two_pos (small v)))⟩⟩

end AnyHardCode.Examples
