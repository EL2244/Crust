import GraphIsomorphism.InputOutput
import Shared.Complexity.Classes.Oracle

/-!
# Reductions preserve time `n ^ O(log n)`

The questions of a reduction have polynomial length, and putting a polynomial in `n` in place of `n` changes
`n ^ log n` only polynomially.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity

theorem vertices_le_codeLength (I : GraphPair) : I.1 ≤ codeLength I := by
  have : codeLength I = (enc I.1).size + (enc I.2).size + 1 := codeLength_eq I
  rw [size_enc_nat] at this
  omega

/-- If the oracle can be computed in time `n ^ O(log n)`, so can whatever is computed in polynomial time with it. -/
theorem polyTimeIn_of_reduces {α Q β : Type} [Coded α] [Coded Q] [Coded β] {O : Q → Bool} {f : α → β} {n : Q → ℕ}
    (reduces : PolyTimeWith O f) (hn : ∀ q, n q ≤ codeLength q)
    (fast : PolyTimeIn (fun q => n q ^ Nat.log 2 (n q)) O) :
    PolyTimeIn (fun a => codeLength a ^ Nat.log 2 (codeLength a)) f := by
  obtain ⟨M, hM, rfl, -⟩ := reduces
  obtain ⟨c, short⟩ := hM.short
  refine polyTimeIn_of_padded PTime.self.codeLength PTime.self.codeLength fun e input time => ?_
  have rounds := hM.rounds.ptime.pull _ input
  obtain ⟨b, hb, le⟩ := (Bounded.const (e := e) Bool).list rounds.pbound
  refine hM.output.ptime.pull (fun a => (a, M.answers O a (M.rounds a))) <| input.pair <|
    .trajectory (σ := M.answers O) rounds .nil hb (fun a i hi => le a ⟨M.answers O a i, by simpa⟩) ?_
  -- One round: the question is computed from the input and the earlier answers, and there is time to answer it.
  let Round := Σ a, Fin (M.rounds a)
  let e' (p : Round) : Complexity.Tree := .node (ext e _ p) (enc (M.answers O p.1 p.2))
  let question (p : Round) := M.query p.1 (M.answers O p.1 p.2)
  have first : PTree e' fun p => e p.1 := PTree.self.fst.fst
  have earlier : PTime e' fun p => M.answers O p.1 p.2 := PTree.self.snd
  have asked : PTime e' question :=
    hM.query.ptime.pull (fun p : Round => (p.1, M.answers O p.1 p.2)) ((input.pull _ first).pair earlier)
  have small (p : Round) : n (question p) ≤ (codeLength p.1 + 2) ^ (c + 1) :=
    ((hn _).trans (short _ _ (by simp))).trans (by gcongr <;> omega)
  exact earlier.append (.cons (fast.ptime asked ((time.pull _ first).mono c small small).pow_log) .nil)

end GraphIsomorphism
