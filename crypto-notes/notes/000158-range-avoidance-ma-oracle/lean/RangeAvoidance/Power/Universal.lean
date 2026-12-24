import RangeAvoidance.Power.Subroutines

/-!
# A complete language for polynomial time with one oracle

An oracle algorithm on a given input is described by its number of questions and two circuits, which compute the next
question and the output from the answers so far. Running such descriptions is complete. (The paper uses a universal
machine instead.)
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- A circuit with any numbers of inputs and outputs. -/
abbrev ListCircuit : Type := Σ n m, Netlist (Fin n) (Fin m)

/-- The circuit as a map on lists, by padding. -/
def ListCircuit.run (C : ListCircuit) (l : List Bool) : List Bool := unpad (C.2.2.run (pad C.1 l))

/-- On short lists, a map in polynomial time is computed by such a circuit. -/
theorem exists_listCircuit {α : Type} {e : α → Tree} {g : α → List Bool → List Bool} {r : α → ℕ}
    (hg : PTime (ext e fun _ => List Bool) fun p => g p.1 p.2) (hr : PTime e r) :
    ∃ C : α → ListCircuit, PTime e C ∧ ∀ a l, l.length ≤ r a → (C a).run l = g a l := by
  obtain ⟨b, hb, le⟩ := exists_bound_on_lists (fun a l => (g a l).length) hg.length hr
  obtain ⟨C, hC, run⟩ := PTime.exists_netlist (e := e) (ι := fun a => Fin (r a + 1)) (κ := fun a => Fin (b a + 1))
    (f := fun a x => pad (b a + 1) (g a (unpad x))) (by ptime)
  refine ⟨fun a => ⟨_, _, C a⟩, by ptime, fun a l short => ?_⟩
  simp only [ListCircuit.run, run]
  rw [unpad_pad (Nat.lt_succ_of_le short), unpad_pad (Nat.lt_succ_of_le (le a l short))]

/-- The algorithm that runs a description. -/
def universal : OracleAlgorithm (ℕ × ListCircuit × ListCircuit) Verifier Bool Bool where
  rounds d := d.1
  query d l := (ofPrefix Verifier (d.2.1.run l)).getD ⟨0, 0, default⟩
  output d l := decide (d.2.2.run l = [true])

theorem universal_isPolyTime : universal.IsPolyTime := by
  apply isPolyTime_of_ptime <;> simp only [universal, ListCircuit.run] <;> ptime

theorem exists_complete (O : Verifier → Bool) :
    ∃ L : Lang, PolyTimeWith O L.boolIndicator ∧ ∀ L' : Lang, PolyTimeWith O L'.boolIndicator → L' ≤ₚ L := by
  obtain ⟨d₀⟩ : Nonempty (ℕ × ListCircuit × ListCircuit) := ⟨0, ⟨0, 0, default⟩, 0, 0, default⟩
  refine ⟨{x | universal.run O ((ofPrefix _ x).getD d₀) = true}, ?_, fun L ⟨M, hM, run, _⟩ => ?_⟩
  · rw [boolIndicator_setOf]
    exact (universal_isPolyTime.oTime (by ptime)).polyTimeWith
  have rounds := hM.rounds.ptime
  obtain ⟨ask, hask, asks⟩ := exists_listCircuit (g := fun x l => encode (M.query x l)) (ptime_query hM).encode rounds
  obtain ⟨out, hout, outs⟩ := exists_listCircuit (g := fun x l => [M.output x l]) ((ptime_output hM).cons .nil) rounds
  refine ⟨fun x => encode (M.rounds x, ask x, out x), (rounds.pair (hask.pair hout)).encode.polyTime, fun x => ?_⟩
  have answers (n) (le : n ≤ M.rounds x) : universal.answers O (M.rounds x, ask x, out x) n = M.answers O x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [OracleAlgorithm.answers, ih (by omega)]
      simp only [universal, asks x (M.answers O x n) (by rw [M.length_answers]; omega), ofPrefix_encode, Option.getD_some]
  rw [← boolIndicator_eq_true, ← run, Set.mem_ofPred_eq, ofPrefix_encode]
  change _ ↔ decide ((out x).run (universal.answers O (M.rounds x, ask x, out x) (M.rounds x)) = [true]) = true
  rw [answers _ le_rfl, outs _ _ (M.length_answers ..).le]
  simp [OracleAlgorithm.run]

end RangeAvoidance
