import RangeAvoidance.Oracles.Loops
import RangeAvoidance.Oracles.Machines

/-!
# Evaluating an oracle circuit

The gates are computed one after another, with one question to the oracle for each.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {α Ω : Type} {e : α → Tree} {wires : α → List F2} (A : Ω → Lang)

theorem computes_gate {g : α → OracleGate} (hg : PTime e g) (hwires : PTime e wires) :
    Computes e (.oracle fun ω => (A ω).boolIndicator) fun a ω => (g a).value (A ω) (wires a) := by
  have asked : PTime e fun a => (g a).elim (fun _ => []) fun l => l.map fun i => decide ((wires a).getD i 0 = 1) := by ptime
  refine Finds.map (Finds.ask (ok := fun a ω b => b = (A ω).boolIndicator _) ⟨_, asked, fun _ _ => rfl⟩) (fun a b => (g a).elim
    (fun t => t.1 ((wires a).getD t.2.1 0) ((wires a).getD t.2.2 0)) fun _ => if b = true then (1 : F2) else 0) (by ptime) ?_
  intro a _ b
  dsimp only
  rcases g a with t | l <;> rintro rfl <;> rfl

theorem computes_gates {gates : α → List OracleGate} (hgates : PTime e gates) (hwires : PTime e wires) :
    Computes e (.oracle fun ω => (A ω).boolIndicator) fun a ω =>
      (gates a).foldl (fun w g => w ++ [g.value (A ω) w]) (wires a) := by
  let next (a : α) (ω : Ω) (w : List F2) := w ++ [((gates a).getD (w.length - (wires a).length) (.inr [])).value (A ω) w]
  have length (a ω i) : ((next a ω)^[i] (wires a)).length = (wires a).length + i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', List.length_append, ih]; rfl
  have same (a ω i) (le : i ≤ (gates a).length) :
      ((gates a).take i).foldl (fun w g => w ++ [g.value (A ω) w]) (wires a) = (next a ω)^[i] (wires a) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.take_succ_eq_append_getElem le, List.foldl_append, ih (by omega), Function.iterate_succ_apply']
      refine congrArg (fun g : OracleGate => _ ++ [g.value (A ω) _]) ?_
      rw [length, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem le]
      rfl
  have step : Computes (ext e fun _ => List F2) (.oracle fun ω => (A ω).boolIndicator) fun p ω => next p.1 ω p.2 :=
    (computes_gate A (g := fun p : Σ _ : α, List F2 => (gates p.1).getD (p.2.length - (wires p.1).length) (.inr []))
      (by ptime) .var).apply (fun p b => p.2 ++ [b]) (by ptime)
  exact (Computes.iterate (f := next) (fun a w => w.length ≤ (wires a).length + (gates a).length) step
    hgates.length hwires ((Bounded.const F2).list (hwires.length.addNat hgates.length).pbound)
    fun a ω i le => (length a ω i).trans_le (Nat.add_le_add_left le _)).congr fun a ω => by
      rw [← same a ω _ le_rfl, List.take_length]

theorem evaluates_oracleCircuit :
    Evaluates enc (fun (G : OracleInstance) ω => G.run (A ω)) (.oracle fun ω => (A ω).boolIndicator) := by
  have hN : PTime enc fun G : OracleInstance => G.1 := PTime.self.sigmaFst
  have hG : PTime enc fun G : OracleInstance => G.2 := PTree.self.snd
  exact ⟨hN, hN.succ, (computes_gates A (e := ext enc fun G : OracleInstance => Str G.1) (wires := fun p => List.ofFn p.2)
    hG.fst.weaken (by ptime)).apply (fun p w k => w.getD (p.1.2.2 k) 0) (by ptime)⟩

end RangeAvoidance
