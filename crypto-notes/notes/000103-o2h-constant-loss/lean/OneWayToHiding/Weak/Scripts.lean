import OneWayToHiding.Weak.Look

/-! # Her circuit with weak measurements in it

A script lists her operations and the layers to be measured between them. It is both a program and a run. -/

noncomputable section
namespace OneWayToHiding.Weak
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q : Type}

inductive Step (a b : ℕ) (Q : Type)
  | hers (o : Operation a b Q)
  | look (L : List (Fin a ⊕ Fin b ↪ Q))

abbrev Script (a b : ℕ) (Q : Type) : Type := List (Step a b Q)

namespace Script

/-- The operations without the measurements. -/
def circuit : Script a b Q → Circuit a b Q
  | [] => []
  | .hers o :: Z => o :: circuit Z
  | .look _ :: Z => circuit Z

/-- The number of queries that are measured. -/
def width : Script a b Q → ℕ
  | [] => 0
  | .hers _ :: Z => width Z
  | .look L :: Z => L.length + width Z

def inv : Script a b Q → Script a b Q
  | [] => []
  | .hers o :: Z => inv Z ++ [.hers o.inv]
  | .look L :: Z => inv Z ++ [.look L]

def program (N : ℕ) (u : ℝ) : Script a b Q → Program a b (Q ⊕ Ancilla N)
  | [] => []
  | .hers o :: Z => .hers o :: program N u Z
  | .look L :: Z => lookAt N u L ++ program N u Z

variable (Z Z' : Script a b Q) (N : ℕ) (u : ℝ)

theorem circuit_append : circuit (Z ++ Z') = Z.circuit ++ Z'.circuit := by fun_induction circuit Z <;> simp_all [circuit]

theorem width_append : width (Z ++ Z') = Z.width + Z'.width := by fun_induction width Z <;> simp_all [width, add_assoc]

theorem circuit_inv : Z.inv.circuit = Z.circuit.inv := by
  fun_induction inv Z <;> simp_all [circuit, circuit_append, Circuit.inv_cons]

theorem width_inv : Z.inv.width = Z.width := by fun_induction inv Z <;> simp_all [width, width_append, add_comm]

theorem cost_program (p : Prices) : (Z.program N u).cost p = Z.circuit.cost p + Z.width * (2 * p.test + 4) := by
  fun_induction program N u Z <;> simp_all [circuit, width, cost_lookAt, Instruction.cost] <;> ring

theorem accessesOf_program : (Z.program N u).AccessesOf Embedding.inl Z.circuit := by
  fun_induction program N u Z with
  | case1 => simp [Program.AccessesOf]
  | case2 o Z ih =>
    intro m' hm
    rcases List.mem_cons.1 hm with first | hm
    · obtain ⟨m, rfl, e⟩ := Instruction.access_eq_hers first
      exact ⟨m, .head _, e⟩
    · exact (ih.mono fun _ => .tail _) m' hm
  | case3 L Z ih => exact .append (fun m hm => by simpa [Operation.map] using mem_lookAt N u hm) ih

/-- Without the instructions of its measurements, the program is her circuit. -/
theorem filter_program {C : Circuit a b Q} (hC : Z.circuit = C) (keep : Instruction a b (Q ⊕ Ancilla N) → Bool)
    (quiet : ∀ L, .look L ∈ Z → ∀ i ∈ lookAt N u L, ¬keep i) :
    (Z.program N u).filter keep = (C.map Instruction.hers).filter keep := by
  subst hC
  induction Z with
  | nil => rfl
  | cons step Z ih =>
    have rest := ih fun L h => quiet L (.tail _ h)
    cases step with
    | hers o => simp only [program, circuit, List.map_cons, List.filter_cons, rest]
    | look L => rw [program, List.filter_append, List.filter_eq_nil_iff.2 (quiet L (.head _)), rest]; rfl

variable [Fintype Q] [DecidableEq Q] (O side : Oracle a b) (S : Set (Bits a))

def run : Script a b Q → Run (Q → Bool)
  | [] => []
  | .hers o :: Z => .apply (o.op O side) (o.isUnitary_op O side) :: run Z
  | .look L :: Z => .look (Crucial S L) :: run Z

theorem run_append : run O side S (Z ++ Z') = Z.run O side S ++ Z'.run O side S := by
  fun_induction run O side S Z <;> simp_all [run]

theorem run_inv : Z.inv.run O side S = (Z.run O side S).inv := by
  fun_induction inv Z <;> simp_all [run, run_append, Run.inv, Move.inv, Operation.op_inv]

/-- At ζ = 1 nothing is measured. -/
theorem op_one_run : (Z.run O side S).op 1 = Z.circuit.op O side := by
  fun_induction circuit Z <;> simp_all [run, Run.op, Move.op, Circuit.op_cons, damp]

theorem outputs_program (room : Z.width ≤ N) (ψ : Ket (Q → Bool)) :
    (Z.program N u).outputs O side S S (withAncilla ψ fun _ => false) = (Z.run O side S).reports u ψ := by
  induction Z generalizing ψ with
  | nil => simp [program, run, Run.reports, Run.mass]
  | cons step Z ih =>
    cases step with
    | hers o =>
      rw [program, Program.outputs_cons, hers_withAncilla, ih room]
      simp [Instruction.outputs, run, Run.reports, Run.mass, Move.projector, Move.op]
    | look L =>
      rw [width] at room
      obtain ⟨op, out⟩ := lookAt_withAncilla N u O side S L (by omega) ψ
      rw [program, Program.outputs_append, op, out, ih (by omega), outcomeProb_eq_normSq]
      exact (mul_add ..).symm

/-- `Z` is the circuit `C` with a measurement before each of its `d` layers. -/
structure Watches (C : Circuit a b Q) (d : ℕ) : Prop where
  circuit : Z.circuit = C
  hers : ∀ L, .look L ∈ Z → ∀ w ∈ L, .query w ∈ C
  width : Z.width = C.queries
  looks : ∀ O side S, (Z.run O side S).looks = d
  /-- At ζ = 0 no crucial query is answered. -/
  blind : ∀ O O' side S, (∀ x, x ∉ S → O' x = O x) → (Z.run O' side S).op 0 = (Z.run O side S).op 0

theorem exists_watches {C : Circuit a b Q} {d : ℕ} (h : C.HasQueryDepth d) : ∃ Z : Script a b Q, Z.Watches C d := by
  have plain (C : Circuit a b Q) : circuit (C.map .hers) = C ∧ width (C.map .hers) = 0 ∧
      (∀ O side S, (run O side S (C.map .hers)).looks = 0) ∧ ∀ O side S, (run O side S (C.map .hers)).op 0 = C.op O side := by
    induction C <;> simp_all [circuit, width, run, Run.looks, Run.op, Move.looks, Move.op, Circuit.op_cons]
  induction h with
  | @gates C none =>
    obtain ⟨circuit, width, looks, op⟩ := plain C
    exact ⟨C.map .hers, circuit, by simp, by rw [width, none], looks,
      fun O O' side S _ => by rw [op, op, Circuit.op_of_no_queries none]⟩
  | @layer L hL =>
    obtain ⟨circuit, none, looks, op⟩ := plain (L.map .query)
    refine ⟨.look L :: (L.map Operation.query).map Step.hers, circuit, by simp, ?_, fun O side S => ?_, fun O O' side S agree => ?_⟩
    · rw [width, none, Circuit.queries, List.countP_eq_length.2 (by simp), List.length_map]; rfl
    · rw [run, Run.looks, looks]; rfl
    · have strong : damp 0 (Crucial S L) = 1 - proj (Crucial S L) := by
        rw [one_sub_proj, damp, proj]
        congr 1; ext z; by_cases h : Crucial S L z <;> simp [h]
      simp only [run, Run.op, op, Move.op, strong, IsLayer.agree hL agree]
  | append _ _ ih ih' =>
    obtain ⟨⟨Z, h⟩, Z', h'⟩ := And.intro ih ih'
    exact ⟨Z ++ Z', by rw [circuit_append, h.circuit, h'.circuit],
      fun L hL w hw => List.mem_append.2 ((List.mem_append.1 hL).imp (h.hers L · w hw) (h'.hers L · w hw)),
      by rw [width_append, h.width, h'.width, Circuit.queries_append],
      fun O side S => by rw [run_append, Run.looks_append, h.looks, h'.looks],
      fun O O' side S agree => by simp only [run_append, Run.op_append, h.blind O O' side S agree, h'.blind O O' side S agree]⟩

end Script
end OneWayToHiding.Weak
