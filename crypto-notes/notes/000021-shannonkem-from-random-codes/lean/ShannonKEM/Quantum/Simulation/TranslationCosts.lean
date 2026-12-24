import ShannonKEM.Quantum.Programs.Embedding
import ShannonKEM.Quantum.Programs.Resources
/-!
# The cost of a program with subroutines in place of its queries
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Instruction
variable {I I' : QuantumInterface} {W W' Q Q' : Type}

/-- The layers that hold at least one gate or measurement. -/
def plainLayers (i : Instruction I W Q) : ℕ := min i.layers i.plainGates

/-- Instructions within one coherent phase, with at most `g` gates, `d` layers and classical cost
`c`. -/
structure Light (l : List (Instruction I W Q)) (g d c : ℕ) : Prop where
  coherent : .restart ∉ l
  gates : (l.map gateCount).sum ≤ g
  depth : (l.map layers).sum ≤ d
  steps : (l.map classicalCost).sum ≤ c

theorem light_steps {l : List (Step I.toInterface W)} {c : ℕ} (h : (l.map Step.cost).sum ≤ c) :
    Light (l.map .classical : List (Instruction I W Q)) 0 0 c := by
  have zero : (l.map fun _ => 0).sum ≤ 0 := by clear h; induction l <;> simp_all
  refine ⟨by simp, ?_, ?_, ?_⟩ <;> rw [List.map_map]
  exacts [zero, zero, h]

/-- Apart from the queries, no instruction becomes more expensive. -/
theorem light_instruction (T : Translation I I' W W' Q Q') (i : Instruction I W Q) :
    (∃ k query answer, i = .classical (.ask k query answer)) ∨ (∃ n registers, i = .queries n registers) ∨
    i = .restart ∨ Light (T.instruction i) i.plainGates (min i.layers i.plainGates) i.classicalCost := by
  cases i with
  | classical step =>
    cases step with
    | ask k query answer => exact .inl ⟨k, query, answer, rfl⟩
    | _ =>
      refine .inr (.inr (.inr ?_))
      constructor <;> simp [Translation.instruction, gateCount, layers, classicalCost, Step.cost]
  | queries n registers => exact .inr (.inl ⟨n, registers, rfl⟩)
  | restart => exact .inr (.inr (.inl rfl))
  | rename w a b =>
    refine .inr (.inr (.inr ?_))
    constructor <;> simp [Translation.instruction, gateCount, layers, classicalCost]
  | measure n qubits outcomes =>
    refine .inr (.inr (.inr ?_))
    cases n <;> constructor <;>
      simp [Translation.instruction, gateCount, layers, classicalCost, plainGates]
  | gates layer disjoint =>
    refine .inr (.inr (.inr ?_))
    cases layer <;> constructor <;> simp [Translation.instruction, gateCount, layers, classicalCost,
      plainGates, Placement.layer, Function.comp_def]

theorem sum_flatMap_le₃ {α β : Type} {T : α → List β} {u v w : α → ℕ} {w' : β → ℕ} {l : List α}
    {a b : ℕ} (h : ∀ i ∈ l, ((T i).map w').sum ≤ u i + a * v i + b * w i) :
    ((l.flatMap T).map w').sum ≤ (l.map u).sum + a * (l.map v).sum + b * (l.map w).sum := by
  refine (sum_flatMap_le h).trans ?_
  clear h
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega

/-- Let a query in superposition take `A` gates in `Lq` layers and `B` more classical steps, and let
a classical query take `a` times its cost in more steps. -/
theorem translation_costs (T : Translation I I' W W' Q Q') (l : List (Instruction I W Q))
    {A Lq B a : ℕ} (slower : I.hashLayers ≤ Lq)
    (ask : ∀ k query answer, Light (T.ask k query answer) 0 0 (I.cost k + a * I.cost k))
    (queries : ∀ n registers, .queries n registers ∈ l →
      Light (T.queries n registers) (A * n) (Lq * min n 1) (n + B * n)) :
    let total (w : Instruction I W Q → ℕ) := (l.map w).sum
    let l' := l.flatMap T.instruction
    (l'.map gateCount).sum ≤ total plainGates + A * total queryCount ∧
    (l'.map classicalCost).sum ≤ total classicalCost + a * total askedCost + B * total queryCount ∧
    longestPhase layers 0 l' ≤ total plainLayers + Lq * total queryCount ∧
    I.hashLayers * longestPhase layers 0 l' ≤ Lq * longestPhase layers 0 l := by
  have each (i) (hi : i ∈ l) :
      ((T.instruction i).map gateCount).sum ≤ i.plainGates + A * i.queryCount + 0 * i.queryCount ∧
      ((T.instruction i).map classicalCost).sum ≤ i.classicalCost + a * i.askedCost + B * i.queryCount ∧
      ((T.instruction i).map layers).sum ≤ plainLayers i + Lq * i.queryCount + 0 * i.queryCount ∧
      (i ≠ .restart → .restart ∉ T.instruction i ∧
        I.hashLayers * ((T.instruction i).map layers).sum ≤ Lq * i.layers) := by
    rcases light_instruction T i with ⟨k, query, answer, rfl⟩ | ⟨n, registers, rfl⟩ | rfl | h
    · have h := ask k query answer
      exact ⟨h.gates.trans (Nat.zero_le _), h.steps, h.depth.trans (Nat.zero_le _),
        fun _ => ⟨h.coherent, Nat.mul_le_mul slower h.depth⟩⟩
    · have h := queries n registers hi
      exact ⟨h.gates.trans (by simp [queryCount]), h.steps,
        h.depth.trans ((Nat.mul_le_mul_left _ (min_le_left _ _)).trans (by simp [queryCount])),
        fun _ => ⟨h.coherent, (Nat.mul_comm ..).le.trans (Nat.mul_le_mul_right _
          (h.depth.trans ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_one _).le)))⟩⟩
    · exact ⟨Nat.zero_le _, le_rfl, Nat.zero_le _, fun h => (h rfl).elim⟩
    · obtain ⟨coherent, g, d, c⟩ := h
      unfold plainLayers
      exact ⟨by omega, by omega, by omega, fun _ => ⟨coherent, Nat.mul_le_mul slower (by omega)⟩⟩
  have gates := sum_flatMap_le₃ fun i hi => (each i hi).1
  have depth := sum_flatMap_le₃ fun i hi => (each i hi).2.2.1
  rw [Nat.zero_mul, Nat.add_zero] at gates depth
  exact ⟨gates, sum_flatMap_le₃ fun i hi => (each i hi).2.1,
    (longestPhase_le_sum 0).trans ((Nat.zero_add _).le.trans depth),
    longestPhase_flatMap_le rfl (fun i hi => (each i hi).2.2.2) (by simp)⟩

end ShannonKEM.KEM.Simulation
