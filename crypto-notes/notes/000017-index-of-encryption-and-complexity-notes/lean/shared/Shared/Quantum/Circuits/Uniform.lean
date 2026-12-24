import Shared.Quantum.Circuits.Measuring
import Shared.Quantum.Definitions.Efficient
import Shared.Complexity.PolyTime

/-! # Quantum polynomial time

It contains probabilistic polynomial time, and classical computations may precede and follow it. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity Cryptography
variable {N M α β : Type} {Y Z : α → Type} {n : ℕ}

/-! ## Circuits as data -/

theorem gateAt_ofFn (g : QGate) (w : Fin g.arity ↪ Fin n) : gateAt n g (List.ofFn fun i => (w i).val) = onWires w g.matrix := by
  have h : ∃ u : Fin g.arity ↪ Fin n, (List.ofFn fun i => (w i).val) = List.ofFn fun i => (u i).val := ⟨w, rfl⟩
  exact (dite_eq_left h).trans (congrArg (onWires · g.matrix)
    (Embedding.ext fun i => Fin.ext (congrFun (List.ofFn_injective h.choose_spec) i).symm))

theorem gateAt_cases (n : ℕ) (g : QGate) (l : List ℕ) : gateAt n g l = 1 ∨ ∃ w, gateAt n g l = onWires w g.matrix := by
  unfold gateAt
  split_ifs
  exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]

theorem codeOp_append (gate : N → QGate) (code code' : List (N × List ℕ)) :
    codeOp gate n (code ++ code') = codeOp gate n code' * codeOp gate n code := by
  induction code with
  | nil => exact (Matrix.mul_one _).symm
  | cons c code ih => rw [List.cons_append, codeOp, codeOp, ih, Matrix.mul_assoc]

theorem codeOp_singleton (gate : N → QGate) (c : N × List ℕ) : codeOp gate n [c] = gateAt n (gate c.1) c.2 := Matrix.one_mul _

theorem numberedGate_mem : ∀ k, numberedGate k ∈ standardGates
  | 0 => Or.inl (reversibleGates_subset not_mem_reversibleGates)
  | 1 => Or.inl (reversibleGates_subset cnot_mem_reversibleGates)
  | 2 => Or.inl (reversibleGates_subset toffoli_mem_reversibleGates)
  | 3 => Or.inl hadamard_mem_toffoliHadamard
  | k + 4 => by simpa only [numberedGate, Int.cast_natCast] using phase_mem_standardGates k

theorem isUnitary_codeOp {gate : N → QGate} (h : ∀ m, IsUnitary (gate m).matrix) : ∀ code, IsUnitary (codeOp gate n code)
  | [] => isUnitary_one
  | c :: code => IsIsometry.mul (isUnitary_codeOp h code) <| by
    obtain e | ⟨w, e⟩ := gateAt_cases n (gate c.1) c.2 <;> rw [e]
    exacts [isUnitary_one, IsIsometry.onWires (h _) w]

/-- The distribution of the output. -/
def QProgram.law (P : QProgram M α Y) (O : M → QGate) (hO : ∀ m, IsUnitary (O m).matrix) (a : α) : Law (Y a) :=
  ((isUnitary_codeOp (n := P.qubits a) (gate := Sum.elim numberedGate O)
    (Sum.rec (fun k => invertibleGates_standardGates.unitary _ (numberedGate_mem k)) hO) (P.code a)).isState_mulVec
    isState_zeros).law.map fun z => P.output a (List.ofFn z)

@[simp] theorem QProgram.pr_law (P : QProgram M α Y) (O : M → QGate) (hO) (a : α) (E : Y a → Prop) :
    (P.law O hO a).pr E = P.prob O a E := (Law.pr_map ..).trans (IsState.pr_law ..)

/-! ## Tossing coins -/

/-- The program that measures `coins a` qubits after a Hadamard gate on each. -/
def coinProgram (M : Type) (coins : α → ℕ) (output : ∀ a, List Bool → Y a) : QProgram M α Y :=
  ⟨coins, fun a => (List.range (coins a)).map fun i => (.inl 3, [i]), output⟩

theorem codeOp_hadamards (O : M → QGate) (n : ℕ) :
    codeOp (Sum.elim numberedGate O) n ((List.range n).map fun i => (.inl 3, [i])) = hadamardTransform (Fin n) := by
  obtain ⟨H, hH⟩ : ∃ H : Op (Fin 1 → Bool), QGate.hadamard.matrix = H := ⟨_, rfl⟩
  suffices all : ∀ m ≤ n, codeOp (Sum.elim numberedGate O) n ((List.range m).map fun i => (.inl 3, [i])) =
      qubitwise fun i : Fin n => if i.val < m then H else 1 from
    (all n le_rfl).trans (congrArg qubitwise (funext fun i => (ite_eq_left i.2).trans hH.symm))
  intro m hm
  induction m with
  | zero => exact qubitwise_one.symm
  | succ m ih =>
    have last : codeOp (Sum.elim numberedGate O) n [(.inl 3, [m])] = onWires (wire₁ ⟨m, hm⟩) H :=
      (codeOp_singleton _ _).trans ((gateAt_ofFn .hadamard (wire₁ (⟨m, hm⟩ : Fin n))).trans (congrArg _ hH))
    rw [List.range_succ, List.map_append, codeOp_append, ih (Nat.le_of_lt hm), List.map_singleton, last, onWires_wire₁,
      qubitwise_mul]
    refine congrArg qubitwise (funext fun ⟨i, hi⟩ => ?_)
    by_cases e : i = m
    · simp [e]
    · simp [e, show i < m + 1 ↔ i < m by omega]

theorem prob_coinProgram (coins : α → ℕ) (output : ∀ a, List Bool → Y a) (O : M → QGate) (a : α) (E : Y a → Prop) :
    (coinProgram M coins output).prob O a E = (unif (Fin (coins a) → Bool)).pr fun z => E (output a (List.ofFn z)) := by
  classical
  rw [pr_unif, ← outcomeProb_uniformKet, ← hadamardTransform_mulVec_zeros, ← codeOp_hadamards O]
  rfl

variable [Coded M] [Coded α] [Coded β] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)] {μ : ∀ a, Law (Y a)}

theorem isPolyTime_coinProgram {coins : α → ℕ} {output : ∀ a, List Bool → Y a} (hc : PolyTime coins)
    (ho : PolyTime fun p : α × List Bool => output p.1 p.2) : (coinProgram M coins output).IsPolyTime :=
  have code : PolyTime fun a => (List.range (coins a)).map fun i => ((.inl 3 : ℕ ⊕ M), [i]) := by polytime
  ⟨hc, code, ho⟩

/-- What a classical algorithm can sample, a quantum algorithm can sample. -/
theorem _root_.Cryptography.Samplable.qSamplable (h : Samplable μ) : QSamplable μ := by
  obtain ⟨coins, g, hc, hg : PolyTime fun p : Σ a, Str (coins a) => g p.1 p.2, e⟩ := h
  refine ⟨coinProgram _ coins fun a l => g a fun i => if l.getD i.val false then 1 else 0,
    isPolyTime_coinProgram hc (by polytime), fun a E => ?_⟩
  have left : ∀ c : F2, (if decide (c = 1) then 1 else 0) = c := by decide
  have right : ∀ b : Bool, decide ((if b then 1 else 0 : F2) = 1) = b := by decide
  let r : (Fin (coins a) → Bool) ≃ Str (coins a) := ⟨fun z i => if z i then 1 else 0, fun x i => decide (x i = 1),
    fun z => funext fun i => right (z i), fun x => funext fun i => left (x i)⟩
  rw [prob_coinProgram, e, ← law_equiv r, _root_.pr_law]
  exact Law.pr_congr _ fun z => by simp [r]

theorem _root_.Cryptography.PPT.qpt {f : ∀ a, Z a → Law (Y a)} (h : PPT f) : QPT f := Samplable.qSamplable h

theorem inBQPWith_of_inBPP (O : M → QGate) {A : PromiseProblem α} (h : A.InBPP) : InBQPWith O A := by
  classical
  obtain ⟨V, c, hV, yes, no⟩ := h
  have prob (a : α) : (coinProgram M (fun a => poly c (codeLength a)) fun a r => decide ((a, r) ∈ V)).prob O a (· = true) =
      coinProb (poly c (codeLength a)) fun r => (a, r) ∈ V := by
    rw [prob_coinProgram, Law.pr_congr _ fun _ => decide_eq_true_iff, pr_unif', coinProb]
    exact congrArg _ (by simp)
  exact ⟨_, isPolyTime_coinProgram (coins := fun a => poly c (codeLength a)) (output := fun a r => decide ((a, r) ∈ V))
    (by polytime) (by polytime), fun a ha => (yes a ha).trans (prob a).ge, fun a ha => (prob a).le.trans (no a ha)⟩

theorem BPP_subset_BQP : BPP ⊆ BQP := fun _ => inBQPWith_of_inBPP _

/-! ## Classical computations before and after -/

protected theorem QSamplable.comp (h : QSamplable μ) {f : β → α} (hf : PolyTime f) : QSamplable fun b => μ (f b) := by
  obtain ⟨⟨qubits, code, output⟩, ⟨hq : PolyTime qubits, hc : PolyTime code,
    ho : PolyTime fun p : α × List Bool => output p.1 p.2⟩, e⟩ := h
  have hq' : PolyTime fun b => qubits (f b) := by polytime
  have hc' : PolyTime fun b => code (f b) := by polytime
  have ho' : PolyTime fun p : β × List Bool => output (f p.1) p.2 := by polytime
  exact ⟨⟨fun b => qubits (f b), fun b => code (f b), fun b => output (f b)⟩, ⟨hq', hc', ho'⟩, fun b => e (f b)⟩

protected theorem QSamplable.map (h : QSamplable μ) {g : ∀ a, Y a → Z a} (hg : Efficient g) :
    QSamplable fun a => (μ a).map (g a) := by
  obtain ⟨⟨qubits, code, output⟩, ⟨hq, hc, ho : PolyTime fun p : α × List Bool => output p.1 p.2⟩, e⟩ := h
  replace hg : PolyTime fun p : Σ a, Y a => g p.1 p.2 := hg
  have ho' : PolyTime fun p : α × List Bool => g p.1 (output p.1 p.2) := by polytime
  exact ⟨⟨qubits, code, fun a l => g a (output a l)⟩, ⟨hq, hc, ho'⟩, fun a E => e a fun y => E (g a y)⟩

end Shared.Quantum
