import QuantumIdealCipher.Gates.Calls
import QuantumIdealCipher.Gates.Dice
import QuantumIdealCipher.Background.Renaming

/-! # From efficient operators to a simulator made of circuits

If a call is an efficient operator, and the first state of the memory can be prepared to within `ε`, then the circuits
form a simulator that no algorithm tells from the original with advantage above `ε`. There are three steps from the
original to the circuits. Junk is put beside the memory, which changes nothing. The first state is replaced by the one
that is prepared, which costs `ε`. And the memory is written on qubits, which again changes nothing. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
open scoped Kronecker

namespace Junk
variable {Q R M J : Type} [Fintype M] [DecidableEq M]

/-- Puts a register in the state `χ` beside the memory. -/
def attach (M : Type) [DecidableEq M] (χ : Ket J) : Matrix (M × J) M ℂ := of fun p m => if p.1 = m then χ p.2 else 0

/-- A call that leaves the junk alone. -/
def ignore (J : Type) [DecidableEq J] (U : Op (Q × M)) : Op (Q × M × J) :=
  (U ⊗ₖ (1 : Op J)).submatrix (Equiv.prodAssoc Q M J).symm (Equiv.prodAssoc Q M J).symm

theorem attach_mulVec (χ : Ket J) (ψ : Ket M) : attach M χ *ᵥ ψ = tensor ψ χ := by
  funext p
  simp [attach, mulVec, dotProduct, mul_comm]

variable [Fintype J]

theorem isIsometry_attach {χ : Ket J} (h : IsState χ) : IsIsometry (attach M χ) :=
  isIsometry_of_normSq fun ψ => by rw [attach_mulVec, normSq_tensor, h, mul_one]

variable [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [DecidableEq J]

theorem isUnitary_ignore {U : Op (Q × M)} (h : IsUnitary U) : IsUnitary (ignore J U) :=
  isUnitary_reindex (h.kronecker isUnitary_one) _

theorem attach_ignore (χ : Ket J) (U : Op (Q × M)) :
    (1 : Op Q) ⊗ₖ attach M χ * U = ignore J U * (1 : Op Q) ⊗ₖ attach M χ := by
  ext y x
  simp [Matrix.mul_apply, Fintype.sum_prod_type, attach, ignore, Matrix.one_apply, mul_comm]

/-- An isometry between two memories that commutes with the calls changes no probability. -/
theorem probAgainst_beside {S S' : StatefulOracle Q} {Γ : Matrix S'.Memory S.Memory ℂ} (hΓ : IsIsometry Γ)
    (start : Γ *ᵥ S.start = S'.start) (call : ∀ t, (1 : Op Q) ⊗ₖ Γ * S.call t = S'.call t * (1 : Op Q) ⊗ₖ Γ)
    (O : Op R) (D : QueryAlgorithm (Q ⊕ R) Bool) (E) :
    D.probAgainst (S'.beside O) E = D.probAgainst (S.beside O) E := by
  refine D.probAgainst_of_intertwines (S := S.beside O) (S' := S'.beside O) hΓ start (fun t => ?_) E
  ext ⟨y | y, m'⟩ ⟨x | x, m⟩
  · simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, either, Matrix.one_apply] using
      congrFun₂ (call t) (y, m') (x, m)
  all_goals simp [Matrix.mul_apply, Fintype.sum_prod_type, either, Matrix.one_apply, mul_comm]

/-- A small change in the first state of the memory changes all probabilities little. -/
theorem abs_probAgainst_sub_le {φ ψ : Ket M} {call : ℕ → Op (Q × M)} (unitary : ∀ t, IsUnitary (call t))
    (hφ : IsState φ) (hψ : IsState ψ) (D : QueryAlgorithm Q Bool) (E) :
    |D.probAgainst ⟨M, φ, call⟩ E - D.probAgainst ⟨M, ψ, call⟩ E| ≤ ‖φ - ψ‖₂ := by
  have run := isUnitary_evolve (fun s => ((D.step_isUnitary s).kronecker isUnitary_one).mul (unitary s).onOuter)
  refine (abs_outcomeProb_sub_le (D.jointState_isState (S := ⟨M, φ, call⟩) ⟨hφ, unitary⟩ _)
    (D.jointState_isState (S := ⟨M, ψ, call⟩) ⟨hψ, unitary⟩ _) _).trans_eq ?_
  simp only [QueryAlgorithm.jointState]
  rw [← mulVec_sub, (run _).norm₂_mulVec, ← tensor_sub_right, ← sq_eq_sq₀ (norm₂_nonneg _) (norm₂_nonneg _), norm₂_sq,
    normSq_tensor, D.start_isState, one_mul, norm₂_sq]

/-- So a memory may as well start in a state that is close to the right one, beside some junk. -/
theorem abs_probAgainst_ignore_sub_le {U : Op (Q × M)} {O : Op R} (hU : IsUnitary U) (hO : IsUnitary O)
    {φ : Ket (M × J)} {ψ : Ket M} {χ : Ket J} (hφ : IsState φ) (hψ : IsState ψ) (hχ : IsState χ)
    (D : QueryAlgorithm (Q ⊕ R) Bool) (E) :
    |D.probAgainst (.beside ⟨M × J, φ, fun _ => ignore J U⟩ O) E - D.probAgainst (.beside ⟨M, ψ, fun _ => U⟩ O) E| ≤
      ‖φ - tensor ψ χ‖₂ := by
  have valid : StatefulOracle.IsValid ⟨M × J, φ, fun _ => ignore J U⟩ := ⟨hφ, fun _ => isUnitary_ignore hU⟩
  rw [← probAgainst_beside (S := ⟨M, ψ, fun _ => U⟩) (S' := ⟨M × J, tensor ψ χ, fun _ => ignore J U⟩)
    (isIsometry_attach hχ) (attach_mulVec ..) fun _ => attach_ignore ..]
  exact abs_probAgainst_sub_le (valid.beside hO).call_isUnitary hφ (hψ.tensor hχ) D E

end Junk

/-- The circuits `S` form a simulator that no algorithm tells from `T` with advantage above `ε`, for any oracle `f` and
whatever second oracle the algorithm has. -/
structure CircuitSimulator.Imitates {Q X Y : Type} [Fintype Q] [DecidableEq Q] [Layout Q] [Layout X] [Layout Y]
    [AddCommGroup Y] (S : CircuitSimulator) (T : (X → Y) → StatefulOracle Q) (queries : ℕ) (ε : ℝ) : Prop where
  uses : S.prepare.Uses 4 ∧ S.call.Uses 4
  prepare_queries : S.prepare.queries = 0
  call_queries : S.call.queries = queries
  valid : ∀ f : X → Y, (S.withOracle (Q := Q) f).IsValid
  close : ∀ f {R : Type} [Fintype R] [DecidableEq R] {O : Op R}, IsUnitary O → ∀ D : QueryAlgorithm (Q ⊕ R) Bool,
    |D.probAgainst ((S.withOracle f).beside O) (· = true) - D.probAgainst ((T f).beside O) (· = true)| ≤ ε

/-- Enough qubits keep the values apart. -/
theorem Format.pad_injective {α : Type} {e : α → Complexity.Tree} {Z : α → Type} [∀ a, Coded (Z a)]
    {write : ∀ a, Z a → List Bool} (h : Format e write) {a : α} {m : ℕ} (room : ∀ z, (write a z).length ≤ m) :
    Function.Injective fun z => pad m (write a z) := fun x y same =>
  h.eq_of_append_eq ((ofFn_pad (room x)).symm.trans ((congrArg List.ofFn same).trans (ofFn_pad (room y))))

variable {α : Type} [Coded α] {Q X Y M : α → Type} [∀ a, Layout (X a)] [∀ a, Layout (Y a)] [∀ a, AddCommGroup (Y a)]
  [∀ a, Coded (Q a)] [∀ a, Fintype (Q a)] [∀ a, DecidableEq (Q a)] [∀ a, Layout (Q a)]
  [∀ a, Coded (M a)] [∀ a, Fintype (M a)] [∀ a, DecidableEq (M a)]

open Junk in
/-- **Simulators with efficient calls are made of circuits.** -/
theorem exists_circuitSimulator {call : ∀ a, (X a → Y a) → Op (Q a × M a)} {start : ∀ a, Ket (M a)}
    {queries k fixed : α → ℕ} (layout : CallLayout enc Q X Y fixed)
    (efficient : EfficientOp enc (fun _ f => queryGate f) True call queries) (unitary : ∀ a f, IsUnitary (call a f))
    (keeps : ∀ a f, KeepsStart (fixed a) (call a f))
    (prepared : Prepared enc (fun a (f : X a → Y a) => queryGate f) start k) (state : ∀ a, IsState (start a)) :
    ∃ S : α → CircuitSimulator, CircuitSimulator.Generated S ∧
      ∀ a, (S a).Imitates (fun f => ⟨M a, start a, fun _ => call a f⟩) (queries a) (1 / 2 ^ k a) := by
  obtain ⟨J, _, _, _, φ, hJ, prepares, close⟩ := prepared
  have ⟨hQ, _, hfixed, _, _⟩ := layout
  have hwidth := hQ.width
  have memory : Stored enc fun a => M a × J a := prepares.output
  have calls : EfficientOp enc (fun _ f => queryGate f) True (fun a f => ignore (J a) (call a f)) queries :=
    (efficient.kronecker_one hJ).rename (fun _ y => ((y.1, y.2.1), y.2.2)) (fun _ y => (y.1.1, y.1.2, y.2))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (hQ.stored.prod memory)
  -- Between calls the memory is written behind some clean qubits, and during a call behind the caller's register.
  have resting := memory.format.indent hwidth
  have working := hQ.format.append memory.format
  obtain ⟨length, hlength, short⟩ := resting.exists_bound
  obtain ⟨prepare, size, hprepare, hsize, prepares⟩ := prepares.written (.nothing (.const ()) fun _ _ => rfl) resting
  obtain ⟨code, size', hcode, hsize', calls⟩ := calls.written working working
  refine ⟨fun a => ⟨size a + size' a + width (Q a) + length a, prepare a, (code a).called (fixed a) (width (Q a))⟩,
    PTime.polyTime (by dsimp only; ptime), fun a => ?_⟩
  dsimp only
  generalize enough : size a + size' a + width (Q a) + length a = m
  let write := basisMap fun z : M a × J a => pad m (List.replicate (width (Q a)) false ++ encode z)
  have isometry : IsIsometry write := isIsometry_basisMap (resting.pad_injective fun z => (short a z).trans (by omega))
  have starts (f : X a → Y a) : write *ᵥ φ a = (prepare a).op f *ᵥ zeros := by
    have carries := (prepares a).carries f m (by omega)
    rw [Code.Carries, mul_basisMap] at carries
    rw [zeros, mulVec_ket]
    exact funext fun y => (congrFun₂ carries y ()).symm
  have commutes (f : X a → Y a) := layout.op_called (inp := encode) (out := encode) (by omega)
    ((calls a).carries f m (by omega)) fun _ _ ne => keeps a f _ _ (left_ne_zero_of_mul ne)
  obtain ⟨hφ, χ, hχ, near⟩ := close a
  refine ⟨⟨(prepares a).uses, (calls a).uses.called _ _⟩, (prepares a).queries_eq,
    (Code.queries_called ..).trans (calls a).queries_eq, fun f => ?_, ?_⟩
  · exact ⟨(congrArg IsState (starts f)).mp (isometry.isState_mulVec hφ),
      fun _ => layout.isUnitary_called (m := m) (by omega) _ f⟩
  intro f R _ _ O hO D
  rw [probAgainst_beside (S := ⟨_, φ a, fun _ => ignore (J a) (call a f)⟩)
    (S' := CircuitSimulator.withOracle ⟨m, prepare a, (code a).called (fixed a) (width (Q a))⟩ f) isometry (starts f)
    fun _ => (commutes f).symm]
  exact (abs_probAgainst_ignore_sub_le (unitary a f) hO hφ (state a) hχ D _).trans near

end QuantumIdealCipher
