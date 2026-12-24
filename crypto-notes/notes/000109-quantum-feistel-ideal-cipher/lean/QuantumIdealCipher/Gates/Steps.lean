import QuantumIdealCipher.Gates.EfficientOperators
import QuantumIdealCipher.TestCircuits.Operators

/-! # The gates for one step of a test circuit

A step is a classical reversible computation, between two layers of Hadamard gates if it tests for uniformity. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
open scoped Kronecker

theorem controlled_basisMap_eq {X Z : Type} [DecidableEq X] [DecidableEq Z] (f : X → Z → Z) :
    (controlled fun x => basisMap (f x)) = basisMap fun p : X × Z => (p.1, f p.1 p.2) := by
  ext ⟨x, z⟩ ⟨x', z'⟩
  by_cases same : x = x' <;> simp [basisMap_apply, controlled_apply, same]

namespace EfficientOp
variable {α : Type} {e : α → Complexity.Tree} {F X C W : α → Type} {O : ∀ a, F a → QGate} {n : α → ℕ}

/-- One Hadamard gate. -/
theorem hadamard : EfficientOp e O True (fun _ _ => hadamardBit) fun _ => 0 := by
  have toBool : PEmbedding e fun _ (c : F2) => decide (c = 1) :=
    .of_inverse (fun _ b => if b = true then 1 else 0) fun _ => by decide
  have onto : ∀ z : Fin 1 → Bool, ∃ c : F2, (fun _ => decide (c = 1)) = z := by decide
  refine .gate (some 3) (by simp) (w := fun _ => 1) (.const 1) (G := fun _ _ => QGate.hadamard.matrix)
    (fun _ _ => rfl) (bits := fun _ (c : F2) _ => decide (c = 1)) (PLayout.bool.format.comp toBool) (.const _)
    fun _ _ => mul_basisMap_eq (by decide) (fun y x => ?_) fun z _ _ => onto z
  rcases F2.eq_zero_or_one y with rfl | rfl <;> rcases F2.eq_zero_or_one x with rfl | rfl <;>
    simp [hadamardBit, oneQubit, neg_div]

variable [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, DecidableEq (W a)]

/-- A Hadamard gate on every qubit of polynomially many words. -/
theorem fourier (hW : Listed e W) (hn : PTime e n) :
    EfficientOp e O True (fun a _ => (QuantumIdealCipher.fourier (n a) : Op (W a → Word (n a)))) fun _ => 0 :=
  .tensorPi (U := fun a => Shared.Quantum.tensorPi fun _ : Fin (n a) => hadamardBit) hW (by ptime)
    (.tensorPi (U := fun _ => hadamardBit) (by ptime) (.const _) hadamard)

variable [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  [∀ a, Coded (C a)] [∀ a, Fintype (C a)] [∀ a, DecidableEq (C a)]

/-- A step is efficient if its effect on the basis of its tests is computed, and undone, in polynomial time. The step
may depend on a further register `X`, as long as its kind does not. -/
theorem step {S : ∀ a, X a → Step (C a) (W a)} (hX : Stored e X) (hC : Stored e C) (hW : Listed e W) (hn : PTime e n)
    {uniformity : α → Prop} (decided : PDec e uniformity) (kind : ∀ a x, (S a x).kind = .uniformity ↔ uniformity a)
    (run : PEmbedding e fun a (p : X a × C a × (W a → Word (n a))) => (p.1, (S a p.1).classical (n a) p.2)) :
    EfficientOp e O True (fun a _ => controlled fun x => (S a x).op (n a)) fun _ => 0 := by
  classical
  have layer := ((EfficientOp.ite (O := O) decided (fourier hW hn) (one (by ptime))).one_kronecker hC).one_kronecker hX
  have computation := EfficientOp.classical (O := O) (quantum := True) run layer.input layer.input
  refine ((layer.comp computation).comp layer).congr (fun a _ => ?_) (by simp)
  have basis (x) : (S a x).kind.basis (n a) =
      if uniformity a then (QuantumIdealCipher.fourier (n a) : Op (W a → _)) else 1 := by
    simp only [← kind a x]
    cases (S a x).kind <;> simp [TestKind.basis]
  rw [← controlled_basisMap_eq fun x => (S a x).classical (n a), ← controlled_const (α := X a), controlled_mul,
    controlled_mul]
  simp only [Step.op_eq, basis, Matrix.mul_assoc]

end EfficientOp
end QuantumIdealCipher
