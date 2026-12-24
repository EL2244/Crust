import Shared.Cryptography.Efficient
import Shared.Quantum.Circuits.Attackers

/-! What classical and quantum circuits have in common. The solver is built once, for both. -/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography

/-- A kind of circuit with classical inputs and outputs. `Has f s` says that the randomized function `f` has a circuit of size `s`.
The constants leave room for the cost of copying wires in a quantum circuit. -/
structure CircuitModel : Type 1 where
  Has : ∀ {X Y : Type} [Bits X] [Bits Y], (X → Law Y) → ℕ → Prop
  mono {X Y : Type} [Bits X] [Bits Y] {f : X → Law Y} {s t : ℕ} : Has f s → s ≤ t → Has f t
  /-- A Boolean circuit with coins can be run. -/
  ofClassical {X Y : Type} [Bits X] [Bits Y] {f : X → Law Y} {s : ℕ} : HasRandomCirc f s → Has f (13 * s + 4 * len X + 2 * len Y)
  /-- One circuit can be run on the output of another. -/
  bind {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {f : X → Law Y} {g : Y → Law Z} {s t : ℕ} :
    Has f s → Has g t → Has (fun x => (f x).bind g) (s + t + 2 * len Y)
  /-- The second circuit may also see the input of the first. -/
  andThen {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {f : X → Law Y} {g : X × Y → Law Z} {s t : ℕ} :
    Has f s → Has g t → Has (fun x => (f x).bind fun y => g (x, y)) (s + t + 4 * len X + 2 * len Y)
  /-- Independent copies of a test can be run side by side. -/
  copies {X : Type} [Bits X] {f : X → Law F2} {s : ℕ} (ι : Type) [Fintype ι] :
    Has f s → Has (fun x : ι → X => Law.pi fun i => f (x i)) (Fintype.card ι * (s + 4 * len X + 2))

/-- The same circuits, with sizes counted in units of `S + 1`. A circuit of size `S` then costs one unit. -/
def CircuitModel.inUnits (M : CircuitModel) (S : ℕ) : CircuitModel where
  Has f s := M.Has f (s * (S + 1))
  mono h le := M.mono h (Nat.mul_le_mul_right _ le)
  ofClassical h := M.mono (M.ofClassical h) (Nat.le_mul_of_pos_right _ S.succ_pos)
  bind hf hg := M.mono (M.bind hf hg) (by simp only [add_mul, mul_add]; omega)
  andThen hf hg := M.mono (M.andThen hf hg) (by simp only [add_mul, mul_add]; omega)
  copies ι _ h := M.mono (M.copies ι h) (by rw [mul_assoc]; gcongr; simp only [add_mul, mul_add]; omega)

end WorstCaseEquivalence
