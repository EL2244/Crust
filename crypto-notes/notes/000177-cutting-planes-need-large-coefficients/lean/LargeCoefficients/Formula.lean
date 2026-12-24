import LargeCoefficients.Circuit
import Shared.ProofSystems.CNF
import Shared.Complexity.Definitions.Encoding
/-!
# The formula (Definition 5.1)

The formula evaluates a circuit twice, on words of `K` bits. It claims that the first output is at least `T` and the
second is less, although every input bit that is 1 in the first is also 1 in the second.
-/
noncomputable section
namespace LargeCoefficients
open ProofSystems Complexity

/-! ## Arithmetic in clauses -/

/-- A tuple of variables that stands for a number, the least significant bit first. -/
abbrev Word (V : Type) (K : ℕ) := Fin K → V

section
variable {V : Type} {K : ℕ}

/-- The conjunction of a family of CNFs. -/
def conj {α : Type} [Finite α] [Coded α] (Φ : α → CNF V) : CNF V := (allOf α).flatMap Φ

/-- The fourteen clauses for `s = a ⊕ b ⊕ c` and `d = maj(a, b, c)`: seven, and the same with all variables negated. -/
def fullAdder (a b c s d : V) : CNF V := conj fun t : Bool =>
  [[(a, t), (b, t), (d, !t)], [(a, t), (b, !t), (c, !t), (s, !t)],
   [(b, t), (c, t), (d, !t)], [(b, t), (c, !t), (a, !t), (s, !t)],
   [(c, t), (a, t), (d, !t)], [(c, t), (a, !t), (b, !t), (s, !t)],
   [(a, t), (b, t), (c, t), (s, !t)]]

/-- `[A + B = S]`, with the carries `d`. -/
def adder (A B S : Word V K) (d : Word V (K + 1)) : CNF V :=
  [[(d 0, false)], [(d (Fin.last K), false)]] ++ conj fun i => fullAdder (A i) (B i) (d i.castSucc) (S i) (d i.succ)

/-- `A = 0` if the variable `σ` has the value `t`. -/
def zeroIf (σ : V) (t : Bool) (A : Word V K) : CNF V := conj fun i => [[(σ, !t), (A i, false)]]

/-- `A = n`. -/
def constant (A : Word V K) (n : ℕ) : CNF V := conj fun i => [[(A i, n.testBit i)]]

/-- The words have only `b` bits, and every bit that is 1 in `P` is 1 in `Q`. -/
def bitwiseLE (b : ℕ) (P Q : Word V K) : CNF V := conj fun i : Fin K =>
  if i < b then [[(P i, false), (Q i, true)]] else [[(P i, false)], [(Q i, false)]]

end

/-! ## The variables -/

/-- The words that belong to a gate: its value, the differences `A'` and `B'` between it and its two arguments, the
carries of two additions, and the variable `σ` that selects an argument. -/
inductive Register
  | value | difference (side : Bool) | carry (side : Bool) | selector
deriving DecidableEq, Fintype

/-- A variable is a bit of a register. The register belongs to the first (`false`) or second (`true`) half, and there to an
input, to a gate, or (`none`) to the final comparison. Bits that are not needed occur in no clause. -/
abbrev Var (ι Γ : Type) (K : ℕ) := Bool × Option (ι ⊕ Γ) × Register × Fin (K + 1)

namespace Var
variable {ι Γ : Type} (K : ℕ) (half : Bool) (g : Option (ι ⊕ Γ))

def value : Word (Var ι Γ K) K := fun i => (half, g, .value, i.castSucc)
def difference (side : Bool) : Word (Var ι Γ K) K := fun i => (half, g, .difference side, i.castSucc)
def carry (side : Bool) : Word (Var ι Γ K) (K + 1) := fun i => (half, g, .carry side, i)
def selector : Var ι Γ K := (half, g, .selector, 0)

end Var

/-! ## The clauses -/

namespace NumberCircuit
variable {ι Γ : Type} (C : NumberCircuit ι Γ) (K : ℕ)

/-- A maximum is at least each argument and equals the selected one, and dually for a minimum. -/
def gateClauses (half : Bool) (g : Γ) : CNF (Var ι Γ K) :=
  let A side := Var.value K half (some (C.arg g side))
  let S := Var.value K half (some (.inr g))
  let A' := Var.difference K half (some (.inr g))
  let d := Var.carry K half (some (.inr g))
  let σ := Var.selector K half (some (.inr g))
  match C.op g with
  | .add => adder (A false) (A true) S (d false)
  | .max => conj fun side => adder (A side) (A' side) S (d side) ++ zeroIf σ side (A' side)
  | .min => conj fun side => adder S (A' side) (A side) (d side) ++ zeroIf σ side (A' side)

/-- The first output is at least `T`, and the second is at most `T - 1`. -/
def outputClauses (T : ℕ) : CNF (Var ι Γ K) :=
  let U half := Var.value K half none
  let U' half := Var.difference K half none false
  let d half := Var.carry K half none false
  let out half := Var.value K half (some C.out)
  constant (U false) T ++ adder (U false) (U' false) (out false) (d false) ++
  constant (U true) (T - 1) ++ adder (out true) (U' true) (U true) (d true)

/-- The clauses of an input, which has `b` bits, or of a gate. -/
def nodeClauses (b : ℕ) : ι ⊕ Γ → CNF (Var ι Γ K)
  | .inl i => bitwiseLE b (Var.value K false (some (.inl i))) (Var.value K true (some (.inl i)))
  | .inr g => conj fun half => C.gateClauses K half g

def formula [Finite ι] [Coded ι] [Finite Γ] [Coded Γ] (b T : ℕ) : CNF (Var ι Γ K) :=
  conj (C.nodeClauses K b) ++ C.outputClauses K T

end NumberCircuit
end LargeCoefficients
