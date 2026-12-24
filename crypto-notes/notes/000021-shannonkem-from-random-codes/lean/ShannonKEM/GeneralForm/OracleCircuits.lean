import ShannonKEM.GeneralForm.Probability
/-!
# Decoding with an attacker as a subroutine

A reduction is a Boolean circuit that runs the attacker many times.
-/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {ι κ B Ω : Type}

/-- A Boolean circuit with the output bits `κ`. It may call a subroutine, which reads the bits `B`
and returns one bit. The wires so far are named by `ι`, and each step adds one. -/
inductive OracleCircuit (B κ : Type) : Type → Type 1
  | out {ι : Type} : (κ → ι) → OracleCircuit B κ ι
  | gate {ι : Type} : (Bit → Bit → Bit) → ι → ι → OracleCircuit B κ (Option ι) → OracleCircuit B κ ι
  | call {ι : Type} : (B → ι) → OracleCircuit B κ (Option ι) → OracleCircuit B κ ι

/-- A gate costs 1, and a call costs `T`. -/
def OracleCircuit.cost (T : ℕ) : {ι : Type} → OracleCircuit B κ ι → ℕ
  | _, .out _ => 0
  | _, .gate _ _ _ p => p.cost T + 1
  | _, .call _ p => p.cost T + T

/-- The probability that the output is `y`, given the values on the wires. Each call of the
subroutine `box` draws fresh coins from `Ω`. -/
def OracleCircuit.hit (box : Ω → (B → Bit) → Prop) (y : κ → Bit) :
    {ι : Type} → OracleCircuit B κ ι → (ι → Bit) → ℚ
  | _, .out σ, x => ind (x ∘ σ = y)
  | _, .gate op a b p, x => p.hit box y fun o => o.elim (op (x a) (x b)) x
  | _, .call σ p, x => avg fun ω => p.hit box y fun o => o.elim (if box ω (x ∘ σ) then 1 else 0) x

/-- No circuit of cost at most `W` that calls `box`, at the cost `T` for each call, solves SD(n, r,
t) with probability at least 1/2. -/
def DecodingIsHardGiven (box : Ω → (B → Bit) → Prop) (T W n r t : ℕ) : Prop :=
  ∀ p : OracleCircuit B (Fin n) (Fin r × Option (Fin n)), p.cost T ≤ W →
    (avg fun H : Table (Fin r) (Fin n) => avg fun e : OfWeight (Fin n) t =>
      p.hit box e.1 fun (i, o) => o.elim (H i ⬝ᵥ e.1) (H i)) < 1 / 2

/-- The inequality √a ≤ √b + √c, stated with rational numbers only. -/
def SqrtLe (a b c : ℚ) : Prop :=
  ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → b ≤ x * x → c ≤ y * y → a ≤ (x + y) * (x + y)

end ShannonKEM
