import EitherKEM.Definitions.Scheme
/-!
# Counting an attacker's queries, and the bounds of Part III

The main theorem does not depend on this file. It is needed only to state the two theorems from which the main theorem
follows.
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM
open OneInstance (ℓB)
variable {I : QuantumInterface} {W Q In Out : Type}

-- What one instruction adds to each count.
namespace Count

def steps : Instruction I W Q → ℕ
  | .classical (.ask ..) => 0
  | i => i.classicalCost

def hashes : Instruction I W Q → ℕ
  | .classical (.ask k ..) => if k = I.hash then 1 else 0
  | _ => 0

def decapsulations : Instruction I W Q → ℕ
  | .classical (.ask k ..) => if k = I.hash then 0 else 1
  | _ => 0

def superpositions : Instruction I W Q → ℕ
  | .queries n _ => n
  | _ => 0

end Count

/-- What a program uses. -/
structure Usage where
  /-- Its classical cost, apart from queries. -/
  steps : ℕ
  /-- Its classical hash queries. -/
  N : ℕ
  /-- Its decapsulation queries. -/
  Nd : ℕ
  /-- Its hash queries in superposition. -/
  Q : ℕ
  /-- The query depth: the greatest number of rounds of such queries in one coherent phase. -/
  Δ : ℕ
  /-- Its quantum gates and its depth. -/
  (g D : ℕ)

/-- The usage of a program, counted from its instructions. -/
def usage (E : QuantumProgram I In Out) : Usage where
  steps := (E.instructions.map Count.steps).sum
  N := (E.instructions.map Count.hashes).sum
  Nd := (E.instructions.map Count.decapsulations).sum
  Q := (E.instructions.map Count.superpositions).sum
  Δ := longestPhase (fun i => min 1 (Count.superpositions i)) 0 E.instructions
  g := E.gates
  D := E.depth

/-- A bound on her chance of noticing a change to the oracles that affects each fixed query with probability `p`.
It takes the place of the paper's `Z p / 2`. It is linear in `p` for a classical attacker, and weaker than the paper's
bound for a quantum one. -/
def Usage.notices (u : Usage) (p : ℝ) : ℝ := 4 * (u.N + u.Nd + u.Q) * p + √(32 * u.Δ * u.Q * p)

/-- Beyond what `e` uses, `b` uses a fixed setup, and `τ` classical steps and `ν` classical hash queries for each of `J`
challenges and for each decapsulation query. -/
structure Usage.Stages (b e : Usage) (J τ ν : ℕ) : Prop where
  steps : b.steps ≤ e.steps + τ * (e.Nd + J) + 2 ^ 56
  hashes : b.N ≤ e.N + ν * (e.Nd + J) + 2 ^ 31
  rest : b.Nd ≤ e.Nd ∧ b.Q ≤ e.Q ∧ b.Δ ≤ e.Δ ∧ b.g ≤ e.g ∧ b.D ≤ e.D

/-- The small terms of Theorem 10.4, for keys of `κ` bits and a component that fails with probability `δ`. -/
def Usage.combinerError (u : Usage) (κ J : ℕ) (δ : ℝ) : ℝ :=
  let ε : ℝ := 1 / 2 ^ κ + 1 / 2 ^ 320
  2 * J * δ + 4 * J ^ 2 * ε + 12 * u.notices (J * ε)

namespace Level
variable (L : Level)

/-- An attacker on the LWE component alone. Her hint is its secret ζ. -/
abbrev LWEAttacker (J : ℕ) : Type 1 :=
  QuantumProgram (EitherKEM.queries L.code L.CiphertextPosition₂ Unit hashGates L.d)
    (EitherKEM.Input L.code L.KeyPosition₂ (Fin 320) L.CiphertextPosition₂ J) Unit

/-- Her advantage in the game of Definition 9.1. -/
def Implementation.lweAdvantage {L : Level} (X : L.Implementation) {J : ℕ} (B : L.LWEAttacker J) : ℝ :=
  X.lweKEM.advantage (fun H σ _ => X.lweKEM.ζ H σ) B.accepts

/-- The loss Φ of the hybrid argument, equation (11.1). -/
def Φ (J : ℕ) : ℝ := L.lwe.ρ ^ L.lwe.ℓ * (L.ℓA + ℓB * √J) ^ 2 * L.lwe.Λ

/-- What it costs the solver to run the attacker once. -/
def Trun (u : Usage) (J : ℕ) : ℕ := u.steps + 2 ^ 21 * u.N + 2 ^ 42 * u.g + 3 * L.d * (u.Nd + J) + 2 ^ 56

/-- The bound of Theorem 11.5. Here ω stands for solving LWE and α for guessing a message. The first term is the
classical bound, and the second vanishes without queries in superposition. The third is for decryption failures. -/
def lweBound (u : Usage) (J W : ℕ) : ℝ :=
  let ω := √(L.Φ J * L.Trun u J / W)
  let α := √(4 * L.lwe.ρ ^ L.lwe.ℓ * J / 2 ^ L.lwe.m)
  (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 + √(8 * u.Δ) * (α * √u.Q + ω) +
    4 * u.notices L.δ₂ + 6 * u.notices (1 / 2 ^ 300) + 1 / 2 ^ 270

end Level
end EitherKEM
