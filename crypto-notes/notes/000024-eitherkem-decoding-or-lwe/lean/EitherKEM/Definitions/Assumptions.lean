import EitherKEM.Definitions.Scheme
/-!
# The assumptions

Each says that no program of a given cost solves one random instance of a search problem half of the time. The two
about decoding are ShannonKEM's. The two about LWE are Assumption 9.2, for the programs of ShannonKEM's Lean model.
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM
open ShannonKEM (Bits)

/-- A quantum LWE solver has a random function of its own, whose inputs have three blocks. -/
abbrev randomFunction : QuantumInterface where
  Kind := Unit
  Query _ := Fin (3 * 1088)
  Answer _ := Fin 1088
  cost _ := 3 * hashGates
  hash := ()
  hashLayers := 3 * 194

namespace Level
variable (L : Level)

/-- The positions of an instance `(A₀, A₀ s + e)`. -/
abbrev LWEInstance : Type := (Fin L.lwe.r₀ × Fin L.lwe.n₀ ⊕ Fin L.lwe.r₀) × Fin 13

/-- The positions of its secret `s`. -/
abbrev LWESecret : Type := Fin L.lwe.n₀ × Fin 13

/-- The success probability of an algorithm that outputs `s` on the instance `x` with probability `outputs x s`.
The matrix is uniform, and the entries of `s` and `e` are independent and centered binomial. -/
def lweSuccess (outputs : Bits L.LWEInstance → Bits L.LWESecret → ℝ) : ℝ :=
  L.lwe.lwe.planted.ex fun ((A₀, b), s) => outputs (pack ((fun (i, j) => A₀ i j) ⧺ b)) (pack s)

/-- No classical program of cost `W` solves LWE with probability 1/2. -/
def LWEIsHard (W : ℕ) : Prop :=
  ∀ M : ClassicalProgram noQueries L.LWEInstance L.LWESecret, M.cost ≤ W →
    L.lweSuccess (fun x s => if M.eval x = s then 1 else 0) < 1 / 2

/-- Nor does a quantum program of cost `W`, in any depth. Each of its gates costs 2^12, which is what the paper's solver
pays to issue one. -/
def LWEIsQuantumHard (W : ℕ) : Prop :=
  ∀ M : QuantumProgram randomFunction L.LWEInstance L.LWESecret, M.classicalCost + 2 ^ 12 * M.gates ≤ W →
    L.lweSuccess (fun x s => (unif (Bits (Fin (3 * 1088)) → Bits (Fin 1088))).ex fun R => M.prob (fun _ => R) x s)
      < 1 / 2

/-- Decoding or LWE is classically hard, and the secrets of that component are not given away. -/
def EitherIsHard (W : AssumedCosts) (exposed : Set Part) : Prop :=
  (L.decoding.IsHard (2 ^ W.decoding) ∧ .shannon ∉ exposed) ∨ (L.LWEIsHard (2 ^ W.lwe) ∧ .lwe ∉ exposed)

/-- The same for quantum computers. ShannonKEM's assumption depends on the attacker's depth limit `D`. -/
def EitherIsQuantumHard (W : AssumedCosts) (exposed : Set Part) (D : ℕ) : Prop :=
  (W.codes.Assumption W.margin D ∧ .shannon ∉ exposed) ∨ (L.LWEIsQuantumHard (2 ^ W.quantumLWE) ∧ .lwe ∉ exposed)

end Level
end EitherKEM
