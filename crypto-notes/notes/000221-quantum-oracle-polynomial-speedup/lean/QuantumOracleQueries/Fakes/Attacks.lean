import QuantumOracleQueries.Fakes.Conditioning

/-!
# What Eve needs to know about a quantum attack

She can run it to the end, or stop it at a random query and see where it is looking. The only fact about quantum mechanics
that her analysis uses is the hybrid argument, inequality (5.1): an attack notices a change in the oracle only where it looks.
-/

noncomputable section
namespace QuantumOracleQueries

/-- A quantum attack on a fixed input, with an oracle `X → Y`. -/
structure Attack (X Y Out : Type) : Type where
  /-- The number `T` of queries. -/
  queries : ℕ
  queries_pos : 0 < queries
  /-- The output. -/
  run : (X → Y) → Law Out
  /-- The position that is measured at a uniformly chosen query. -/
  look : (X → Y) → Law X
  /-- The hybrid argument of Bennett, Bernstein, Brassard and Vazirani. -/
  hybrid : ∀ H H', Close (2 * queries * √((look H).pr fun i => H i ≠ H' i)) (run H) (run H')

namespace Attack
variable {X Y Out Out' : Type} (A : Attack X Y Out)

/-- The attack that returns a function of the output. -/
def map (f : Out → Out') : Attack X Y Out' :=
  { A with run := fun H => (A.run H).map f, hybrid := fun H H' => (A.hybrid H H').map f }

variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- The output of the attack on a fake. -/
def fakeRun (ρ : List (X × Y)) : Law Out := (fake ρ).bind A.run

/-- Where the attack looks on a fake. The paper calls this `π_ρ`. -/
def fakeLook (ρ : List (X × Y)) : Law X := (fake ρ).bind A.look

/-- The share of the attack's attention that goes to an unread position. A position that has been read has weight zero. -/
def weight (ρ : List (X × Y)) (i : X) : ℝ := if i ∈ dom ρ then 0 else (A.fakeLook ρ).mass i

theorem weight_nonneg (ρ : List (X × Y)) (i : X) : 0 ≤ A.weight ρ i := by
  unfold weight; split_ifs; exacts [le_rfl, Law.mass_nonneg _ _]

theorem weight_le_one (ρ : List (X × Y)) (i : X) : A.weight ρ i ≤ 1 := by
  unfold weight; split_ifs; exacts [zero_le_one, Law.mass_le_one _ _]

end Attack
end QuantumOracleQueries
