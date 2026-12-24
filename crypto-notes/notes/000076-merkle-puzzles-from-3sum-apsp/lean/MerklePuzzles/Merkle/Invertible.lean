import MerklePuzzles.Cost.Computes
import MerklePuzzles.Cost.Noticeable
import MerklePuzzles.Merkle.Family

/-!
# Fast inverters

The reduction turns an eavesdropper, step by step, into an inverter. Each step keeps track of two exponents: that of the
cost, and that of the probability of success.
-/

namespace MerklePuzzles

variable [Scale] [Model] {X Y S J V : ℕ → Type}

/-- Some algorithm of cost `n ^ (e + o(1))` has at least the success `n ^ (-x - o(1))` at the `good` lengths. -/
def Achievable [∀ N, Stored (X N)] [∀ N, Stored (Y N)] (good : Filter ℕ) (e x : ℝ)
    (success : ∀ N, (X N → Law (Y N)) → ℝ) : Prop :=
  ∃ attacker, Samples e attacker ∧ Noticeable good x fun N => success N (attacker N)

variable [∀ N, Stored (S N)] [∀ N, Stored (J N)] [∀ N, Stored (V N)]
  [∀ N, Finite (S N)] [∀ N, Nonempty (S N)] [∀ N, Finite (J N)] [∀ N, Nonempty (J N)]

/-- Such an algorithm recovers a random point from its value under `Φ`. -/
def Invertible (Φ : ∀ N, S N → J N → Option (V N)) (good : Filter ℕ) (e x : ℝ) : Prop :=
  Achievable good e x fun N => recovery (Φ N)

end MerklePuzzles
