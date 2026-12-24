import MaxCutOneWay.Definitions.Hardness
import MerklePuzzles.Cost.Noticeable
import MerklePuzzles.Cost.Samples

/-! # Attackers in an arbitrary model -/

namespace MaxCutOneWay
open MerklePuzzles

variable [Scale] [Model] {X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Finite (X N)]
  [∀ N, Nonempty (X N)]

/-- At the `good` lengths, an attacker of cost `n ^ (e + o(1))` inverts `f` with probability `n ^ (-x - o(1))`. -/
def Broken (f : ∀ N, X N → Y N) (good : Filter ℕ) (e x : ℝ) : Prop :=
  ∃ attacker : ∀ N, Y N → Law (X N), Samples e attacker ∧ Noticeable good x fun N => inversion (f N) (attacker N)

theorem Broken.nonneg {f : ∀ N, X N → Y N} {good : Filter ℕ} {e x : ℝ} : Broken f good e x → 0 ≤ x
  | ⟨_, _, _, _, grows, _⟩ => grows.nonneg

end MaxCutOneWay
