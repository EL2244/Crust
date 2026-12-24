import Vrf.Ring.Statement.Tree
import Vrf.Ring.Statement.Ascon
/-! # Listed keys have paths -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal

/-- The path that `path` computes for a listed key opens the true root. -/
def Members.Complete {W : Ideal.World} {V : Type} (T : Members W V) (path : T.Ring → V → Calc W T.Path) : Prop :=
  ∀ ω g, ∀ v ∈ T.keys g, (T.opens ((T.root g).val ω) ((path g v).val ω) v).val ω
/-- A place that holds the key. -/
def tablePath (W : Ideal.World) {V : Type} {N : ℕ} [NeZero N] (g : Fin N → V) (v : V) : Calc W (Fin N) :=
  Calc.pure (epsilon fun i => g i = v)
/-- In a table each listed key has a path. -/
def Paths : Prop :=
  ∀ (W : Ideal.World) (V : Type) (N : ℕ) [NeZero N], (table W V N).Complete (tablePath W)

end Vrf.Ring
