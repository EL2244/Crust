import Vrf.Ring.Statement.Shared
import Vrf.Ring.Statement.Paths
/-! # Lists of keys as rings, for the shared games -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal

/-- `ring` reads the lists of `size` keys as rings with those keys, and `path` finds a path for each key. -/
structure Members.Names {W : Ideal.World} {V : Type} (T : Members W V) (size : ℕ) (ring : List V → Option T.Ring)
    (path : T.Ring → V → Calc W T.Path) : Prop where
  all : ∀ l, (ring l).isSome ↔ l.length = size
  keys : ∀ l g, ring l = some g → ∀ v, v ∈ T.keys g ↔ v ∈ l
  paths : T.Complete path
def Scheme.listed {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) {size ring path} (h : S.T.Names size ring path)
    [Nonempty S.T.Path] : S.Listed where
  ring := ring
  keys := h.keys
  path l v := (ring l).elim (.pure (Classical.arbitrary _)) (path · v)
  finds ω l g v e m := by rw [e]; exact h.paths ω g v ((h.keys l g e v).2 m)
/-- The ring whose keys, in their order, are the list. -/
def Members.spelled {W : Ideal.World} {V : Type} (T : Members W V) (l : List V) : Option T.Ring :=
  if h : ∃ g, T.keys g = l then some h.choose else none
/-- A table names its rings by lists. -/
def Named : Prop :=
  ∀ (W : Ideal.World) (V : Type) (N : ℕ) [NeZero N], (table W V N).Names N (table W V N).spelled (tablePath W)

end Vrf.Ring
