import WorstCaseLpn.Background.Scales
import Shared.LinearAlgebra.Growth

/-! # Reductions of polynomial cost -/

namespace WorstCaseLpn
open Filter

/-- A reduction may cost any polynomial in the scale. -/
theorem SparseLPN.Gives.pay {P : SparseLPN} {Q R : ℕ → ℕ → Prop} (h : P.Gives Q) (cost : ℕ → ℕ)
    (reduction : ∀ᶠ T in atTop, ∀ S, Q T (S + cost T) → R T S) (poly : Shared.PolyBounded cost := by fun_prop) : P.Gives R := by
  obtain ⟨d, cheap⟩ := Shared.polyBounded_iff_eventually.1 poly
  have below : P.Gives fun T S => ∀ S' ≤ S, Q T S' :=
    Exists.imp (fun _ h => h.mono fun _ h K hard _ small S' le => h K hard S' (le.trans small)) h
  exact below.reduce d ((reduction.and cheap).mono fun T h S given => h.1 S (given _ (Nat.add_le_add_left h.2 S)))

end WorstCaseLpn
