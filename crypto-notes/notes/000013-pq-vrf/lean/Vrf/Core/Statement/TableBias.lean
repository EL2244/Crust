import Vrf.Core.Statement.Table
/-! # The table against quantum attackers: bias and malleability -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Quantum
/-- **An owner that picks key and input hits a rare set** with chance at most its work times the set's mass. The
work counts one call of the verifier. -/
def Rare : Prop := ∀ (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] (q d h : ℕ) T ε
  (A : Attacker Unit _ (Answer N K C Y) _), 0 ≤ ε → (∀ c x, mass (unif Y) (T c x) ≤ ε) → A.Caps (fun _ => true) 1 q d h →
  (vrf N K C Y).hits (rom N K C Y) T A.shadow ≤ work q d (h + 1) * ε
/-- **A proof that the owner did not give** is found with chance at most that of finding a seed, or of a clash. -/
def Rigid : Prop := ∀ (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] (q d h : ℕ)
  (A : Attacker _ _ _ _), A.Caps Sum.isLeft 1 q d h → (user N K C Y).chance (rom N K C Y) (Scheme.mauls _) A.shadow ≤
    √(work q d h / Fintype.card K) + 1 / Fintype.card K + clash N K C
end Vrf.Core.Table
