import Ledger.LeakOffBadTerms
/-! Off Bad the play never outputs true. fs lists the equalities found so far; they outlast draws. -/
namespace Hide
variable {τ : Type} [DecidableEq τ]
/-- found equalities hold, and an evaluated node with a drawn word is the drawn node -/
def Keep (L : List (Tm τ × Nat)) (n : Tm τ → Tm τ) (fs : List (Tm τ × Tm τ)) : Prop :=
  ∀ p ∈ fs, n p.1 = n p.2 ∧ (¬ p.1.IsW → ∀ e ∈ L, n p.1 = .w e.2 → Same n p.1 e.1)
open Classical in
def Safe (ω : K τ Nat → Nat) : Play τ → List (Tm τ × Nat) → List Nat → (Tm τ → Tm τ) → List (Tm τ × Tm τ) → Prop
  | .ret a, _, _, _, _ => a = false
  | .ask t a k, L, ans, n, fs => ∀ v, Fix ω L (v :: ans) n → n (.h t (a.map .w)) = .w v →
      Safe ω (k v) L (v :: ans) n fs
  | .test x y k, L, ans, n, fs => Keep L n (if n x = n y then (x, y) :: fs else fs) →
      Safe ω (k (decide (n x = n y))) L ans n (if n x = n y then (x, y) :: fs else fs)
  | .shw x k, L, ans, n, fs | .dec x k, L, ans, n, fs =>
      (∀ v, Keep L n ((x, .w v) :: fs) → Safe ω (k v) L ans n ((x, .w v) :: fs)) ∧ (¬ (n x).IsW → ∀ v n',
        Fix ω ((x, v) :: L) ans n' → Keep ((x, v) :: L) n' ((x, .w v) :: fs) →
        Safe ω (k v) ((x, v) :: L) ans n' ((x, .w v) :: fs))
end Hide
