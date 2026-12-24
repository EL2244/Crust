import Vrf.Qrom.Statement.Hide
/-! # What the second game does from the event on does not count -/
namespace Vrf.Qrom
open Common Quantum

/-- The second game may be changed from the event on, by other answers and states at the messages that bring the event. So `Unread`, `Given`
and `Cells` also serve a second game that shows its secret at the event. -/
def Until : Prop := ∀ (Q Z : Type) (R : Q → Type) (V : Z → Type) (G : Games R V) (host : (x : Q) → G.σ → Prog Z V (R x × G.σ))
  (E : Env Z V) (a : Q → Bool), Tabled E all → (∀ s x, NoDraw (G.hit s x)) →
  (∀ g x s, a x ∨ fixed g (G.hit s x) = .pure False → fixed g (G.host false x s) = fixed g (host x s)) →
  let G' : Games R V := { G with host := fun b => if b then G.host true else host }
  (∀ o ε, G'.Hidden E a o ε → G.Hidden E a o ε) ∧ ∀ (α : Type) (p : Prog Q R α), G.event E a p = G'.event E a p
end Vrf.Qrom
