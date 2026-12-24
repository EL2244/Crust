import Bisection.Rule.Messages

/-! # The colors of the edges

An edge is red if the two messages along it have a positive sum. Once the messages are stable, the one that enters a
branch from above affects the colors in the branch only through the color of the edge on which it comes. So the events
of Appendix A need only be indexed by that color, where the paper indexes them by the message. -/

namespace Bisection

/-- The strongest message in favor of the color `e`. -/
def pull (e : Bool) : Int := if e then 5 else -5

/-- At a vertex with the label `l`, below an edge of the color `e`, the messages `a` and `b` come from behind. This is
the color of the edge on which `a` comes. -/
def edgeBehind (l : Label) (e : Bool) (a b : Int) : Bool := 0 < a + Ψ l b (pull e)

/-- The message `m` is not strongly opposed to the color `e`. -/
abbrev Accepts (m : Int) (e : Bool) : Prop := if e then -3 ≤ m else m ≤ 3

/-- The integers from `a` to `b`. -/
def between (a b : Int) : List Int := (List.range (b + 1 - a).toNat).map fun (k : Nat) => a + k

theorem mem_between {a b m : Int} : m ∈ between a b ↔ a ≤ m ∧ m ≤ b := by
  simp only [between, List.mem_map, List.mem_range]
  exact ⟨fun ⟨k, _, _⟩ => by omega, fun _ => ⟨(m - a).toNat, by omega, by omega⟩⟩

/-- The message `c` from above can be replaced by the strongest one in favor of the color `e` of its edge. Neither the
color of the vertex nor that of an edge behind it changes. -/
theorem pull_same (l : Label) : ∀ a ∈ between (-5) 5, ∀ b ∈ between (-5) 5, ∀ c ∈ between (-5) 5,
    let e : Bool := 0 < Ψ l a b + c
    colorOf l a b (pull e) = colorOf l a b c ∧ edgeBehind l e a b = decide (0 < a + Ψ l b c) := by
  cases l <;> decide +kernel

/-- A vertex takes the color of the edge above it, unless its message is strongly opposed. -/
theorem colorOf_of_accepts (l : Label) (e : Bool) : ∀ a ∈ between (-5) 5, ∀ b ∈ between (-5) 5,
    Accepts (Ψ l a b) e → colorOf l a b (pull e) = e := by
  cases l <;> cases e <;> decide +kernel

end Bisection
