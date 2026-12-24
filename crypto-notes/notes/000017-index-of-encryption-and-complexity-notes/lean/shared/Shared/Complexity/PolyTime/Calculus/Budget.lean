import Shared.Complexity.PolyTime.Calculus.Nat

/-! Codes that carry a time budget. -/

noncomputable section

namespace Complexity

universe u

/-- The pair of the parameter code `e a` (including advice, if there is any) and a time budget `2 ^ m a`. -/
def budgetOn {α : Type u} (e : α → Tree) (m : α → ℕ) (a : α) : Tree := .node (e a) (enc (2 ^ m a))

/-- The code of a number paired with a time budget `2 ^ m`. -/
abbrev budget (m : ℕ → ℕ) : ℕ → Tree := budgetOn enc m

section
variable {α : Type u} {e : α → Tree} {m : α → ℕ}

theorem ptree_budgetOn : PTree (budgetOn e m) e := PTree.self.fst

theorem ptime_budgetOn : PTime (budgetOn e m) fun a => 2 ^ m a := PTree.self.snd
end

theorem ptime_level : PTime (budget id) fun l => l := ptree_budgetOn

theorem ptime_two_pow : PTime (budget id) fun l => 2 ^ l := ptime_budgetOn

theorem ptime_two_pow_mul (c : ℕ) : PTime (budget id) fun l => 2 ^ (c * l) := ptime_two_pow.two_pow_mul c

/-- From a number one computes its binary logarithm along with the budget of that logarithm. -/
theorem ptree_budget_log : PTree enc fun t => budget id (Nat.log 2 t) :=
  have log : PTime (enc : ℕ → Tree) (Nat.log 2) := .log (.const 2) .self
  log.pair (.powNat (.const 2) log (PTime.self.succ.pbound.of_le fun t => by simpa using two_pow_mul_log_le 1 t))

end Complexity
