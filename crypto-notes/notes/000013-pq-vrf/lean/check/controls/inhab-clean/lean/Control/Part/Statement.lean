namespace Control
structure Terms where
  n : Nat
  odd : n % 2 = 1
def Small (T : Terms) : Prop := T.n < 30
def Large (T : Terms) : Prop := 20 < T.n
/-- A claim under both premises. -/
def Claim : Prop := ∀ T, Small T → Large T → T.n ≠ 22
/-- The premises hold together. -/
def Met : Prop := ∃ T, Small T ∧ Large T
end Control
