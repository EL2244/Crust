namespace Control
def Small (n : Nat) : Prop := n < 10
def Large (n : Nat) : Prop := 20 < n
/-- A claim under both premises. -/
def Claim : Prop := ∀ n, Small n → Large n → n = 7
end Control
