namespace Control
def Below (a b : Nat) : Prop := a < b
/-- A claim under the premise. -/
def Claim : Prop := ∀ n, Below n n → n = 7
end Control
