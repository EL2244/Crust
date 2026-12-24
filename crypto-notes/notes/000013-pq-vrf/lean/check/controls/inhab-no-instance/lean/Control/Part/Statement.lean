namespace Control
def Hard (n : Nat) : Prop := ∀ k, k < n
/-- A claim under the premise. -/
def Claim : Prop := ∀ n, Hard n → n = 7
end Control
