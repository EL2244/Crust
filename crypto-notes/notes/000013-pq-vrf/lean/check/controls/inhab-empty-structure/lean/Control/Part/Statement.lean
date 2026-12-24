namespace Control
structure Terms where
  n : Nat
  small : n < n
/-- A claim on all families of terms. -/
def Claim : Prop := ∀ f : Nat → Terms, (f 0).n = 7
end Control
