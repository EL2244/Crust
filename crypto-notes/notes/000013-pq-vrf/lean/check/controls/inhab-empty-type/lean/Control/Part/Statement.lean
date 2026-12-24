namespace Control
/-- A type whose one constructor needs a member. -/
inductive Player | after (p : Player)
def All (P : Prop) : Prop := ∀ _ : Player, P
/-- A claim under two definitions. -/
def Claim : Prop := 1 = 1 ∧ All (0 = 1)
end Control
