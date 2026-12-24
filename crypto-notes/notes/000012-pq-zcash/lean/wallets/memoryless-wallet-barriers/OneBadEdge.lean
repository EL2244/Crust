-- counting step: under the hypothesis, the only edge of a check that may lack a single-pad commitment at both ends is ab
theorem one_bad {V : Type} (U single : V → V → Prop) (symm : ∀ x y, U x y → U y x) (irr : ∀ x, ¬ U x x) (a b : V)
    (h : ∀ c d, c ≠ a → c ≠ b → U c d → single c d) :
    ∀ c d, U c d → ¬ single c d → ¬ single d c → (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  intro c d hcd n1 n2
  have hc : c = a ∨ c = b := Classical.byContradiction fun x => n1 (h c d (fun e => x (Or.inl e)) (fun e => x (Or.inr e)) hcd)
  have hd : d = a ∨ d = b := Classical.byContradiction fun x => n2 (h d c (fun e => x (Or.inl e)) (fun e => x (Or.inr e)) (symm _ _ hcd))
  cases hc with
  | inl ca => cases hd with
    | inl da => exact absurd (by rw [ca, da] at hcd; exact hcd) (irr a)
    | inr db => exact Or.inl ⟨ca, db⟩
  | inr cb => cases hd with
    | inl da => exact Or.inr ⟨cb, da⟩
    | inr db => exact absurd (by rw [cb, db] at hcd; exact hcd) (irr b)
#print axioms one_bad
