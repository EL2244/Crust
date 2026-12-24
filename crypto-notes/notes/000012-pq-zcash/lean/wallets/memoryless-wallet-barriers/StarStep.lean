-- star step for graphs
theorem star {V : Type} (adj : V → V → Prop) (symm : ∀ x y, adj x y → adj y x) (irr : ∀ x, ¬ adj x x)
    (a b0 : V) (hab : adj a b0)
    (h : ∀ b, adj a b → ∀ c, c ≠ a → c ≠ b → (∃ x, adj c x) →
      (∀ x, adj c x → x = a) ∨ (∀ x, adj c x → x = b)) :
    ∃ z, ∀ x y, adj x y → x = z ∨ y = z := by
  by_cases hd : ∀ b, adj a b → b = b0
  · refine ⟨b0, fun x y hxy => ?_⟩
    by_cases hx : x = b0
    · exact Or.inl hx
    · by_cases hxa : x = a
      · exact Or.inr (hd y (hxa ▸ hxy))
      · cases h b0 hab x hxa hx ⟨y, hxy⟩ with
        | inl l => exact absurd (hd x (symm _ _ ((l y hxy) ▸ hxy))) hx
        | inr r => exact Or.inr (r y hxy)
  · have hex : ∃ b1, adj a b1 ∧ b1 ≠ b0 := by
      apply Classical.byContradiction
      intro hn
      apply hd
      intro b hb
      apply Classical.byContradiction
      intro hne
      exact hn ⟨b, hb, hne⟩
    obtain ⟨b1, hab1, hne⟩ := hex
    have leaf0 : ∀ x, adj b0 x → x = a := by
      have hba : b0 ≠ a := fun e => irr a (by rw [e] at hab; exact hab)
      cases h b1 hab1 b0 hba (fun e => hne e.symm) ⟨a, symm _ _ hab⟩ with
      | inl l => exact l
      | inr r =>
        have e := r a (symm _ _ hab)
        exact absurd (by rw [← e] at hab1; exact hab1) (irr a)
    refine ⟨a, fun x y hxy => ?_⟩
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hx : x = b0
      · exact Or.inr (leaf0 y (hx ▸ hxy))
      · cases h b0 hab x hxa hx ⟨y, hxy⟩ with
        | inl l => exact Or.inr (l y hxy)
        | inr r => exact absurd (leaf0 x (symm _ _ ((r y hxy) ▸ hxy))) hxa
#print axioms star
