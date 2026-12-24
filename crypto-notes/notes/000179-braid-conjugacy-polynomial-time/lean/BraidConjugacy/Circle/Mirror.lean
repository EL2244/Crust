import BraidConjugacy.Circle.FirstCrossing

/-!
# The mirror image

Reversing the orientation of a surface gives another surface, with the same loops, crossings and homeomorphisms. So a
theorem about the left side of a loop need not be proved again for the right side.
-/

noncomputable section

namespace BraidConjugacy

variable {G Γ : Type*} [Group G] [LinearOrder G] [SurfaceGroup G] [Group Γ] [MulDistribMulAction Γ G]
  [PreservesOrder Γ G] {r s u : G}

/-- The group with its circle reversed. -/
def Mirror (G : Type*) := G

namespace Mirror

instance : Group (Mirror G) := ‹Group G›

instance : MulDistribMulAction Γ (Mirror G) := ‹MulDistribMulAction Γ G›

/-- A loop, seen in the mirror. -/
def of (a : G) : Mirror G := a

/-- The base point stays first, and the other loops come in the opposite order. -/
instance : LinearOrder (Mirror G) where
  le := fun a b : G => a = 1 ∨ b ≠ 1 ∧ b ≤ a
  le_refl := fun a : G => show a = 1 ∨ a ≠ 1 ∧ a ≤ a by grind
  le_trans := fun a b c : G => show a = 1 ∨ b ≠ 1 ∧ b ≤ a → b = 1 ∨ c ≠ 1 ∧ c ≤ b → a = 1 ∨ c ≠ 1 ∧ c ≤ a by grind
  le_antisymm := fun a b : G => show a = 1 ∨ b ≠ 1 ∧ b ≤ a → b = 1 ∨ a ≠ 1 ∧ a ≤ b → a = b by grind
  le_total := fun a b : G => show (a = 1 ∨ b ≠ 1 ∧ b ≤ a) ∨ b = 1 ∨ a ≠ 1 ∧ a ≤ b by grind
  toDecidableLE := Classical.decRel _

omit [SurfaceGroup G] in
theorem of_lt_of {a b : G} : of a < of b ↔ b ≠ 1 ∧ (a = 1 ∨ b < a) :=
  not_le.symm.trans <| show ¬ (b = 1 ∨ a ≠ 1 ∧ a ≤ b) ↔ _ by grind

/-- The mirror reverses the circular order. -/
theorem cyc_of {a b c : G} : Cyc (of a) (of b) (of c) ↔ Cyc c b a := by
  have := CircularGroup.one_le a
  have := CircularGroup.one_le b
  have := CircularGroup.one_le c
  simp only [cyc_def, of_lt_of]
  grind (splits := 60)

theorem mem_crossings_of (h : of u ∈ crossings (of r) (of s)) : u ∈ crossings r s := by
  replace h : Cross (of 1) (of r) (of u) (of (u * s)) := h
  show Cross 1 r u (u * s)
  simp only [Cross, cyc_of] at h
  simp only [Cross, cyc_def] at h ⊢
  grind (splits := 40)

theorem simple_of (h : Simple u) : Simple (of u) := fun (v : G) hv => h v (mem_crossings_of hv)

instance : SurfaceGroup (Mirror G) where
  one_le _ := .inl rfl
  cyc_mul := fun (g : G) {a b c : G} h => (cyc_of (G := G)).2 (CircularGroup.cyc_mul g ((cyc_of (G := G)).1 h))
  finite_crossings := fun r s : G => (SurfaceGroup.finite_crossings r s).subset fun _ => mem_crossings_of (G := G)
  pow_left_injective := IsMulTorsionFree.pow_left_injective (M := G)

instance : PreservesOrder Γ (Mirror G) where
  elim γ := fun {a b : G} (h : of a < of b) => show of (γ • a) < of (γ • b) by
    have one (x : G) : γ • x = 1 ↔ x = 1 := by rw [smul_eq_iff_eq_inv_smul, smul_one]
    simpa only [of_lt_of, act_lt_act, ne_eq, one] using h

/-- In the mirror, the two loops of a crossing exchange their roles. -/
theorem fromLeft_of (h : FromLeft r s u) : FromLeft (of s) (of r) (of u⁻¹) :=
  let ⟨h₁, h₂, h₃⟩ := fromLeft_iff.1 h
  ⟨(of_lt_of (a := (1 : G))).2 ⟨(one_lt_of_lt h₃).ne', .inl rfl⟩, of_lt_of.2 ⟨(one_lt_of_lt h₂).ne', .inr h₃⟩,
    (of_lt_of (b := u⁻¹ * r)).2 ⟨h₁.ne', .inr h₂⟩⟩

end Mirror

end BraidConjugacy
