import TestableCodes.Construction.Torus

/-!
# Only opposite roots can be paired (Lemma B.1)

A nonzero additive map on a large field cannot be invariant under scaling. So a biadditive map that is invariant under
the torus is zero, unless the torus scales its two arguments by inverse factors.
-/

namespace TestableCodes.Central

variable {F : Type} [Field F] {a b a' b' : ZMod 3} {B : F → F → ZMod 2}

/-- A biadditive map that is invariant when the torus acts on its arguments through `α_{a, b}` and `α_{a', b'}`. -/
structure IsPairing (a b a' b' : ZMod 3) (B : F → F → ZMod 2) : Prop where
  add_left : ∀ x x' y, B (x + x') y = B x y + B x' y
  add_right : ∀ x y y', B x (y + y') = B x y + B x y'
  invariant : ∀ τ x y, B (root a b τ * x) (root a' b' τ * y) = B x y

/-- **Lemma B.1, opposite roots.** Scalars can be moved from one argument to the other. -/
theorem IsPairing.balanced (hB : IsPairing a b b a B) (ne : a ≠ b) (x y : F) : B x y = B 1 (x * y) := by
  obtain rfl | nonzero := eq_or_ne x 0
  · have left := hB.add_left 0 0 y
    have right := hB.add_right 1 0 0
    rw [add_zero, CharTwo.add_self_eq_zero] at left right
    rw [zero_mul, left, right]
  obtain ⟨τ, rfl⟩ := exists_root_eq ne.symm nonzero
  rw [← hB.invariant τ, root_mul_root, root_self]

variable [Fintype F] [Alphabet F]

variable (F) in
theorem exists_cube_ne_one : ∃ c : F, c ≠ 0 ∧ c ^ 3 ≠ 1 := by
  have large := Alphabet.two_pow_le_card F (k := 3) (by omega)
  obtain ⟨c, cube⟩ := exists_pow_ne_one_of_isCyclic (G := Fˣ) three_ne_zero
    (by rw [Nat.card_units, Nat.card_eq_fintype_card]; omega)
  exact ⟨c, c.ne_zero, by simpa [Units.ext_iff] using cube⟩

/-- An additive map that is invariant under scaling is zero. -/
theorem eq_zero_of_scaling {f : F → ZMod 2} (add : ∀ x y, f (x + y) = f x + f y)
    (invariant : ∀ c ≠ 0, ∀ x, f (c * x) = f x) (x : F) : f x = 0 := by
  obtain ⟨c, nonzero, cube⟩ := exists_cube_ne_one F
  have not_one : c - 1 ≠ 0 := sub_ne_zero.2 fun one => cube (by rw [one, one_pow])
  calc f x
    _ = f ((c - 1) * x + x) := by rw [sub_one_mul, sub_add_cancel, invariant c nonzero]
    _ = f x + f x := by rw [add, invariant _ not_one]
    _ = 0 := CharTwo.add_self_eq_zero _

/-- **Lemma B.1, equal roots.** A biadditive map that is invariant under scaling both arguments alike is zero, because
`c ↦ 1 / c` is not additive. -/
theorem IsPairing.eq_zero_of_equal (hB : IsPairing a b a b B) (ne : a ≠ b) (x y : F) : B x y = 0 := by
  have invariant {c : F} (hc : c ≠ 0) (y : F) : B (c * x) (c * y) = B x y := by
    obtain ⟨τ, rfl⟩ := exists_root_eq ne hc
    exact hB.invariant τ x y
  obtain ⟨c, nonzero, cube⟩ := exists_cube_ne_one F
  obtain ⟨linear, quadratic⟩ : c + 1 ≠ 0 ∧ c ^ 2 + c + 1 ≠ 0 := by
    rwa [← mul_ne_zero_iff, ← CharTwo.sub_eq_add c, show (c - 1) * (c ^ 2 + c + 1) = c ^ 3 - 1 by ring, sub_ne_zero]
  obtain ⟨t, rfl⟩ : ∃ t, (c ^ 2 + c + 1) * t = y := ⟨_, mul_inv_cancel_left₀ quadratic y⟩
  -- Scale by c + 1, expand, and scale one of the two terms back by c.
  refine left_eq_add.1 <| calc B x (c * t)
    _ = B ((c + 1) * x) ((c + 1) * (c * t)) := (invariant linear _).symm
    _ = B (c * x) (c * ((c + 1) * t)) + B x ((c + 1) * (c * t)) := by rw [add_one_mul, hB.add_left, mul_left_comm]
    _ = B x (c * t + (c ^ 2 + c + 1) * t) := by rw [invariant nonzero, ← hB.add_right]; exact congrArg _ (by ring)
    _ = B x (c * t) + B x ((c ^ 2 + c + 1) * t) := hB.add_right ..

/-- **Lemma B.1.** The pairing is zero unless the roots are opposite. -/
theorem IsPairing.eq_zero (hB : IsPairing a b a' b' B) (ne : a ≠ b) (unopposed : ¬(a' = b ∧ b' = a)) (x y : F) :
    B x y = 0 := by
  by_cases equal : a' = a ∧ b' = b
  · rw [equal.1, equal.2] at hB
    exact hB.eq_zero_of_equal ne x y
  -- Otherwise the second root misses a or b, so the torus can scale the first argument alone.
  have misses : ∀ a b a' b' : ZMod 3, a ≠ b → ¬(a' = b ∧ b' = a) → ¬(a' = a ∧ b' = b) →
      a' ≠ a ∧ b' ≠ a ∨ a' ≠ b ∧ b' ≠ b := by grind
  refine eq_zero_of_scaling (f := (B · y)) (hB.add_left · · y) (fun c hc x => ?_) x
  obtain ⟨row, column⟩ | ⟨row, column⟩ := misses a b a' b' ne unopposed equal
  · simpa [root, row, column, ne.symm] using hB.invariant (fun i => if i = a then .mk0 c hc else 1) x y
  · simpa [root, row, column, ne] using hB.invariant (fun i => if i = b then (.mk0 c hc)⁻¹ else 1) x y

end TestableCodes.Central
