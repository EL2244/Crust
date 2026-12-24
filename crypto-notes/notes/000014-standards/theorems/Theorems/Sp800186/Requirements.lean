import Standards.Sp800186.Requirements
import Theorems.Sp800186.BinaryRoutines
import Theorems.Sp800186.NormalBasis

/-! The second forms in D.2.2, E.3 and G.2. -/
namespace Standards.Sp800186

/-- D.2.2: the two forms of `w` in step 2.2.1. -/
theorem w_eq {m : ℕ} {r : BitVec m} [Fact (Irreducible (modulus r))] (a b : GF2 m r) {x : GF2 m r} (h : x ≠ 0) :
    (x ^ 3 + a * x ^ 2 + b) / x ^ 2 = x + a + b / x ^ 2 := by field_simp

/-- E.3: the example finds the `i` of step 5a. -/
theorem sqrt.example_eq {p : ℕ} [NeZero p] (t : GF p) (m : ℕ) :
    sqrt.example t m = ((between 1 (m - 1)).find? fun i => t ^ 2 ^ i.val = 1).elim m (·.val) := by
  obtain ⟨k, e, h⟩ : ∃ k, 2 = 2 ^ k ∧ (between 1 (m - 1)).map (·.val) = List.range' k (between 1 (m - 1)).length :=
    ⟨1, rfl, List.ext_getElem (by simp) fun i _ _ => by simp [between]⟩
  simp only [sqrt.example]
  rw [show (none, 2) = ((none : Option ℕ), 2 ^ k) by rw [← e]]
  generalize between 1 (m - 1) = l at h ⊢
  clear e
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨rfl, h⟩ := List.cons.inj h
    by_cases c : t ^ 2 ^ i.val = 1
    · simp [c]
    · simpa [c, Nat.pow_succ'] using ih _ h

/-- G.2: the shifts square both coordinates. -/
theorem NormalBasis.element_τ {m : ℕ} [NeZero m] {L : Type} [CommRing L] [CharP L 2] {θ : L} (hθ : θ ^ 2 ^ m = θ)
    (P : Option (Vector Bool m × Vector Bool m)) :
    (τ P).map (Prod.map (element θ) (element θ)) = P.map fun (x, y) => (element θ x ^ 2, element θ y ^ 2) := by
  rcases P with _ | ⟨x, y⟩ <;> simp [τ, element_square hθ]

end Standards.Sp800186
