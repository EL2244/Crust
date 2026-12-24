import Shared.Algebra.Groups.FreeGroup

/-! # Two consequences of Artin's relations -/

namespace SubgroupMembership

/-- A braid on `m` strands as a braid on `n` strands, of which the last ones hang straight. -/
def addStrands {m n : ℕ} (le : m ≤ n) : BraidGroup m →* BraidGroup n :=
  BraidGroup.lift (fun i => .σ ⟨i, by omega⟩) (fun _ _ h => BraidGroup.braid h) fun _ _ h => BraidGroup.commute h

theorem addStrands_σ {m n : ℕ} (le : m ≤ n) (i : Fin (m - 1)) : addStrands le (.σ i) = .σ ⟨i, by omega⟩ := by
  rw [addStrands, BraidGroup.lift_σ]

/-- The full twist of three strands commutes with both their crossings. It is the square of `x y x`, which conjugates each
crossing to the other. -/
theorem commute_fullTwist {G : Type} [Group G] {x y : G} (braid : x * y * x = y * x * y) :
    Commute ((x * y) ^ 3) x ∧ Commute ((x * y) ^ 3) y := by
  have square : (x * y) ^ 3 = x * y * x * (y * x * y) := by simp [pow_succ, mul_assoc]
  have first : SemiconjBy (x * y * x) x y := (congrArg (· * x) braid).trans (by simp [mul_assoc])
  have second : SemiconjBy (x * y * x) y x := Eq.trans (by simp [mul_assoc]) (congrArg (x * ·) braid.symm)
  rw [square, ← braid]
  exact ⟨second.mul_left first, first.mul_left second⟩

end SubgroupMembership
