import SubgroupMembership.Braids.Twists

/-!
# Artin's action of braids on paths

The punctures `1, …, n` cut a line into the arcs `0, …, n`, and a braid acts on the words in these arcs. The full twists
of two and of three neighbouring strands act as twists about the curves around their punctures.
-/

namespace SubgroupMembership.Twist

open FreeGroup (of)

/-- Exchanges the two punctures at the ends of the arc `i + 1`. -/
def halfTwist (i : ℕ) : MulAut (FreeGroup ℕ) :=
  (FreeGroup.lift fun k => if k = i + 1 then of i * (of (i + 1))⁻¹ * of (i + 2) else of k).toMulEquiv
    (FreeGroup.lift fun k => if k = i + 1 then of (i + 2) * (of (i + 1))⁻¹ * of i else of k)
    (by ext k; by_cases h : k = i + 1 <;> simp [h, mul_assoc])
    (by ext k; by_cases h : k = i + 1 <;> simp [h, mul_assoc])

@[simp] theorem halfTwist_of (i k : ℕ) :
    halfTwist i (of k) = if k = i + 1 then of i * (of (i + 1))⁻¹ * of (i + 2) else of k :=
  FreeGroup.lift_apply_of (f := fun k => if k = i + 1 then of i * (of (i + 1))⁻¹ * of (i + 2) else of k)

theorem ext_arcs {φ ψ : MulAut (FreeGroup ℕ)} (h : ∀ k, φ (of k) = ψ (of k)) : φ = ψ :=
  MulEquiv.ext fun g => congrArg (· g) (FreeGroup.ext_hom φ.toMonoidHom ψ.toMonoidHom h)

/-- The action of the braid group. The arcs beyond `n` stay fixed. -/
def artinAction (n : ℕ) : BraidGroup n →* MulAut (FreeGroup ℕ) :=
  BraidGroup.lift (fun i => halfTwist i)
    (fun i j h => ext_arcs fun k => by
      simp only [← h]
      by_cases first : k = i + 1
      · simp [first, mul_assoc, Nat.add_assoc]
      · by_cases second : k = i + 2 <;> simp [first, second, mul_assoc, Nat.add_assoc])
    fun i j h => ext_arcs fun k => by
      simp only [MulAut.mul_apply, halfTwist_of, apply_ite (halfTwist _), map_mul, map_inv]
      grind

@[simp] theorem artinAction_σ {n : ℕ} (i : Fin (n - 1)) : artinAction n (.σ i) = halfTwist i := BraidGroup.lift_σ ..

theorem isTwist_two_strands (i : ℕ) : IsTwist (halfTwist i ^ 2) i (i + 2) (Set.Ioo i (i + 2)) 1 := by
  refine ⟨by omega, by simp, by simp, fun k hk => ?_, fun k hk => ?_⟩ <;> rw [Set.mem_Ioo] at hk
  · obtain rfl : k = i + 1 := by omega
    simp [pow_succ, mul_assoc]
  · simp [pow_succ, show k ≠ i + 1 by omega]

theorem isTwist_three_strands (i : ℕ) :
    IsTwist ((halfTwist i * halfTwist (i + 1)) ^ 3) i (i + 3) (Set.Ioo i (i + 3)) 1 := by
  refine ⟨by omega, by simp, by simp, fun k hk => ?_, fun k hk => ?_⟩ <;> rw [Set.mem_Ioo] at hk
  · obtain rfl | rfl : k = i + 1 ∨ k = i + 2 := by omega
    all_goals simp [pow_succ, mul_assoc, Nat.add_assoc]
  · simp [pow_succ, Nat.add_assoc, show k ≠ i + 1 by omega, show k ≠ i + 2 by omega]

end SubgroupMembership.Twist
