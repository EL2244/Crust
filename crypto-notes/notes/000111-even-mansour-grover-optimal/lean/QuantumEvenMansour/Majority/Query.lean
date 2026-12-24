import QuantumEvenMansour.Majority.Operator

/-! # A query disturbs only the vote of its own pair

A query at `x` multiplies by a function of the answer at `x`. Only the swaps of the pair of paths through `x` change that
answer, and no swap changes which pair that is. So the commutator of the query with a product of majorities splits into
orthogonal terms, one for each pair. This is the first half of Lemma 7.3 (c). -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset
open scoped BigOperators

/-- The commutator [A, u] of an operator with multiplication by `u`. -/
def commutatorWith {Ω : Type} (A : Operator Ω) (u : Ω → ℝ) : Operator Ω :=
  A * LinearMap.mulLeft ℝ u - LinearMap.mulLeft ℝ u * A

theorem commutatorWith_apply {Ω : Type} (A : Operator Ω) (u f : Ω → ℝ) (ω : Ω) :
    commutatorWith A u f ω = A (fun ω => u ω * f ω) ω - u ω * A f ω := rfl

/-- The product rule. -/
theorem commutatorWith_mul {Ω : Type} (A B : Operator Ω) (u f : Ω → ℝ) :
    commutatorWith (A * B) u f = A (commutatorWith B u f) + commutatorWith A u (B f) := by
  simp only [commutatorWith, LinearMap.sub_apply, Module.End.mul_apply, map_sub, sub_add_sub_cancel]

/-- The commutator of an isometry with a contraction has norm at most 2. -/
theorem expect_commutatorWith_sq_le {Ω : Type} [Fintype Ω] {A : Operator Ω} {u : Ω → ℝ}
    (isometry : ∀ f, 𝔼 ω : Ω, A f ω ^ 2 = 𝔼 ω : Ω, f ω ^ 2) (hu : ∀ ω, |u ω| ≤ 1) (f : Ω → ℝ) :
    𝔼 ω : Ω, commutatorWith A u f ω ^ 2 ≤ 4 * 𝔼 ω : Ω, f ω ^ 2 := by
  have contraction : 𝔼 ω : Ω, (u ω * f ω) ^ 2 ≤ 𝔼 ω : Ω, f ω ^ 2 :=
    expect_le_expect fun ω _ => sq_mul_le_of_abs_le_one (hu ω) _
  calc _ ≤ 𝔼 ω : Ω, (2 * A (fun ω => u ω * f ω) ω ^ 2 + 2 * A f ω ^ 2) := expect_le_expect fun ω _ => by
        rw [commutatorWith_apply]
        nlinarith [sq_mul_le_of_abs_le_one (hu ω) (A f ω), sq_nonneg (A (fun ω => u ω * f ω) ω + u ω * A f ω)]
    _ ≤ _ := by
        rw [expect_add_distrib, ← mul_expect, ← mul_expect, isometry, isometry]
        linarith

variable {X : Type} [DecidableEq X] [AddCommGroup X] {ℓ : ℕ} {R : Finset (Fin ℓ)} {μ : Finset (X × X)} {e : X × X}
  (k : ℕ → X) (x : Point (Fin ℓ) X) (φ : X → ℝ)

/-- The factor by which a query at `x` multiplies. -/
abbrev phase (H : Layers ℓ X) : ℝ := φ (answer (rounds k H) x)

/-- The indicator that `x` lies on one of the paths `U`. The paper calls it Z. -/
def onPaths (U : Finset X) (H : Layers ℓ X) : ℝ := if label k x H ∈ U then 1 else 0

theorem onPaths_twist (c : Fin ℓ) {σ : Perm X} {U : Finset X} (h : ∀ a, σ a ∈ U ↔ a ∈ U) (H : Layers ℓ X) :
    onPaths k x U (twist c σ H) = onPaths k x U H := by
  simp only [onPaths, label_twist_mem k x c h]

/-- The vote of a pair commutes with a query that misses the pair. -/
theorem commutator_majority_eq_zero (f : Layers ℓ X → ℝ) {H : Layers ℓ X} (misses : label k x H ∉ members e) :
    commutatorWith (majority R e) (phase k x φ) f H = 0 := by
  have stays (c H) : 1 - onPaths k x (members e) (twist c (swap e.1 e.2) H) = 1 - onPaths k x (members e) H := by
    rw [onPaths_twist k x c (swap_mem_iff (by simp [mem_members]))]
  have unseen (c H) : (1 - onPaths k x (members e) (twist c (swap e.1 e.2) H)) * phase k x φ (twist c (swap e.1 e.2) H) =
      (1 - onPaths k x (members e) H) * phase k x φ H := by
    rw [stays, onPaths]
    split_ifs with on
    · simp
    · rw [phase, answer_twist k x c (swap_of_notMem on)]
  have first := congrFun (majority_mul (R := R) (u := fun H => 1 - onPaths k x (members e) H) stays
    fun H => phase k x φ H * f H) H
  have both := congrFun (majority_mul (R := R) (u := fun H => (1 - onPaths k x (members e) H) * phase k x φ H) unseen f) H
  have off : onPaths k x (members e) H = 0 := ite_eq_right misses
  simp only [mul_assoc, off, sub_zero, one_mul] at first both
  rw [commutatorWith_apply, ← first, both, sub_self]

/-- The swaps of the other pairs do not change a query that hits the pair `e`. -/
theorem onPaths_mul_phase_twist (h : DisjointPairs (insert e μ)) (new : e ∉ μ) {e' : X × X} (he' : e' ∈ μ) (c : Fin ℓ)
    (H : Layers ℓ X) :
    onPaths k x (members e) (twist c (swap e'.1 e'.2) H) * phase k x φ (twist c (swap e'.1 e'.2) H) =
      onPaths k x (members e) H * phase k x φ H := by
  rw [onPaths_twist k x c (swap_mem_iff (h.not_separated (mem_insert_of_mem he') (mem_insert_self e μ))), onPaths]
  split_ifs with on
  · rw [phase, answer_twist k x c (swap_of_notMem fun on' =>
      new (h.eq e' (mem_insert_of_mem he') e (mem_insert_self e μ) _ on' on ▸ he'))]
  · simp

/-- The votes of the other pairs commute with a query that hits the pair `e`. -/
theorem commutator_majorities_eq_zero (h : DisjointPairs (insert e μ)) (new : e ∉ μ) (f : Layers ℓ X → ℝ)
    {H : Layers ℓ X} (hits : label k x H ∈ members e) : commutatorWith (majorities R μ) (phase k x φ) f H = 0 := by
  have stays (e') (he' : e' ∈ μ) (c H) : onPaths k x (members e) (twist c (swap e'.1 e'.2) H) = onPaths k x (members e) H :=
    onPaths_twist k x c (swap_mem_iff (h.not_separated (mem_insert_of_mem he') (mem_insert_self e μ))) H
  have rest := h.mono (subset_insert e μ)
  have first := congrFun (majorities_mul (R := R) rest stays fun H => phase k x φ H * f H) H
  have both := congrFun (majorities_mul (R := R) rest (u := fun H => onPaths k x (members e) H * phase k x φ H)
    (fun _ he' => onPaths_mul_phase_twist k x φ h new he') f) H
  have on : onPaths k x (members e) H = 1 := ite_eq_left hits
  simp only [mul_assoc, on, one_mul] at first both
  rw [commutatorWith_apply, ← first, both, sub_self]

/-- The errors of the pairs add in squares. -/
theorem expect_commutator_majorities_sq [Fintype X] (odd : #R % 2 = 1) (h : DisjointPairs μ) (f : Layers ℓ X → ℝ) :
    𝔼 H : Layers ℓ X, commutatorWith (majorities R μ) (phase k x φ) f H ^ 2 =
      ∑ e ∈ μ, 𝔼 H : Layers ℓ X, commutatorWith (majority R e) (phase k x φ) f H ^ 2 := by
  induction μ using Finset.induction_on with
  | empty => simp [commutatorWith_apply]
  | insert e μ new ih =>
    have rest := h.mono (subset_insert e μ)
    have stays (e') (he' : e' ∈ insert e μ) (c H) :
        onPaths k x (members e) (twist c (swap e'.1 e'.2) H) = onPaths k x (members e) H :=
      onPaths_twist k x c (swap_mem_iff (h.not_separated he' (mem_insert_self e μ))) H
    -- The error of `e` lives where the query hits `e`, and that of the other pairs where it does not.
    have own (H) (misses : label k x H ∉ members e) :
        majorities R μ (commutatorWith (majority R e) (phase k x φ) f) H = 0 := by
      have support : (fun H => onPaths k x (members e) H * commutatorWith (majority R e) (phase k x φ) f H) =
          commutatorWith (majority R e) (phase k x φ) f := funext fun H => by
        rw [onPaths]
        split_ifs with on
        · exact one_mul _
        · rw [commutator_majority_eq_zero k x φ f on, mul_zero]
      rw [← support, majorities_mul rest fun e' he' => stays e' (mem_insert_of_mem he')]
      simp only [onPaths, ite_eq_right misses, zero_mul]
    have others (H) (hits : label k x H ∈ members e) :
        majority R e (commutatorWith (majorities R μ) (phase k x φ) f) H = 0 := by
      have support : (fun H => onPaths k x (members e) H * commutatorWith (majorities R μ) (phase k x φ) f H) = 0 :=
        funext fun H => by
          rw [onPaths]
          split_ifs with on
          · rw [commutator_majorities_eq_zero k x φ h new f on]; exact mul_zero _
          · exact zero_mul _
      have := congrFun (majority_mul (R := R) (stays e (mem_insert_self e μ))
        (commutatorWith (majorities R μ) (phase k x φ) f)) H
      rw [support, map_zero] at this
      simpa only [onPaths, ite_eq_left hits, one_mul, Pi.zero_apply] using this.symm
    have split (H) : commutatorWith (majorities R (insert e μ)) (phase k x φ) f H =
        majorities R μ (commutatorWith (majority R e) (phase k x φ) f) H +
          majority R e (commutatorWith (majorities R μ) (phase k x φ) f) H := by
      by_cases on : label k x H ∈ members e
      · rw [show majorities R (insert e μ) = majorities R μ * majority R e from LinearMap.ext (majorities_insert' h new),
          commutatorWith_mul, Pi.add_apply, commutator_majorities_eq_zero k x φ h new _ on, others H on]
      · rw [show majorities R (insert e μ) = majority R e * majorities R μ from LinearMap.ext (majorities_insert h new),
          commutatorWith_mul, Pi.add_apply, commutator_majority_eq_zero k x φ _ on, own H on, add_comm]
    have orthogonal (H) : majorities R μ (commutatorWith (majority R e) (phase k x φ) f) H *
        majority R e (commutatorWith (majorities R μ) (phase k x φ) f) H = 0 := by
      by_cases on : label k x H ∈ members e
      · rw [others H on, mul_zero]
      · rw [own H on, zero_mul]
    simp only [split]
    rw [expect_add_sq (by simp [orthogonal]), expect_majorities_sq odd, expect_majority_sq odd, ih rest, sum_insert new]

end QuantumEvenMansour.Majority
