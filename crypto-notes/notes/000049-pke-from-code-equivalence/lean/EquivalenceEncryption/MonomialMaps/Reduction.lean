import EquivalenceEncryption.Implementation.Keys
import EquivalenceEncryption.MonomialMaps.Rescaling

/-! # One reduction for all three problems

Given `(C, D)`, rescale `D` so that the secret becomes a signed permutation, and then apply a uniform element of the group `G'`. If
`G'` contains the signed permutations, the result is a random instance for `G'` with the same first code. A solution of it gives a
multiple of the original secret. -/

noncomputable section
namespace EquivalenceEncryption.ChangeOfGroup
open Matrix Complexity Cryptography

section
variable {G G' : Symmetry} {p : OddPrime} {n : ℕ} {C : Code p n} {M N R : Table p n}

/-- The new instance, and the matrix that has been applied to the second code. -/
def ask (G' : Symmetry) (I : Instance p n) : Law (Instance p n × Table p n) :=
  (G'.uniform p n).map fun R => ((I.1, I.2 ⬝ (rescaling I.2 * R)), rescaling I.2 * R)

/-- Undoes that matrix in a solution of the new instance, and removes the scalar. -/
def answer (x : Table p n × Table p n) : Table p n := normalized (x.2 * x.1⁻¹)

/-- The solver that asks its question in the given way, calls `A`, and answers. -/
def solver (ask : Instance p n → Law (Instance p n × Table p n)) (A : Instance p n → Law (Table p n)) (I : Instance p n) :
    Law (Table p n) :=
  (ask I).bind fun (I', kept) => (A I').map fun N => answer (kept, N)

/-- For a rigid code, whatever the secret, the reduction succeeds as often as `A` does with a uniform secret from `G'`. -/
theorem le_pr_solves (hG' : G' ≠ .permutation) (rigid : Rigid 1 C) (selfDual : SelfDual C) (pos : 0 < n) (hM : G.Contains M)
    (A : Instance p n → Law (Table p n)) :
    ((G'.uniform p n).ex fun R => (A (C, C ⬝ R)).pr (Solves G' (C, C ⬝ R))) ≤
      (solver (ask G') A (C, C ⬝ M)).pr (Solves G (C, C ⬝ M)) := by
  obtain ⟨a, ha, S, signed, rescaled⟩ := rigid.mul_rescaling selfDual pos hM
  have hS := signed.of_signed hG'
  -- The secret of the new instance is `S R`, which is uniform.
  conv_lhs => rw [← hS.map_mul_uniform]
  simp only [solver, ask, Law.ex_map, Law.pr_bind, Law.pr_map]
  refine Law.ex_mono_support _ fun R drawn => ?_
  have secret := hS.mul (Symmetry.mem_support_uniform.1 drawn)
  have product : M * (rescaling (C ⬝ M) * R) = a • (S * R) := by rw [← Matrix.mul_assoc, rescaled, Matrix.smul_mul]
  generalize rescaling (C ⬝ M) * R = K at product
  rw [← imageCode_mul, product, imageCode_smul C ha]
  -- Every solution is a multiple of `S R`, and so of `M K`.
  refine Law.pr_mono _ fun N solves => ?_
  obtain ⟨b, hb, rfl⟩ := rigid.proportional_of_same_image selfDual pos secret solves.1 solves.2
  obtain ⟨inverse, -, one⟩ := secret.exists_inverse
  rw [← inv_smul_eq_iff₀ ha] at product
  have invertible : IsUnit K.det := isUnit_det_of_left_inverse (B := a⁻¹ • inverse * M) <| by
    rw [← mul_eq_one_comm.1 one, ← product, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  rw [answer, ← product, smul_smul, Matrix.smul_mul, mul_nonsing_inv_cancel_right K M invertible]
  exact Solves.normalized_smul ⟨hM, rfl⟩ pos (mul_ne_zero hb (inv_ne_zero ha))

/-- So it loses only the codes that are not rigid. -/
theorem success_le (G : Symmetry) (hG' : G' ≠ .permutation) (four : 4 ∣ n) (pos : 0 < n) (A : Instance p n → Law (Table p n)) :
    success G' A ≤ success G (solver (ask G') A) + (uniformSelfDual p n).pr (¬Rigid 1 ·) := by
  classical
  rw [(uniformSelfDual p n).pr_eq]
  simp only [success, randomInstance, Law.ex_bind, Law.ex_map, ← Law.ex_add]
  refine Law.ex_mono_support _ fun C drawn => ?_
  by_cases rigid : Rigid 1 C
  · rw [ite_eq_right (not_not.2 rigid), add_zero]
    exact Law.const_le_ex_support _ fun M hM =>
      le_pr_solves hG' rigid ((mem_support_uniformSelfDual four).1 drawn) pos (Symmetry.mem_support_uniform.1 hM) A
  · rw [ite_eq_left rigid]
    exact le_add_of_nonneg_of_le (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)

/-- A small statistical error in the question has a small effect. -/
theorem success_le_of_close (G : Symmetry) {ask ask' : Instance p n → Law (Instance p n × Table p n)} {δ : ℝ}
    (close : ∀ I, Close δ (ask I) (ask' I)) (A : Instance p n → Law (Table p n)) :
    success G (solver ask A) ≤ success G (solver ask' A) + δ := by
  rw [success, success, ← (randomInstance G p n).ex_const δ, ← Law.ex_add]
  exact Law.ex_mono _ fun x => ((close x.1).bind_left _).pr_le _

end

/-! ## Running time -/

theorem efficient_answer : Efficient fun a : OddPrime × ℕ => answer (p := a.1) (n := a.2) := by
  unfold Efficient
  polytime

universe u

theorem papprox_ask {α : Type u} {e : α → Tree} {p : α → OddPrime} {n : α → ℕ} {I : ∀ a, Instance (p a) (n a)} (G' : Symmetry)
    (hp : PTime e p) (hn : PTime e n) (hI : PTime e I) : PApprox e fun a => ask G' (I a) := by
  have uniform := papprox_uniform G' hp hn
  refine PApprox.congr (ν := fun a => (Law.pi fun j => Law.pure (squareRoot (multipliersToDual (I a).2 j))).bind fun roots =>
    (G'.uniform (p a) (n a)).map fun R => (((I a).1, (I a).2 ⬝ (diagonal roots * R)), diagonal roots * R)) ?_ fun a => ?_
  · have multipliers : PTime e fun a => multipliersToDual (I a).2 := by polytime
    exact (PApprox.pi (.fin hn) (papprox_squareRoot hp.weaken multipliers.unlam)).bind (by polytime)
  · rw [Law.pi_pure, Law.pure_bind, ask, rescaling]

end EquivalenceEncryption.ChangeOfGroup
