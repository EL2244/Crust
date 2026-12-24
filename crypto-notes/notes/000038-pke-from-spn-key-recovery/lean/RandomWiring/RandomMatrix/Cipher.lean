import RandomWiring.Algorithms.Majority
import RandomWiring.Depth
import RandomWiring.Words
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Noise.Elimination

/-!
# The random matrix as a random automorphism

An invertible binary matrix is the same as a linear bijection of the columns, which we call a *mixer*. The mixers form a
group, so a uniform mixer `α` that is preceded by a fixed fault `U` is a uniform mixer `α * U` (`law_mul_right`). This
is the rereading on which both attacks rest.
-/

noncomputable section
namespace RandomWiring.RandomMatrix
open Complexity Cryptography Matrix

variable {F : Type} [Words F] {a h : ℕ}

/-- The words form a vector space over the bits. -/
scoped instance wordModule : Module F2 F := AddCommGroup.zmodModule CharTwo.two_nsmul

/-- A block has `h` columns of `a` words. -/
abbrev Block (F : Type) (a h : ℕ) : Type := Fin h → Fin a → F

/-- A bijection of the columns that is linear over the bits. -/
abbrev Mixer (F : Type) [Words F] (a : ℕ) : Type := (Fin a → F) ≃ₗ[F2] (Fin a → F)

instance : Finite (Mixer F a) := DFunLike.finite _

/-- The cipher, with one mixer for each column. -/
def encrypt (S : Equiv.Perm F) (G : Block F a h → Equiv.Perm (Block F a h)) (α : Fin h → Mixer F a)
    (k x : Block F a h) : Block F a h :=
  G k fun y => α y fun j => S (x y j + k y j)

theorem encrypt_injective (S : Equiv.Perm F) (G : Block F a h → Equiv.Perm (Block F a h)) (α : Fin h → Mixer F a)
    (k : Block F a h) : Function.Injective (encrypt S G α k) := fun _ _ same =>
  funext fun y => funext fun j =>
    add_right_cancel (S.injective (congrFun ((α y).injective (congrFun ((G k).injective same) y)) j))

/-- Our faults add to the state a linear function `N` of it that they leave unchanged. -/
def shear (N : (Fin a → F) → Fin a → F) (additive : ∀ x y, N (x + y) = N x + N y) (nilpotent : ∀ x, N (N x) = 0) :
    Mixer F a :=
  .ofInvolutive (.id + F2.linearMap (.mk' N additive)) fun x => show x + N x + N (x + N x) = x by
    rw [additive, nilpotent, add_zero, LinearBits.add_add_cancel_right]

/-! ## Mixers and matrices -/

/-- The bits of a column. -/
def flat : (Fin a → F) ≃ₗ[F2] (Fin a × Fin (width F) → F2) where
  toFun x j := toBits (x j.1) j.2
  invFun v i := toBits.symm fun b => v (i, b)
  left_inv x := by simp
  right_inv v := by simp
  map_add' x y := funext fun j => by simp
  map_smul' c x := funext fun j => by simp [ZMod.map_smul]

open LinearMap.GeneralLinearGroup in
/-- The mixers are the invertible matrices, acting on the bits of a column. -/
def toGL : Mixer F a ≃* GL (Fin a × Fin (width F)) F2 :=
  ((generalLinearEquiv F2 _).symm.trans (congrLinearEquiv flat)).trans Matrix.GeneralLinearGroup.toLin.symm

/-- The matrix of a mixer. -/
def matrixOf (α : Mixer F a) : BitMatrix F a := (toGL α).val

theorem matrixOf_mulVec (α : Mixer F a) (x : Fin a → F) : matrixOf α *ᵥ flat x = flat (α x) :=
  (LinearMap.toMatrix'_mulVec (flat.conj α.toLinearMap) (flat x)).trans (by simp)

theorem mulBits_matrixOf (α : Mixer F a) (x : Fin a → F) : mulBits (matrixOf α) x = α x :=
  flat.symm_apply_eq.2 (matrixOf_mulVec α x)

/-- A uniform invertible matrix is the matrix of a uniform mixer. -/
theorem invertibleMatrix_eq : invertibleMatrix F a = law matrixOf := (law_equiv toGL.toEquiv _).symm

/-- Gaussian elimination inverts the matrix of a mixer. -/
theorem inverse_matrixOf (α : Mixer F a) : Noise.generalizedInverse (matrixOf α) = matrixOf α.symm :=
  have right := (toGL α).isUnit.mul_eq_right.1 (Noise.mul_generalizedInverse_mul _)
  (Units.eq_inv_of_mul_eq_one_left right).trans (congrArg Units.val (map_inv toGL α).symm)

theorem hasCirc_inverse : HasCirc (Noise.generalizedInverse : BitMatrix F a → BitMatrix F a) (21 * (a * width F) ^ 5) :=
  Noise.hasCirc_generalizedInverse (a := 1) ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) IsProj.id IsProj.id) (by simp)
    (by simp)

/-! ## Attacks -/

variable (S : Equiv.Perm F) (G : Block F a h → Equiv.Perm (Block F a h))

/-- A probabilistic circuit of size `Z` finds every key with probability 3/4, given the inverses of the matrices and the
codebook. -/
def Broken (Z : ℕ) : Prop :=
  ∃ attack : Law ((Fin h → BitMatrix F a) × (Block F a h → Block F a h) → Block F a h), IsRandomCircuit attack Z ∧
    ∀ k, (attack.ex fun A => (unif _).pr fun α => A (fun y => matrixOf (α y).symm, encrypt S G α k) ≠ k) ≤ 1 / 4

variable {S G}

/-- Such an attack refutes the assumption: invert the matrices by Gaussian elimination, and fix the coins. -/
theorem Broken.not_hidesKey {Z Z' : ℕ} (broken : Broken S G Z) (keys : Law (Block F a h))
    (size : Z + h * (21 * (a * width F) ^ 5) ≤ Z') :
    ¬HidesKey (columnCipher S G) ((invertibleMatrix F a).iid (Fin h)) keys Z' := by
  obtain ⟨attack, small, finds⟩ := broken
  intro hides
  obtain ⟨A, mem, best⟩ := attack.exists_mem_le_ex fun A => keys.ex fun k =>
    (unif _).pr fun α => A (fun y => matrixOf (α y).symm, encrypt S G α k) ≠ k
  rw [Law.ex_comm attack] at best
  have rarely := best.trans (keys.ex_le_const finds)
  have often := hides (fun z => A (fun y => Noise.generalizedInverse (z.1 y), z.2))
    (((small A mem).comp ((HasCirc.pi_const fun y =>
      hasCirc_inverse.comp_proj ((IsProj.apply y).comp IsProj.id.fst)).prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono
      (by simpa using size))
  have same (α : Fin h → Mixer F a) : columnCipher S G (fun y => matrixOf (α y)) = encrypt S G α := by
    funext k x
    simp only [columnCipher, mulBits_matrixOf, encrypt]
  rw [invertibleMatrix_eq, Law.iid, ← law_pi_eq_pi, Law.pr_prod'] at often
  simp only [pr_law, inverse_matrixOf, same] at often
  simp only [ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const] at rarely
  linarith

/-! ## Depth -/

/-- If the later rounds are shallow, then so is the whole cipher. -/
theorem depth_encrypt {d t : ℕ} (α : Fin h → Mixer F a) {k : Block F a h} (short : a * width F ≤ 2 ^ t)
    (later : ∀ i, HasDepth d fun x => bit i (G k x)) (i : Idx (Block F a h)) :
    HasDepth (2 * width F + 1 + t + d) fun x => bit i (encrypt S G α k x) := by
  refine (later i).comp fun ⟨y, j, b⟩ => ?_
  have box (q : Fin a × Fin (width F)) :
      HasDepth (2 * width F) fun x : Block F a h => toBits (S (x y q.1 + k y q.1)) q.2 := by
    simpa using HasDepth.of_bits (e := 0) (f := fun x : Block F a h => x y q.1) (fun ω => toBits (S (ω + k y q.1)) q.2)
      fun i => .of_isProj (by fun_prop)
  exact (HasDepth.sum Finset.univ (fun q _ => (HasDepth.const (matrixOf (α y) (j, b) q)).mul (box q))
    (by simpa using short)).congr fun x => (congrFun (matrixOf_mulVec (α y) fun j => S (x y j + k y j)) (j, b)).symm

end RandomWiring.RandomMatrix
