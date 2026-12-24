import EquivalenceEncryption.Implementation.SquareRoots
import EquivalenceEncryption.Security.FindingTheEntries

/-! # Monomial images of a rigid self-dual code

If `D = C M` for a self-dual code `C` and a monomial matrix `M`, then `D^⊥` is the image of `C` under the matrix with the inverse
entries. When `C` is rigid, comparing `D` with `D^⊥` therefore shows the squares of the entries of `M`, up to a common factor.
So `D` can be rescaled into an image of `C` under a signed permutation, and `M` is unique up to a scalar. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Equiv LinearCode
variable {G G' : Symmetry} {p : OddPrime} {n : ℕ} {C : Code p n} {I : Instance p n} {M N : Table p n} {d : Fin n → 𝔽 p}

/-! ## The three groups -/

namespace Symmetry.Contains

theorem monomial (h : G.Contains M) : Symmetry.monomial.Contains M := by
  obtain ⟨π, d, hd, rfl⟩ := h
  exact contains_monomialMatrix π fun i => (hd i).ne_zero

theorem of_signed (h : Symmetry.signed.Contains M) (hG : G ≠ .permutation) : G.Contains M := by
  cases G
  exacts [absurd rfl hG, h, h.monomial]

theorem exists_inverse (h : G.Contains M) : ∃ M', G.Contains M' ∧ M * M' = 1 := by
  obtain ⟨π, d, hd, rfl⟩ := h
  refine ⟨monomialMatrix π⁻¹ fun i => (d (π.symm i))⁻¹, contains_monomialMatrix _ fun _ => (hd _).inv, ?_⟩
  simp [monomialMatrix_mul, (hd _).ne_zero, monomialMatrix_one]

/-- The product of a fixed and a uniform element of the group is uniform. -/
theorem map_mul_uniform (h : G.Contains M) : (G.uniform p n).map (M * ·) = G.uniform p n := by
  obtain ⟨M', inverse, product⟩ := h.exists_inverse
  have cancel : Function.LeftInverse (M' * ·) fun X : Table p n => M * X := fun X => by
    simp only [← Matrix.mul_assoc, mul_eq_one_comm.1 product, Matrix.one_mul]
  have contains (X : Table p n) : G.Contains (M * X) ↔ G.Contains X := ⟨fun hX => cancel X ▸ inverse.mul hX, h.mul⟩
  conv_rhs => rw [uniform, ← law_bijective (Finite.injective_iff_bijective.1 cancel.injective), law, Law.cond_map]
  simp only [contains, uniform]

end Symmetry.Contains

/-! ## The secret is unique up to a scalar -/

theorem SelfDual.dual_image (h : SelfDual C) (π : Perm (Fin n)) (hd : ∀ i, d i ≠ 0) :
    dual (C ⬝ monomialMatrix π d) = C ⬝ monomialMatrix π fun i => (d i)⁻¹ :=
  (dual_imageCode C (by simp [monomialMatrix_mul_transpose, hd])).trans (congrArg (· ⬝ _) h)

/-- A monomial matrix that preserves `C` also preserves `C^⊥`, so its entries have equal squares. It is then a multiple of a signed
permutation, which is small, and hence scalar. -/
theorem Rigid.monomial_scalar (rigid : Rigid 1 C) (selfDual : SelfDual C) (pos : 0 < n) (hM : G.Contains M) (same : C ⬝ M = C) :
    ∃ a : 𝔽 p, a ≠ 0 ∧ M = a • 1 := by
  obtain ⟨π, d, allowed, rfl⟩ := hM
  have hd (i : Fin n) := (allowed i).ne_zero
  have duals := selfDual.dual_image π hd
  rw [same, show dual C = C from selfDual] at duals
  have squares (i : Fin n) : d i * d i = d ⟨0, pos⟩ * d ⟨0, pos⟩ := by
    simpa using rigid.entries_proportional (fun i => inv_ne_zero (hd i)) (same.trans duals).le i ⟨0, pos⟩
  have signed : Solves .signed (C, C) ((d ⟨0, pos⟩)⁻¹ • monomialMatrix π d) := by
    refine ⟨smul_monomialMatrix π d _ ▸ Symmetry.contains_monomialMatrix π fun i => ?_,
      (imageCode_smul C (inv_ne_zero (hd _)) _).trans same⟩
    rcases mul_self_eq_mul_self_iff.1 (squares i) with eq | eq <;> simp [Symmetry.Allows, eq, hd]
  have identity : Solves .signed (C, C) 1 :=
    ⟨by simpa [monomialMatrix_one] using Symmetry.contains_monomialMatrix (p := p) 1 fun _ : Fin n => Symmetry.signed.allows_one,
      imageCode_one C⟩
  have small : Symmetry.signed ≠ .monomial := nofun
  rcases Rigid.solution_unique (I := (C, C)) rigid small small identity signed with eq | eq <;> rw [inv_smul_eq_iff₀ (hd _)] at eq
  · exact ⟨_, hd _, eq⟩
  · exact ⟨-d ⟨0, pos⟩, neg_ne_zero.2 (hd _), by rw [eq, smul_neg, neg_smul]⟩

/-- Two monomial matrices that give the same image are proportional. -/
theorem Rigid.proportional_of_same_image (rigid : Rigid 1 C) (selfDual : SelfDual C) (pos : 0 < n) (hM : G.Contains M)
    (hN : G.Contains N) (same : C ⬝ N = C ⬝ M) : ∃ a : 𝔽 p, a ≠ 0 ∧ N = a • M := by
  obtain ⟨M', inverse, product⟩ := hM.exists_inverse
  obtain ⟨a, ne, scalar⟩ := rigid.monomial_scalar selfDual pos (hN.mul inverse)
    (by rw [imageCode_mul, same, ← imageCode_mul, product, imageCode_one])
  refine ⟨a, ne, ?_⟩
  rw [← Matrix.mul_one N, ← mul_eq_one_comm.1 product, ← Matrix.mul_assoc, scalar, Matrix.smul_mul, Matrix.one_mul]

/-- Divides a matrix by the sum of its first row. -/
def normalized (X : Table p n) : Table p n := (∑ i : Fin n, ∑ j, if i.val = 0 then X i j else 0)⁻¹ • X

/-- This turns any multiple of a solution into a solution. -/
theorem Solves.normalized_smul (h : Solves G I M) (pos : 0 < n) {a : 𝔽 p} (ha : a ≠ 0) : Solves G I (normalized (a • M)) := by
  obtain ⟨π, d, hd, rfl⟩ := h.1
  have first (i : Fin n) : i.val = 0 ↔ i = ⟨0, pos⟩ := (Fin.ext_iff (b := ⟨0, pos⟩)).symm
  have row : (∑ i : Fin n, ∑ j, if i.val = 0 then (a • monomialMatrix π d) i j else 0) = a * d ⟨0, pos⟩ := by
    rw [Finset.sum_comm]
    simp [first, monomialMatrix_apply]
  rw [normalized, row, smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right₀ ha]
  exact ⟨smul_monomialMatrix π d _ ▸ Symmetry.contains_monomialMatrix π fun i => (hd _).inv.mul (hd i),
    (imageCode_smul _ (inv_ne_zero (hd _).ne_zero) _).trans h.2⟩

/-! ## Removing the multipliers -/

/-- The entries of a diagonal matrix that maps `D` into `D^⊥` and whose first entry is 1, found by linear algebra. -/
def multipliersToDual (D : Code p n) : Fin n → 𝔽 p := findEntries (D, dual D) fun i => i.val

/-- Up to a common factor, they are the inverse squares of the entries of the secret. -/
theorem Rigid.multipliersToDual_eq (rigid : Rigid 1 C) (selfDual : SelfDual C) (pos : 0 < n) (π : Perm (Fin n))
    (hd : ∀ i, d i ≠ 0) : ∃ a : 𝔽 p, a ≠ 0 ∧ ∀ i, multipliersToDual (C ⬝ monomialMatrix π d) (π i) = a / d i * (a / d i) := by
  obtain ⟨i₀, first⟩ := π.surjective ⟨0, pos⟩
  have system := entryEquations_mulVec (I := (C ⬝ monomialMatrix π d, dual (C ⬝ monomialMatrix π d))) pos fun i => i.val
  have meaning (x : Fin n → 𝔽 p) : C ⬝ monomialMatrix π d ⬝ placed (fun i => i.val) x ≤ dual (C ⬝ monomialMatrix π d) ↔
      C ⬝ monomialMatrix π (fun i => d i * x (π i)) ≤ C ⬝ monomialMatrix π fun i => (d i)⁻¹ := by
    rw [show placed (fun i => i.val) x = _ from placed_perm 1 x, ← imageCode_mul, monomialMatrix_mul, one_mul,
      selfDual.dual_image π hd]
  simp only [meaning] at system
  -- The inverse squares solve the system, so linear algebra finds some solution.
  have solvable := (system fun j => d i₀ / d (π.symm j) * (d i₀ / d (π.symm j))).2 <| by
    refine ⟨le_of_eq_of_le ?_ (imageCode_smul_le C (d i₀ * d i₀) _), by simp [← first, hd]⟩
    rw [smul_monomialMatrix]
    refine congrArg (C ⬝ monomialMatrix π ·) (funext fun i => ?_)
    have := hd i
    rw [symm_apply_apply]
    field_simp
  obtain ⟨relation, one⟩ := (system (multipliersToDual (C ⬝ monomialMatrix π d))).1 (mulVec_genInverse _ ⟨_, solvable⟩)
  -- By rigidity there is no other.
  refine ⟨d i₀, hd i₀, fun i => ?_⟩
  have proportional := rigid.entries_proportional (fun i => inv_ne_zero (hd i)) relation i i₀
  rw [first, one, inv_inv, inv_inv] at proportional
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (hd i) (hd i))]
  linear_combination proportional

/-- A square root of that diagonal matrix. -/
def rescaling (D : Code p n) : Table p n := diagonal fun j => squareRoot (multipliersToDual D j)

/-- **After rescaling, the secret is a multiple of a signed permutation.** -/
theorem Rigid.mul_rescaling (rigid : Rigid 1 C) (selfDual : SelfDual C) (pos : 0 < n) (hM : G.Contains M) :
    ∃ a : 𝔽 p, a ≠ 0 ∧ ∃ S, Symmetry.signed.Contains S ∧ M * rescaling (C ⬝ M) = a • S := by
  obtain ⟨π, d, allowed, rfl⟩ := hM
  have hd (i : Fin n) := (allowed i).ne_zero
  obtain ⟨a, ha, squares⟩ := rigid.multipliersToDual_eq selfDual pos π hd
  refine ⟨a, ha, _, ?_, (smul_inv_smul₀ ha _).symm⟩
  rw [rescaling, ← monomialMatrix_one, monomialMatrix_mul, smul_monomialMatrix]
  refine Symmetry.contains_monomialMatrix _ fun i => ?_
  rcases squareRoot_eq_or (a / d i) with root | root <;> simp [Symmetry.Allows, squares, root, mul_div_cancel₀ a (hd i), ha]

end EquivalenceEncryption
