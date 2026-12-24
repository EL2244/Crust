import Mathlib
/-!
# The kernel of a matrix modulo `q`

The kernel of `k` equations in `n + k` unknowns contains the `n` columns of a matrix with a left inverse, whatever the
modulus. These are the first `n` columns of the paper's matrix `U`; the other `k` are not needed. Where the paper runs
Euclid's algorithm, we lift the equations to the integers, over which the kernel and the image are free.
-/
namespace Toolkit.ExactEquations
open Matrix Module
variable {n k q : ℕ}

/-- Over a principal ideal domain, the kernel is a free direct summand of rank at least `n`. -/
theorem large_kernel_of_pid {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (H : Matrix (Fin k) (Fin (n + k)) R) :
    ∃ (W : Matrix (Fin (n + k)) (Fin n) R) (L : Matrix (Fin n) (Fin (n + k)) R), L * W = 1 ∧ H * W = 0 := by
  let f := H.mulVecLin
  -- The image is free, so the map onto it has a right inverse `g`. This gives a projection onto the kernel.
  obtain ⟨g, inverse⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let project := (LinearMap.id - g ∘ₗ f.rangeRestrict).codRestrict f.ker fun x =>
    LinearMap.sub_mem_ker_iff.2 (congrArg Subtype.val (LinearMap.congr_fun inverse (f.rangeRestrict x))).symm
  have fixes (x : f.ker) : project x = x := by
    have zero : f.rangeRestrict x = 0 := Subtype.ext x.2
    exact Subtype.ext (show x.1 - g (f.rangeRestrict x) = x by rw [zero, g.map_zero, sub_zero])
  have large : n ≤ finrank R f.ker := by
    have total := f.ker.finrank_quotient_add_finrank
    have image := f.range.finrank_le
    simp only [f.quotKerEquivRange.finrank_eq, finrank_fin_fun] at total image
    omega
  -- Take `n` vectors of a basis of the kernel, and their coordinates.
  let b := finBasis R f.ker
  refine ⟨of fun i j => (b (j.castLE large)).1 i,
    LinearMap.toMatrix' (.pi fun j => b.coord (j.castLE large) ∘ₗ project), ?_, ?_⟩ <;> ext i j
  · refine (congrFun (LinearMap.toMatrix'_mulVec _ (b (j.castLE large)).1) i).trans ?_
    simp [fixes, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  · exact congrFun (LinearMap.mem_ker.1 (b (j.castLE large)).2) i

/-- Solve the equations over the integers, and reduce the solutions modulo `q`. -/
theorem large_kernel (H : Matrix (Fin k) (Fin (n + k)) (ZMod q)) :
    ∃ (W : Matrix (Fin (n + k)) (Fin n) (ZMod q)) (L : Matrix (Fin n) (Fin (n + k)) (ZMod q)), L * W = 1 ∧ H * W = 0 := by
  obtain ⟨W, L, inverse, kernel⟩ := large_kernel_of_pid (H.map (ZMod.cast : ZMod q → ℤ))
  let φ := Int.castRingHom (ZMod q)
  have lifted : (H.map ZMod.cast).map φ = H := by ext; exact ZMod.intCast_zmod_cast _
  refine ⟨W.map φ, L.map φ, ?_, ?_⟩
  · rw [← Matrix.map_mul, inverse, Matrix.map_one _ φ.map_zero φ.map_one]
  · rw [← lifted, ← Matrix.map_mul, kernel, Matrix.map_zero _ φ.map_zero]

end Toolkit.ExactEquations
