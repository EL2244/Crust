import Shared.Complexity.Bits.Degree

/-! The degree of multiples over an algebra, and the degree of affine maps with values in arrays of bits. -/

noncomputable section

namespace Complexity

variable {α R M : Type} [Bits α] [CommRing R] [Algebra F2 R] [AddCommGroup M] [Module F2 M] [Module R M]
  [IsScalarTower F2 R M] {d : ℕ}

theorem DegLE.const_smul (a : R) {f : α → M} (h : DegLE f d) : DegLE (fun x => a • f x) d :=
  h.linearMap ((LinearMap.lsmul R M a).restrictScalars F2)

theorem DegLE.smul_const {f : α → R} (h : DegLE f d) (v : M) : DegLE (fun x => f x • v) d :=
  h.linearMap ((LinearMap.toSpanSingleton R M v).restrictScalars F2)

theorem IsAffine.degLE_pi {ι : Type} [Finite ι] {f : α → ι → F2} (h : IsAffine f) : DegLE f 1 :=
  Complexity.degLE_pi.2 fun i => degLE_one_iff.2 ((IsAffine.apply i).comp h)

end Complexity
