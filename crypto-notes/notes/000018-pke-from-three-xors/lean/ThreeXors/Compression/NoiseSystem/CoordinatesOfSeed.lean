import ThreeXors.Background.Probability.UniformOnSubspace
import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import Foundations.Bits.Linear

/-! # Seeds as strings of bits

The aggregates are uniform in a subspace, while the seed of a compression scheme has to be a uniform string. As in the
proof of Proposition 13.16, they are replaced by their coordinates in a basis. Both conversions are linear, so they have
circuits of quadratic size, and security is kept up to this cost (`Coordinates.secure`). -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Pke.Keys

variable {M : Type} [AddCommGroup M] [Module F2 M] [Finite M] [Bits M]

/-- A way to write the members of the subspace `U` with `r` bits, with circuits of size `c` in both directions. -/
structure Coordinates (U : Submodule F2 M) (r c : ℕ) : Type where
  /-- Sends coordinates to the element they describe. -/
  point : V r → M
  /-- Sends an element to its coordinates. -/
  coord : M → V r
  point_mem : ∀ v, point v ∈ U
  coord_point : ∀ v, coord (point v) = v
  law_point : law point = unifOn U
  point_circ : HasCirc point c
  coord_circ : HasCirc coord c

/-- A basis gives coordinates. The circuits are those of linear maps on at most `Z` bits. -/
theorem exists_coordinates_of_equiv [LinearBits M] {U : Submodule F2 M} {Z : ℕ} (hZ : len M ≤ Z)
    (e : U ≃ₗ[F2] V (Module.finrank F2 U)) :
    ∃ a : Coordinates U (Module.finrank F2 U) (Z * (Z + 1)), ∀ v, a.point v = e.symm v := by
  have hr : Module.finrank F2 U ≤ Z := U.finrank_le.trans (finrank_eq_len.trans_le hZ)
  obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨⟨U.subtype ∘ₗ e.symm.toLinearMap, e.toLinearMap ∘ₗ π, fun v => (e.symm v).2, fun v => ?_,
    law_equiv e.symm.toEquiv Subtype.val, (IsAffine.linearMap _ .id).hasCirc.mono ?_,
    (IsAffine.linearMap _ .id).hasCirc.mono ?_⟩, fun _ => rfl⟩
  · exact (congrArg e (LinearMap.congr_fun hπ (e.symm v))).trans (e.apply_symm_apply v)
  · exact Nat.mul_le_mul hZ (by simpa using hr)
  · exact Nat.mul_le_mul (by simpa using hr) (Nat.succ_le_succ hZ)

/-- Every subspace of the strings of at most `Z` bits has coordinates. -/
theorem exists_coordinates [LinearBits M] (U : Submodule F2 M) {Z : ℕ} (hZ : len M ≤ Z) :
    ∃ r ≤ Z, Nonempty (Coordinates U r (Z * (Z + 1))) :=
  ⟨_, U.finrank_le.trans (finrank_eq_len.trans_le hZ),
    (exists_coordinates_of_equiv hZ (Module.finBasis F2 U).equivFun).nonempty⟩

namespace Coordinates
variable {U : Submodule F2 M} {r c S S' : ℕ} {ε : ℝ} (e : Coordinates U r c)

/-- Two distributions that are indistinguishable given the seed are so given its coordinates. -/
theorem indist {α : Type} [Bits α] {f g : M → Law α}
    (h : ((unifOn U).bind fun k => (f k).map fun a => (k, a)) ≈[S, ε]
      (unifOn U).bind fun k => (g k).map fun a => (k, a)) (hS : S' + c ≤ S) :
    ((unif (V r)).bind fun v => (f (e.point v)).map fun a => (v, a)) ≈[S', ε]
      (unif (V r)).bind fun v => (g (e.point v)).map fun a => (v, a) := by
  have := h.map ((e.coord_circ.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) hS
  simpa only [← e.law_point, law_bind, Law.bind_map, Law.map_map, e.coord_point] using this

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- The same for indistinguishability on a public set. -/
theorem indist_on_public_set {ind : M → Table X} {μ ν : Law (Table X)} (h : Atom.Indist ⟨unifOn U, ind⟩ S ε μ ν)
    (hS : S' + c ≤ S) : Atom.Indist ⟨unif (V r), fun v => ind (e.point v)⟩ S' ε μ ν :=
  e.indist (f := fun k => μ.map fun T => (ind k, fun _ : Unit => T * ind k))
    (g := fun k => ν.map fun T => (ind k, fun _ : Unit => T * ind k)) h hS

/-- (Absorption) and (Translation) still hold when the seed is given by its coordinates. -/
theorem secure {B : W.NoiseSystem X} {ind : M → Table X} (h : B.Secure ⟨unifOn U, ind⟩ S ε) (hS : S' + c ≤ S) :
    B.Secure ⟨unif (V r), fun v => ind (e.point v)⟩ S' ε :=
  ⟨fun j m hm η hη => e.indist_on_public_set (h.inv j m hm η hη) hS,
    fun j a ha => e.indist_on_public_set (h.switch j a ha) hS⟩

end Coordinates

end Pke.Obf
