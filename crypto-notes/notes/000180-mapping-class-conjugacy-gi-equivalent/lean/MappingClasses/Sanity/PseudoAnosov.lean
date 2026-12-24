import Shared.Algebra.Groups.ReducedWords
import MappingClasses.Closed.Pieces.Canonical
import MappingClasses.Sanity.Homology
import MappingClasses.Sanity.Irreducible
import MappingClasses.Sanity.Splitting

/-!
# A pseudo-Anosov class in genus two

The product of the cubes of four Dehn twists acts on homology by a matrix all of whose powers are irreducible. So no
power fixes a curve, whether the vertex is a puncture or is filled in.
-/

noncomputable section

namespace MappingClasses

open Equiv Matrix Triangulation

namespace Sanity

/-- If a curve has a finite orbit, some power of the class is isotopic to a map that fixes a curve without sliding it
over the vertex. -/
private theorem exists_fixes {f : MappingClass} {γ : Perm Cusp} (h : f.HasFiniteOrbit γ) : ∃ (n : ℕ) (φ δ : Perm Cusp),
    0 < n ∧ IsLift f.S.T f.S.T φ ∧ f.S.Isotopic φ (f.lift ^ n) ∧ f.S.T.IsCurve δ ∧ f.S.T.SameCurve δ (φ * δ * φ⁻¹) := by
  cases closed : f.S.closed
  · obtain ⟨hγ, n, pos, same⟩ := (f.hasFiniteOrbit_of_punctured closed).1 h
    exact ⟨n, _, γ, pos, f.isLift.pow n, isotopic_of_mem (by simp), hγ, same⟩
  have := Surface.isClosed closed
  obtain ⟨φ, ⟨hφ, n, pos, p, mem, eq⟩, fixed⟩ := ((f.hasFiniteOrbit_iff_closed closed).1 h).2.exists_fixes f.isLift
  have ha := (f.S.T.axis γ).isArc
  have power := f.isLift.pow n
  refine ⟨n, φ, _, pos, hφ, (Surface.isotopic_iff_act_mem closed (hφ.mul power.inv)).2 ?_, ha.isCurve_beside, ?_⟩
  · rwa [act_mul hφ power.inv, act_inv power, act_pow f.isLift, eq, mul_inv_cancel_right]
  · rw [← ha.beside_smul hφ]
    exact (ha.sameArc_of_act_eq hφ (by rwa [point_chord])).symm.sameCurve_beside ha

/-- **Casson and Bleiler.** If no positive power of a class preserves a proper non-zero rational subspace of homology,
then no curve has a finite orbit. -/
private theorem not_hasFiniteOrbit {α : Type} [Fintype α] [DecidableEq α] {W : List (α × Bool)} (hW : IsBoundaryWord W)
    {M : Marking W} {F : Perm Cusp} {ψ : FreeGroup α →* FreeGroup α} (acts : M.Induces F ψ) {closed : Bool} (h)
    (irreducible : ∀ n, 0 < n → ∀ u v : α → ℤ, (∀ k, u ⬝ᵥ ((onHomology ψ ^ n) ^ k *ᵥ v) = 0) → u = 0 ∨ v = 0)
    (γ : Perm Cusp) : ¬ MappingClass.HasFiniteOrbit ⟨⟨M.T, closed, h⟩, F, acts.isLift⟩ γ := fun finite => by
  obtain ⟨n, φ, δ, pos, hφ : IsLift M.T M.T φ, isotopic, hδ : M.T.IsCurve δ, fixed⟩ := exists_fixes finite
  obtain ⟨ρ, hρ⟩ := exists_representation hW M h
  obtain ⟨ψ', acts'⟩ := M.exists_action hφ
  have matrix : onHomology ψ ^ n = onHomology ψ' := by
    rw [← hρ acts, ← hρ acts', ← map_pow]
    exact congrArg ρ ((classOf_eq_iff (S := ⟨M.T, closed, h⟩) hφ (acts.isLift.pow n)).2 isotopic).symm
  obtain ⟨A, ⟨χ, a, mem, ne⟩, ⟨χ', ⟨b, ne'⟩, vanishes⟩, invariant⟩ := exists_invariant_part hδ
  obtain ⟨a, rfl⟩ := M.iso.surjective a
  obtain ⟨b, rfl⟩ := M.iso.surjective b
  have orbit (k : ℕ) : ∃ w, M.iso w ∈ A ∧ exponents w = onHomology ψ' ^ k *ᵥ exponents a := by
    induction k with
    | zero => exact ⟨a, mem, by simp⟩
    | succ k ih =>
      obtain ⟨w, mem, eq⟩ := ih
      exact ⟨ψ' w, (Subtype.ext (acts'.conj w) : hφ.deckEquiv (M.iso w) = _) ▸ invariant φ hφ fixed _ mem,
        by rw [exponents_apply, eq, mulVec_mulVec, pow_succ']⟩
  have value (χ : M.T.deck →* Multiplicative ℤ) (w) :
      (χ (M.iso w)).toAdd = (fun i => (χ (M.iso (.of i))).toAdd) ⬝ᵥ exponents w :=
    toAdd_eq_dotProduct (χ.comp M.iso.toMonoidHom) w
  obtain zero | zero := irreducible n pos (fun i => (χ' (M.iso (.of i))).toAdd) (exponents a) fun k => by
    obtain ⟨w, mem, eq⟩ := orbit k
    rw [matrix, ← eq, ← value, vanishes _ mem, toAdd_one]
  · exact ne' (by simpa [zero] using value χ' b)
  · exact ne (by simpa [zero] using value χ a)

/-- The octagon `a b a⁻¹ b⁻¹ c d c⁻¹ d⁻¹`. -/
private def octagon : List (Fin 4 × Bool) :=
  [(0, true), (1, true), (0, false), (1, false), (2, true), (3, true), (2, false), (3, false)]

/-- Three twists about each of `a` and `d`, and then three about each of `c` and `b⁻¹ c`. -/
private def stir : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  let a := FreeGroup.of 0; let b := FreeGroup.of 1; let c := FreeGroup.of 2; let d := FreeGroup.of 3
  let z : FreeGroup (Fin 4) := (b⁻¹ * c) ^ 3
  (FreeGroup.lift ![a * z⁻¹, z * b * z⁻¹, z * c * z⁻¹, d * c ^ 3 * z⁻¹]).comp
    (FreeGroup.lift ![a, b * a ^ 3, c * d⁻¹ ^ 3, d])

/-- The map `stir` acts on homology as `1 + 3U`. Modulo `3`, the characteristic polynomial of `U` is `x⁴ - x² - 1`. -/
private def U : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 3, -3, 1; -1, -3, 0, 0; 0, 0, -1, 0]

set_option synthInstance.maxSize 1000 in
private theorem irreducible_mod_three (u v : Fin 4 → ℤ) (h : ∀ k, 3 ∣ u ⬝ᵥ (U ^ k *ᵥ v)) :
    (∀ i, 3 ∣ u i) ∨ ∀ i, 3 ∣ v i := by
  have table : ∀ p q r s a b c d : ZMod 3, p * a + q * b + r * c + s * d = 0 → p * b + q * (a + d) - r * a - s * c = 0 →
      p * (a + d) + q * (b - c) - r * b + s * a = 0 → p * (b - c) + q * (a + d + a) - r * (a + d) + s * b = 0 →
      (p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0) ∨ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by decide +kernel
  have dvd (z : ℤ) : 3 ∣ z ↔ (z : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).symm
  have three : (3 : ZMod 3) = 0 := rfl
  simp only [dvd] at h ⊢
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  refine table _ _ _ _ _ _ _ _ (.trans ?_ (h 0)) (.trans ?_ (h 1)) (.trans ?_ (h 2)) (.trans ?_ (h 3)) <;>
    simp only [pow_succ', pow_zero, ← mulVec_mulVec, one_mulVec] <;>
    simp [U, mulVec, dotProduct, Fin.sum_univ_succ, three] <;> ring

/-- There is a pseudo-Anosov class on the closed surface of genus two, and on the same surface with a puncture. -/
theorem exists_isPseudoAnosov (closed : Bool) :
    ∃ f : MappingClass, f.S.closed = closed ∧ f.S.T.genus = 2 ∧ f.IsPseudoAnosov := by
  have hW : IsBoundaryWord octagon := ⟨by decide, by decide, by decide, fun P chain => by
    simp [octagon] at chain
    simp only [Prod.forall, Fin.forall_fin_succ, Bool.forall_bool]
    simp_all⟩
  have M := hW.marking
  have genus : M.T.genus = 2 := by
    have : M.T.size + 6 = 24 := M.size_eq
    rw [Triangulation.genus, M.vertices_eq]
    omega
  have : M.T.IsClosed := ⟨M.vertices_eq, genus.ge⟩
  obtain ⟨F, acts⟩ := M.exists_induces (ψ := stir) (by decide +kernel)
  have none := not_hasFiniteOrbit hW acts (closed := closed) (fun _ => ⟨M.vertices_eq, genus.ge⟩) fun n pos u v => by
    rw [show onHomology stir = 1 + 3 * U by decide +kernel]
    exact eq_zero_of_forall_pow irreducible_mod_three pos
  refine ⟨⟨⟨M.T, closed, _⟩, F, acts.isLift⟩, rfl, genus, fun ⟨n, pos, δ, mem, inner⟩ => ?_, none⟩
  obtain ⟨γ, hγ, -⟩ := Circle.exists_isCurve (default : M.T.Circle)
  exact none γ ⟨hγ, n, pos, δ, mem, inner γ hγ.mem⟩

end Sanity

end MappingClasses
