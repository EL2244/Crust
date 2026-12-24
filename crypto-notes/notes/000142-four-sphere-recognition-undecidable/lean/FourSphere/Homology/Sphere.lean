import FourSphere.Homology.Comparison
import FourSphere.Homology.Duality
import FourSphere.Homology.Euler
import FourSphere.Homology.LowDimensions

/-!
# Recognizing a homology 4-sphere

This is the paper's argument. A perfect fundamental group leaves no homology in dimension 1, and by duality none in
dimension 3. If the Euler characteristic is 2, then over the rationals there is none in dimension 2 either, and only the
orientation in dimension 4. Torsion in dimension 2 would show up in dimension 3 with finite coefficients.
-/
namespace FourSphere

open Finset Module

namespace Homology

variable {K : SimplicialComplex} {k : ℕ}

theorem IsOrientation.cast {o : Finset ℕ → ℤ} (ho : IsOrientation K o) (A : Type) [CommRing A] :
    IsOrientation K fun σ => (o σ : A) :=
  ⟨funext fun τ => by simp [boundary_cast, ho.cycle], fun σ => by rw [← Int.cast_mul, ho.sign, Int.cast_one]⟩

/-! ## Counting dimensions -/

/-- The boundary map between finite-dimensional spaces of rational chains. -/
def rationalBoundary (K : SimplicialComplex) (k : ℕ) : (level K (k + 1) → ℚ) →ₗ[ℚ] level K k → ℚ :=
  (Matrix.of fun (τ : level K k) (σ : level K (k + 1)) => (incidence σ τ : ℚ)).mulVecLin

theorem rationalBoundary_apply (c : Finset ℕ → ℚ) : rationalBoundary K k (fun σ => c σ) = fun τ => boundary K k c τ.1 :=
  funext fun τ => sum_coe_sort _ fun σ => incidence σ τ * c σ

theorem exists_extension (c : level K k → ℚ) : ∃ c' : Finset ℕ → ℚ, c = fun σ => c' σ.1 :=
  (Subtype.val_injective.surjective_comp_right c).imp fun _ => Eq.symm

theorem mem_ker_rationalBoundary {c : Finset ℕ → ℚ} :
    (fun σ => c σ.1) ∈ LinearMap.ker (rationalBoundary K k) ↔ boundary K k c = 0 := by
  rw [LinearMap.mem_ker, rationalBoundary_apply]
  exact ⟨fun h => funext fun τ => (em (τ ∈ level K k)).elim (congrFun h ⟨τ, ·⟩) (boundary_eq_zero c),
    fun h => funext (congrFun h ·)⟩

theorem range_le_ker : LinearMap.range (rationalBoundary K (k + 1)) ≤ LinearMap.ker (rationalBoundary K k) := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨c, rfl⟩ := exists_extension c
  rw [rationalBoundary_apply, mem_ker_rationalBoundary, boundary_boundary]

theorem acyclic_iff_finrank : Acyclic K ℚ k ↔
    finrank ℚ (LinearMap.ker (rationalBoundary K k)) ≤ finrank ℚ (LinearMap.range (rationalBoundary K (k + 1))) := by
  refine ⟨fun h => Submodule.finrank_mono fun z hz => ?_, fun h z hz => ?_⟩
  · obtain ⟨z, rfl⟩ := exists_extension z
    obtain ⟨c, eq⟩ := h z (mem_ker_rationalBoundary.1 hz)
    exact ⟨_, (rationalBoundary_apply c).trans (funext fun τ => eq τ τ.2)⟩
  · obtain ⟨c, eq⟩ := (Submodule.eq_of_le_of_finrank_le range_le_ker h).ge (mem_ker_rationalBoundary.2 hz)
    obtain ⟨c, rfl⟩ := exists_extension c
    exact ⟨c, fun τ hτ => congrFun ((rationalBoundary_apply c).symm.trans eq) ⟨τ, hτ⟩⟩

theorem euler_eq_levels (dimension : ∀ σ ∈ K.faces, σ.card ≤ 5) : euler K.space =
    (level K 1).card - (level K 2).card + (level K 3).card - (level K 4).card + (level K 5).card := by
  simp only [euler_space, level, card_filter, Nat.cast_sum, ← sum_sub_distrib, ← sum_add_distrib, ← card_eq_zero]
  refine sum_congr rfl fun σ hσ => ?_
  have := dimension σ hσ
  generalize σ.card = n at this
  interval_cases n <;> rfl

/-- A manifold has a simplex of full dimension, because the 3-skeleton is thin. -/
theorem level_five_nonempty (manifold : IsPLManifold 4 K.space) (ne : K.space.Nonempty) : (level K 5).Nonempty := by
  obtain ⟨χ, chart, -⟩ := manifold _ ne.choose_spec
  obtain ⟨y, hy, generic⟩ := (thin_skeleton chart 3).exists_notMem Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩
  have off : χ y ∈ offSkeleton K 3 := by_contra fun h => generic ⟨hy, h⟩
  exact ⟨_, mem_level.2 ⟨support_mem_faces off.1, (card_le_five manifold (support_mem_faces off.1)).antisymm off.2⟩⟩

/-- The rational homology, from the Euler characteristic. -/
theorem rational_homology (manifold : IsPLManifold 4 K.space) (connected : IsPathConnected K.space)
    (potentials : HasPotentials K.space) (χ : euler K.space = 2) {o : Finset ℕ → ℚ} (ho : IsOrientation K o) :
    Acyclic K ℚ 2 ∧ ∀ c, boundary K 4 c = 0 → ∃ q : ℚ, ∀ σ ∈ level K 5, c σ = q * o σ := by
  obtain ⟨σ, hσ⟩ := level_five_nonempty manifold connected.nonempty
  have line : ℚ ∙ (fun σ : level K 5 => o σ) ≤ LinearMap.ker (rationalBoundary K 4) :=
    (Submodule.span_singleton_le_iff_mem ..).2 (mem_ker_rationalBoundary.2 ho.cycle)
  have one : finrank ℚ (ℚ ∙ fun σ : level K 5 => o σ) = 1 :=
    finrank_span_singleton fun e => by simpa [show o σ = 0 from congrFun e ⟨σ, hσ⟩] using ho.sign σ
  have augmented : finrank ℚ (LinearMap.range (rationalBoundary K 0)) ≠ 0 := fun zero => by
    obtain ⟨c, one⟩ := exists_boundary_eq_one (A := ℚ) connected.nonempty
    have : boundary K 0 c = 0 :=
      mem_ker_rationalBoundary.1 (by simp [LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 zero)])
    simp [this] at one
  have count : finrank ℚ (LinearMap.ker (rationalBoundary K 2)) ≤ finrank ℚ (LinearMap.range (rationalBoundary K 3)) ∧
      finrank ℚ (LinearMap.ker (rationalBoundary K 4)) ≤ 1 := by
    let nullity (k) := finrank ℚ (LinearMap.ker (rationalBoundary K k))
    let rank (k) := finrank ℚ (LinearMap.range (rationalBoundary K k))
    have chains (k) : (level K (k + 1)).card = rank k + nullity k := by
      simpa using (rationalBoundary K k).finrank_range_add_finrank_ker.symm
    have le (k) : rank (k + 1) ≤ nullity k := Submodule.finrank_mono range_le_ker
    have : rank 0 ≠ 0 := augmented
    have : rank 1 ≤ nullity 0 := le 0
    have : nullity 1 ≤ rank 2 := acyclic_iff_finrank.1 (acyclic_one potentials)
    have : rank 3 ≤ nullity 2 := le 2
    have : nullity 3 ≤ rank 4 := acyclic_iff_finrank.1 (ho.acyclic_three manifold potentials)
    have : 1 ≤ nullity 4 := one.ge.trans (Submodule.finrank_mono line)
    simp only [euler_eq_levels fun _ => card_le_five manifold, chains] at χ
    show nullity 2 ≤ rank 3 ∧ nullity 4 ≤ 1
    omega
  refine ⟨acyclic_iff_finrank.2 count.1, fun c cycle => ?_⟩
  obtain ⟨q, eq⟩ := Submodule.mem_span_singleton.1
    ((Submodule.eq_of_le_of_finrank_le line (count.2.trans one.ge)).ge (mem_ker_rationalBoundary.2 cycle))
  exact ⟨q, fun σ hσ => (congrFun eq ⟨σ, hσ⟩).symm⟩

/-! ## Integer coefficients -/

/-- There is no torsion in dimension `k` if there is no homology in dimension `k + 1` modulo any number. -/
theorem Acyclic.of_rational (h : Acyclic K ℚ k) (modular : ∀ n : ℕ, Acyclic K (ZMod n) (k + 1)) : Acyclic K ℤ k := by
  intro z cycle
  obtain ⟨c, bounds⟩ := h (fun τ => z τ) (funext fun _ => by simp [boundary_cast, cycle])
  obtain ⟨n, pos, clears⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∀ σ ∈ level K (k + 2), ∃ b : ℤ, b = n * c σ := by
    refine ⟨∏ σ ∈ level K (k + 2), (c σ).den, (prod_pos fun σ _ => (c σ).den_pos).ne', fun σ hσ => ?_⟩
    obtain ⟨r, eq⟩ := dvd_prod_of_mem (fun σ => (c σ).den) hσ
    exact ⟨(c σ).num * r, by rw [eq]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  choose! b hb using clears
  -- The multiple `n z` bounds `b`, which is a cycle modulo `n`, and hence a boundary modulo `n`.
  have multiple (τ) (hτ : τ ∈ level K (k + 1)) : boundary K (k + 1) b τ = n * z τ := Int.cast_injective (α := ℚ) <| by
    rw [← boundary_cast, boundary_congr (c' := (n : ℚ) • c) hb]
    simp [bounds τ hτ]
  obtain ⟨e, he⟩ := modular n (fun σ => b σ) <| funext fun τ => by
    by_cases hτ : τ ∈ level K (k + 1)
    exacts [by simp [boundary_cast, multiple τ hτ], boundary_eq_zero _ hτ]
  choose e' lifts using fun ρ => ZMod.intCast_surjective (e ρ)
  simp only [← funext lifts, boundary_cast, ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  choose! d hd using he
  refine ⟨d, fun τ hτ => mul_left_cancel₀ (Nat.cast_ne_zero.2 pos) ?_⟩
  have := congrFun (boundary_congr (c := b - boundary K (k + 2) e') (c' := (n : ℤ) • d) hd) τ
  rwa [map_sub, map_smul, boundary_boundary, sub_zero, multiple τ hτ, eq_comm] at this

/-- The homology of a connected complex in dimension 0 is `ℤ`: a 0-chain bounds if its coefficients add up to zero. -/
theorem homology_zero (connected : IsPathConnected K.space) : Nonempty (K.homology 0 ≃+ ℤ) := by
  obtain ⟨c, one⟩ := exists_boundary_eq_one (A := ℤ) connected.nonempty
  refine nonempty_homology_equiv (LinearMap.proj ∅ ∘ₗ boundary K 0) ⟨c, trivial, one⟩ fun z _ =>
    ⟨fun ⟨b, bounds⟩ => congrFun ((boundary_congr bounds).symm.trans (boundary_boundary b)) ∅, fun zero => ?_⟩
  refine acyclic_zero connected z (funext fun τ => ?_)
  rcases eq_or_ne τ ∅ with rfl | ne
  exacts [zero, boundary_eq_zero z fun h => ne (card_eq_zero.1 (mem_level.1 h).2)]

/-- If every rational 4-cycle is a multiple of the orientation, then the orientation generates the top homology. -/
theorem IsOrientation.homology_four {o : Finset ℕ → ℤ} (ho : IsOrientation K o) (five : (level K 5).Nonempty)
    (six : level K 6 = ∅) (top : ∀ c, boundary K 4 c = 0 → ∃ q : ℚ, ∀ σ ∈ level K 5, c σ = q * o σ) :
    Nonempty (K.homology 4 ≃+ ℤ) := by
  obtain ⟨σ₀, hσ₀⟩ := five
  have none (b : Finset ℕ → ℤ) (σ) : boundary K 5 b σ = 0 := by rw [boundary_apply, six, sum_empty]
  refine nonempty_homology_equiv (LinearMap.proj σ₀) ⟨o σ₀ • o, (cycles K 4).zsmul_mem ho.cycle _, ho.sign σ₀⟩
    fun z (cycle : boundary K 4 z = 0) => ⟨fun ⟨b, bounds⟩ => (bounds σ₀ hσ₀).symm.trans (none b σ₀),
      fun (zero : z σ₀ = 0) => ⟨0, fun σ hσ => ?_⟩⟩
  obtain ⟨q, multiple⟩ := top (fun σ => z σ) (funext fun τ => by simp [boundary_cast, cycle])
  obtain rfl : q = 0 := by simpa [zero, left_ne_zero_of_mul_eq_one (ho.sign σ₀)] using multiple σ₀ hσ₀
  simpa [eq_comm] using multiple σ hσ

end Homology

open Homology

/-- **A closed 4-manifold with a perfect fundamental group and Euler characteristic 2 is a homology sphere.** -/
theorem hasHomologyOfSphere_of_perfect {G : Type} [Group G] (M : TriangulatedManifold 4) (m : Marking M.1.space G)
    (perfect : Group.IsPerfect G) (χ : euler M.1.space = 2) : M.1.HasHomologyOfSphere 4 := by
  obtain ⟨K, manifold, connected⟩ := M
  have potentials := hasPotentials_of_perfect m perfect
  obtain ⟨o, ho⟩ := exists_orientation manifold potentials
  obtain ⟨middle, top⟩ := rational_homology manifold connected potentials χ (ho.cast ℚ)
  have above (k) : level K (k + 6) = ∅ := filter_eq_empty_iff.2 fun σ hσ => by have := card_le_five manifold hσ; omega
  exact ⟨homology_zero connected, ho.homology_four (level_five_nonempty manifold connected.nonempty) (above 0) top, fun
    | 1, _, _ => subsingleton_homology_iff.2 (acyclic_one potentials)
    | 2, _, _ =>
      subsingleton_homology_iff.2 (middle.of_rational fun n => (ho.cast (ZMod n)).acyclic_three manifold potentials)
    | 3, _, _ => subsingleton_homology_iff.2 (ho.acyclic_three manifold potentials)
    | k + 5, _, _ => subsingleton_homology_iff.2 (acyclic_of_level_eq_empty (above k))⟩

end FourSphere
