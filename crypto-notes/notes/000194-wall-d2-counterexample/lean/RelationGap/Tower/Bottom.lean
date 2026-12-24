import RelationGap.Tower.Levels

/-!
# The bottom of the tower

If there is no 2-cycle modulo any prime, then every integer 2-cochain agrees with a coboundary on any finite set of cells.
So the presentation complex itself is a level.
-/

namespace RelationGap.Tower

open Finsupp

variable {S J : Type} {r : J → FreeGroup S}

/-- Bézout: if no prime divides all coordinates of an integer vector, then some linear form is 1 on it. -/
theorem exists_form_eq_one {x : S →₀ ℤ} (h : ∀ p : ℕ, p.Prime → ¬ ∀ s, (p : ℤ) ∣ x s) :
    ∃ ψ : (S →₀ ℤ) →ₗ[ℤ] ℤ, ψ x = 1 := by
  obtain ⟨c, hc⟩ := x.support.gcd_eq_sum_mul x
  have unit : IsUnit (x.support.gcd x) := Int.isUnit_iff_natAbs_eq.2 <| Nat.eq_one_iff_not_exists_prime_dvd.2
    fun p prime hp => h p prime fun s => by
      by_cases hs : x s = 0
      · simp [hs]
      · exact (Int.ofNat_dvd_left.2 hp).trans (Finset.gcd_dvd (mem_support_iff.2 hs))
  exact ⟨linearCombination ℤ c, hc.symm.trans (Finset.normalize_gcd.symm.trans (normalize_eq_one.2 unit))⟩

/-- A linear form can take any values on the exponent sums of finitely many relators. -/
theorem exists_form (h : IndependentModPrimes r) (T : Finset J) (f : J → ℤ) :
    ∃ ψ : (S →₀ ℤ) →ₗ[ℤ] ℤ, ∀ j ∈ T, ψ (exponentSum (r j)) = f j := by
  classical
  induction T using Finset.induction_on generalizing f with
  | empty => exact ⟨0, by simp⟩
  | insert j T hj ih =>
    choose dual hdual using fun i => ih fun k => if k = i then 1 else 0
    -- Project along the span of the earlier relators.
    let π : (S →₀ ℤ) →ₗ[ℤ] S →₀ ℤ := LinearMap.id - ∑ i ∈ T, (dual i).smulRight (exponentSum (r i))
    have hπ (x) : π x = x - ∑ i ∈ T, dual i x • exponentSum (r i) := by simp [π]
    have old (k) (hk : k ∈ T) : π (exponentSum (r k)) = 0 := by simp [hπ, hdual _ k hk, hk]
    obtain ⟨χ, hχ⟩ := exists_form_eq_one (x := π (exponentSum (r j))) fun p prime dvd => by
      have := h p prime (single j 1 - ∑ i ∈ T, single i (dual i (exponentSum (r j))))
        (by simpa only [hπ, map_sub, map_sum, linearCombination_single, one_smul] using dvd) j
      exact prime.not_dvd_one (Int.natCast_dvd_natCast.1 (by simpa [single_apply, hj] using this))
    obtain ⟨ψ, hψ⟩ := ih f
    refine ⟨ψ + (f j - ψ (exponentSum (r j))) • χ ∘ₗ π, fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simp [hχ]
    · simp [old k hk, hψ k hk]

/-- The presentation complex is the bottom level. Its subgroup is ⊤, the whole free group. -/
theorem isLevel_bottom (h : IndependentModPrimes r) (w : FreeGroup S) (faces : Finset (Face r)) : IsLevel w faces ⊤ where
  mem := trivial
  loop_mem _ _ := trivial
  coboundary f hf := by
    classical
    obtain ⟨f', hf'⟩ := exists_factor Face.relator fun d hd e he same => hf d hd e he ⟨same, trivial⟩
    obtain ⟨ψ, hψ⟩ := exists_form h (faces.image Face.relator) f'
    refine ⟨fun g => ψ (exponentSum g), by simp [AdditiveOn], fun d hd => ?_⟩
    simpa [Face.loop, hf' d hd] using hψ _ (Finset.mem_image_of_mem _ hd)

end RelationGap.Tower
