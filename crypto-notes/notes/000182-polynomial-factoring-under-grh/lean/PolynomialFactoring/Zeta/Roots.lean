import PolynomialFactoring.Zeta.Series
import PolynomialFactoring.Zeta.Size

/-!
# The field of a polynomial

Let `θ` be a root of a monic irreducible integer polynomial `f`, and let the integer `D` be a multiple of `f'(θ)`. Then
`D` lies in the different of `ℚ(θ)`, which bounds the discriminant. It also lies in the conductor of `ℤ[θ]`, so for a
prime `l` that does not divide `D`, the ideals of norm `l` correspond to the roots of `f` modulo `l`.
-/

namespace PolynomialFactoring

open Module NumberField Polynomial

section

variable {K : Type} [Field K] [NumberField K] {θ : 𝓞 K} {D l : ℕ}

theorem idealCount_eq_card_ringHom (prime : l.Prime) : idealCount K l = Nat.card (𝓞 K →+* ZMod l) := by
  have norm (I : Ideal (𝓞 K)) : I.absNorm = Nat.card (𝓞 K ⧸ I) := Submodule.cardQuot_apply I
  rw [idealCount, eq_comm]
  refine Nat.card_eq_of_bijective (fun φ => ⟨RingHom.ker φ, ?_⟩)
    ⟨fun φ ψ eq => ZMod.ringHom_eq_of_ker_eq φ ψ (Subtype.mk.inj eq), fun ⟨I, hI⟩ => ?_⟩
  · rw [norm, Nat.card_congr (φ.quotientKerEquivOfSurjective (ZMod.ringHom_surjective φ)).toEquiv, Nat.card_zmod]
  · rw [norm] at hI
    have := Nat.finite_of_card_ne_zero (hI.trans_ne prime.ne_zero)
    have := Fintype.ofFinite (𝓞 K ⧸ I)
    have e := (ZMod.ringEquivOfPrime (𝓞 K ⧸ I) prime (Nat.card_eq_fintype_card.symm.trans hI)).symm
    exact ⟨e.toRingHom.comp (Ideal.Quotient.mk I), Subtype.ext ((RingHom.ker_equiv_comp _ e).trans Ideal.mk_ker)⟩

/-- **The Dedekind–Kummer theorem,** for the primes of degree one. -/
theorem idealCount_eq_ncard_roots (mem : (D : 𝓞 K) ∈ conductor ℤ θ) (prime : l.Prime) (good : ¬ l ∣ D) :
    idealCount K l = {x : ZMod l | aeval x (minpoly ℤ θ) = 0}.ncard := by
  have := Fact.mk prime
  have value (φ : 𝓞 K →+* ZMod l) (g : ℤ[X]) : aeval (φ θ) g = φ (aeval θ g) := aeval_algHom_apply φ.toIntAlgHom θ g
  rw [idealCount_eq_card_ringHom prime, ← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun φ => ⟨φ θ, by simp [value]⟩) ⟨fun φ ψ eq => RingHom.ext fun a => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := Algebra.adjoin_mem_exists_aeval ℤ θ (mem a)
    have same : φ (D * a) = ψ (D * a) := by rw [← hg, ← value, ← value, Subtype.mk.inj eq]
    simpa [ZMod.natCast_eq_zero_iff, good] using same
  · rintro ⟨x, root : aeval x _ = 0⟩
    have coprime : ¬ l ∣ RingOfIntegers.exponent θ := fun dvd =>
      good (dvd.trans (Int.natCast_dvd_natCast.1 (Int.cast_mem_ideal_iff.1 (by simpa using mem))))
    let e := RingOfIntegers.ZModXQuotSpanEquivQuotSpan coprime
    have generator : e.symm (Ideal.Quotient.mk _ θ) = Ideal.Quotient.mk _ X :=
      e.symm_apply_eq.2 (by simpa using (RingOfIntegers.ZModXQuotSpanEquivQuotSpan_mk_apply coprime X).symm)
    refine ⟨(Ideal.Quotient.lift _ (evalRingHom x) fun g hg => ?_).comp (e.symm.toRingHom.comp (Ideal.Quotient.mk _)),
      by simp [generator]⟩
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (Ideal.mem_span_singleton.1 hg) ((eval_map _ _).trans root)

theorem fieldSize_le (ne : D ≠ 0) (mem : (D : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K)) :
    fieldSize K ≤ finrank ℚ K * (1 + Real.log D) + 1 := by
  have dvd := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.2 mem)
  rw [absNorm_differentIdeal K, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at dvd
  have := Real.log_le_log (Nat.cast_pos.2 (Int.natAbs_pos.2 (discr_ne_zero K)))
    (Nat.cast_le.2 (Nat.le_of_dvd (by positivity) dvd))
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs] at this
  unfold fieldSize
  linarith

end

/-- A polynomial has a small number field whose ideals count its roots. -/
theorem exists_numberField {f : ℤ[X]} (monic : f.Monic) (irreducible : Irreducible (f.map (algebraMap ℤ ℚ))) {D : ℕ}
    (ne : D ≠ 0) (mem : (D : ℤ[X]) ∈ Ideal.span {f, derivative f}) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), fieldSize K ≤ f.natDegree * (1 + Real.log D) + 1 ∧
      ∀ l, l.Prime → ¬ l ∣ D → idealCount K l = {x : ZMod l | aeval x f = 0}.ncard := by
  obtain ⟨K, _, _, basis, minimal⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (basis : PowerBasis ℚ K),
      minpoly ℚ basis.gen = f.map (algebraMap ℤ ℚ) := by
    have := Fact.mk irreducible
    refine ⟨AdjoinRoot (f.map (algebraMap ℤ ℚ)), inferInstance, inferInstance, ?_⟩
    exact ⟨AdjoinRoot.powerBasis (monic.map _).ne_zero, AdjoinRoot.minpoly_powerBasis_gen_of_monic (monic.map _)⟩
  have root : aeval basis.gen f = 0 := by rw [← aeval_map_algebraMap ℚ, ← minimal, minpoly.aeval]
  let θ : 𝓞 K := ⟨basis.gen, f, monic, root⟩
  have eq : minpoly ℤ θ = f := map_injective _ (algebraMap ℤ ℚ).injective_int (by
    rw [← RingOfIntegers.minpoly_coe, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe]
    exact minimal)
  have both : (D : 𝓞 K) ∈ conductor ℤ θ * differentIdeal ℤ (𝓞 K) := by
    obtain ⟨a, b, sum⟩ := Ideal.mem_span_pair.1 mem
    rw [conductor_mul_differentIdeal ℤ ℚ K θ basis.adjoin_gen_eq_top, Ideal.mem_span_singleton']
    rw [← eq] at sum
    exact ⟨aeval θ b, by simpa using congrArg (aeval θ) sum⟩
  obtain ⟨conductor, different⟩ := Ideal.mul_le_inf both
  refine ⟨K, _, ‹_›, ?_, fun l prime good => by rw [idealCount_eq_ncard_roots conductor prime good, eq]⟩
  rw [← monic.natDegree_map (algebraMap ℤ ℚ), ← minimal, basis.natDegree_minpoly, ← basis.finrank]
  exact fieldSize_le ne different

end PolynomialFactoring
