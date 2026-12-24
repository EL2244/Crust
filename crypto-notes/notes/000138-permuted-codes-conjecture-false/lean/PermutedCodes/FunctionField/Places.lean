import PermutedCodes.FunctionField.Order

/-!
# Places exist

Every transcendental function has a pole (Stichtenoth, Section 1.1). By Chevalley's theorem, some valuation ring contains the
constants and not that function. In a function field every proper valuation ring `O` is discrete, because `O / f O` has
dimension at most `[F : K(f)]`. So it is the ring of a place.
-/

noncomputable section

namespace PermutedCodes

open Finset Module Polynomial
open scoped IntermediateField

variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι] {x f g : F} {u : ι → F} {n : ℕ}

/-! ## The dimension of `O / x O` -/

variable (K) in
/-- The ring `O` contains the constants and the `u i`, which are linearly independent over `K` modulo `x O`. -/
structure IndependentMod (O : Subring F) (x : F) (u : ι → F) : Prop where
  const : ∀ a : K, algebraMap K F a ∈ O
  mem : ∀ i, u i ∈ O
  independent : ∀ c : ι → K, (∑ i, c i • u i) / x ∈ O → ∀ i, c i = 0

/-- Independence modulo `x` lifts to `K[x]`: the constant terms of a relation vanish, and then we divide by `x`. -/
theorem IndependentMod.eq_zero {O : Subring F} (hu : IndependentMod K O x u) (hx : x ∈ O) (x0 : x ≠ 0) (p : ι → K[X])
    (hp : ∑ i, aeval x (p i) * u i = 0) (i : ι) : p i = 0 := by
  have step (p : ι → K[X]) (hp : ∑ i, aeval x (p i) * u i = 0) :
      (∀ i, (p i).coeff 0 = 0) ∧ ∑ i, aeval x (p i).divX * u i = 0 := by
    have split : ∑ i, (p i).coeff 0 • u i = -(∑ i, aeval x (p i).divX * u i) * x := by
      rw [neg_mul, eq_neg_iff_add_eq_zero, ← hp, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← divX_mul_X_add (p i)]
      simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.smul_def]
      ring
    have zero := hu.independent (fun i => (p i).coeff 0) <| by
      simp only [split, mul_div_cancel_right₀ _ x0]
      simp only [aeval_eq_sum_range, Algebra.smul_def]
      exact neg_mem (sum_mem fun i _ => mul_mem (sum_mem fun k _ => mul_mem (hu.const _) (pow_mem hx k)) (hu.mem i))
    exact ⟨zero, by simpa [zero, x0] using split.symm⟩
  ext k
  induction k generalizing p with
  | zero => simpa using (step p hp).1 i
  | succ k ih => simpa [coeff_divX] using ih _ (step p hp).2

/-- If `g O` is strictly smaller than `f O`, then `f` is one more independent element modulo `g`. -/
private theorem IndependentMod.cons {O : ValuationSubring F} {u : Fin n → F} (hu : IndependentMod K O.toSubring f u)
    (hf : f ∈ O) (lt : f / g ∉ O) : IndependentMod K O.toSubring g (Fin.cons f u : Fin (n + 1) → F) := by
  have f0 : f ≠ 0 := by rintro rfl; simp at lt
  have g0 : g ≠ 0 := by rintro rfl; simp at lt
  refine ⟨hu.const, Fin.cases hf hu.mem, fun c hc => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  have tail := hu.independent (fun i => c i.succ) <| by
    generalize ∑ i : Fin n, c i.succ • u i = s at hc
    rw [show s / f = (c 0 • f + s) / g * (f / g)⁻¹ - algebraMap K F (c 0) by rw [Algebra.smul_def]; field_simp; ring]
    exact sub_mem (mul_mem hc ((O.mem_or_inv_mem _).resolve_left lt)) (hu.const _)
  refine Fin.cases (by_contra fun c0 => lt ?_) tail
  simpa [tail, div_eq_mul_inv, Algebra.smul_def, mul_assoc, c0] using mul_mem (hu.const (c 0)⁻¹) hc

variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The dimension of `O / x O` is at most `[F : K(x)]`. -/
theorem IndependentMod.card_le {O : Subring F} (hu : IndependentMod K O x u) (hx : x ∈ O) (x0 : x ≠ 0) :
    Fintype.card ι ≤ finrank K⟮x⟯ F := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · simp
  have : FiniteDimensional K⟮x⟯ F := FunctionField.finiteDimensional_of_adjoin_transcendental <|
    transcendental_iff.2 fun p hp => hu.eq_zero hx x0 (fun _ => p) (by simp [hp]) i
  refine LinearIndependent.fintype_card_le_finrank (b := u) ?_
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin K {x}) K⟮x⟯, Fintype.linearIndependent_iff]
  intro c hc i
  choose p hp using fun i => Algebra.adjoin_mem_exists_aeval K x (c i).2
  exact Subtype.ext (by rw [← hp, hu.eq_zero hx x0 p (by simp only [hp]; exact hc) i]; simp)

/-! ## Valuation rings are discrete -/

section Discrete

variable (O : ValuationSubring F) (const : ∀ a : K, algebraMap K F a ∈ O)
include const

/-- The dimension of `O / f O` is finite, and grows strictly with the order of `f`. -/
private theorem exists_length : ∃ length : F → ℕ, ∀ f ∈ O, ∀ g, f / g ∉ O → length f < length g := by
  let sizes (f : F) := {n | ∃ u : Fin n → F, IndependentMod K O.toSubring f u}
  have bounded {f : F} (hf : f ∈ O) (f0 : f ≠ 0) : BddAbove (sizes f) :=
    ⟨finrank K⟮f⟯ F, fun _ ⟨_, hu⟩ => by simpa using hu.card_le hf f0⟩
  refine ⟨fun f => sSup (sizes f), fun f hf g lt => ?_⟩
  have f0 : f ≠ 0 := by rintro rfl; simp at lt
  have hg : g ∈ O := by simpa [f0] using mul_mem ((O.mem_or_inv_mem _).resolve_left lt) hf
  obtain ⟨u, hu⟩ := Nat.sSup_mem (s := sizes f) ⟨0, 0, const, fun i => i.elim0, fun _ _ i => i.elim0⟩ (bounded hf f0)
  exact le_csSup (bounded hg (by rintro rfl; simp at lt)) ⟨_, hu.cons hf lt⟩

/-- An ideal is generated by an element of least length. -/
private theorem isPrincipalIdealRing : IsPrincipalIdealRing O := by
  obtain ⟨length, grows⟩ := exists_length O const
  refine ⟨fun I => ?_⟩
  obtain rfl | ne := eq_or_ne I ⊥
  · infer_instance
  obtain ⟨t, ⟨ht, t0⟩, least⟩ :=
    (InvImage.wf (fun t : O => length t) wellFounded_lt).has_min {t | t ∈ I ∧ t ≠ 0} (I.ne_bot_iff.1 ne)
  refine ⟨t, le_antisymm (fun f hf => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ht)⟩
  have quotient : (f / t : F) ∈ O := by_contra fun lt => least f ⟨hf, by rintro rfl; simp at lt⟩ (grows f f.2 t lt)
  exact Submodule.mem_span_singleton.2 ⟨⟨_, quotient⟩, Subtype.ext (div_mul_cancel₀ (f : F) (mod_cast t0))⟩

/-- **Every proper valuation ring of a function field is the ring of a place.** -/
theorem exists_place_ring_eq (proper : x ∉ O) : ∃ P : Place K F, P.ring = O := by
  have := isPrincipalIdealRing O const
  have : IsDiscreteValuationRing O := .mk fun field => by
    obtain ⟨_, nonunit⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.1 (O.inv_mem_nonunits_iff.2 (.inr proper))
    obtain rfl : x = 0 := by simpa [field, Subtype.ext_iff] using nonunit
    exact proper O.zero_mem
  let p := IsDiscreteValuationRing.maximalIdeal O
  have ring (f : F) : p.valuation F f ≤ 1 ↔ f ∈ O :=
    ⟨fun h => let ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h; ha ▸ a.2, fun h => p.valuation_le_one ⟨f, h⟩⟩
  have := Valuation.IsTrivialOn.of_le_one (p.valuation F) fun a : K => (ring _).2 (const a)
  exact ⟨⟨p.valuation F, p.valuation_surjective F⟩, SetLike.ext ring⟩

end Discrete

/-- **A transcendental function has a pole.** -/
theorem exists_pole (hx : Transcendental K x) : ∃ P : Place K F, P.ord x < 0 := by
  have : IsIntegrallyClosedIn (integralClosure K F).toSubring F :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure K F) F)
  obtain ⟨O, le, proper⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure K F).toSubring)
    fun h : IsIntegral K x => hx h.isAlgebraic
  obtain ⟨P, rfl⟩ := exists_place_ring_eq O (fun a : K => le ((integralClosure K F).algebraMap_mem a)) proper
  exact ⟨P, not_le.1 (mt P.mem_ring.2 proper)⟩

omit [FunctionField K F] in
variable (K F) in
theorem transcendental_X : Transcendental K (algebraMap (RatFunc K) F .X) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc K) F).injective).2 RatFunc.transcendental_X

instance : Nonempty (Place K F) := (exists_pole (transcendental_X K F)).nonempty

end PermutedCodes
