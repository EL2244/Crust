import PermutedCodes.Tower.ArtinSchreier

/-!
# The genus of one step

Suppose that the poles of `u` can be reduced, place by place, to a divisor `S` by subtracting some `lhs w`. Then adjoining a
root `z` of `lhs z = u` takes the bound `g - 1` on the genus to `ℓ (g - 1) + (ℓ - 1) deg S`. This is usually read off from
the formula of Hurwitz. We need only the inequality, and prove it by counting functions: a polynomial in `z` has small poles
above a place if its coefficients in powers of `z - w` have, and those are linear conditions.
-/

noncomputable section

namespace PermutedCodes.Tower

open Finset Module Place Polynomial

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] {ℓ : ℕ} {g : ℤ}

/-- The polynomials with `ℓ` coefficients from a space `A`. -/
theorem exists_polynomials_over (A : Submodule K F) [FiniteDimensional K A] (ℓ : ℕ) : ∃ V : Submodule K F[X],
    FiniteDimensional K V ∧ finrank K V = ℓ * finrank K A ∧ ∀ p ∈ V, p ∈ degreeLT F ℓ ∧ ∀ i, p.coeff i ∈ A := by
  classical
  let φ : (Fin ℓ → A) →ₗ[K] F[X] := (ofFn (R := F) ℓ).restrictScalars K ∘ₗ A.subtype.compLeft (Fin ℓ)
  refine ⟨LinearMap.range φ, inferInstance, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (f := φ) ((injective_ofFn ℓ).comp A.injective_subtype.comp_left)]
    simp [finrank_pi_fintype]
  · rintro _ ⟨c, rfl⟩
    exact ⟨mem_degreeLT.2 (ofFn_degree_lt _), fun i => by obtain h | h := lt_or_ge i ℓ <;> simp [φ, h]⟩

/-- **Riemann's inequality for polynomials.** Bound the poles of the `i`-th coefficient by `D i`, where at each place `P` the
polynomial is expanded around its own centre `w P`. There are as many such polynomials as if all the centres were zero. -/
theorem exists_polynomials [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    (genus : GenusAtMost K F g) (ℓ : ℕ) {w : Place K F → F} {W E : Divisor K F}
    (effective : 0 ≤ W) (hw : ∀ P : Place K F, w P ∈ P.atLeast (-W P))
    (D : ℕ → Divisor K F) (hD : ∀ i, D i ≤ E) :
    ∃ V : Submodule K F[X], ∑ i ∈ range ℓ, (deg (D i) + 1 - g) ≤ finrank K V ∧
      ∀ p ∈ V, p ∈ degreeLT F ℓ ∧ ∀ (P : Place K F) i, (taylor (w P) p).coeff i ∈ P.atLeast (-D i P) := by
  -- Start with coefficients in a large space `L(B)`, and impose the conditions from the top down to the `k`-th.
  let B := E + (ℓ : ℤ) • W
  have descend (j k : ℕ) (h : k + j = ℓ) : ∃ V : Submodule K F[X], FiniteDimensional K V ∧
      ∑ i ∈ range ℓ, (deg (D i) + 1 - g) + ∑ i ∈ range k, (deg B - deg (D i)) ≤ finrank K V ∧
      ∀ p ∈ V, (p ∈ degreeLT F ℓ ∧ ∀ i, p.coeff i ∈ riemannRoch B) ∧
        ∀ P : Place K F, ∀ i ≥ k, (taylor (w P) p).coeff i ∈ P.atLeast (-D i P) := by
    induction j generalizing k with
    | zero =>
      obtain rfl : k = ℓ := h
      obtain ⟨V, finite, dim, hV⟩ := exists_polynomials_over (riemannRoch B) k
      refine ⟨V, finite, ?_, fun p hp => ⟨hV p hp, fun P i hi => by
        simp [mem_degreeLT_iff_coeff.1 (taylor_mem_degreeLT.2 (hV p hp).1) i hi]⟩⟩
      rw [← sum_add_distrib]
      exact (sum_le_sum fun i _ => le_trans (by omega) (genus B)).trans (by simp [dim])
    | succ j ih =>
      obtain ⟨V, finite, dim, hV⟩ := ih (k + 1) (by omega)
      have B_apply (P : Place K F) : B P = E P + ℓ * W P := rfl
      let φ (P : Place K F) : F[X] →ₗ[K] F := (lcoeff F k ∘ₗ taylor (w P)).restrictScalars K
      have bounded (p) (hp : p ∈ V) (P : Place K F) : φ P p ∈ P.atLeast (-B P) := by
        obtain ⟨⟨short, coeffs⟩, higher⟩ := hV p hp
        have shift := coeff_taylor_sub_mem (k := k) ((taylor_mem_degreeLT (r := w P)).2 short) (neg_nonpos.2 (effective P))
          (Submodule.neg_mem _ (hw P)) fun i hi => mem_of_le (higher P i hi) (neg_le_neg (hD i P))
        rw [taylor_taylor, neg_add_cancel, taylor_zero, mul_neg, ← neg_add, ← B_apply] at shift
        simpa [φ] using Submodule.sub_mem _ (mem_riemannRoch.1 (coeffs k) P) shift
      have cost := finrank_le_local_conditions V φ (fun P => -B P) (B - D k)
        (fun P => sub_nonneg.2 (le_add_of_le_of_nonneg (hD k P) (mul_nonneg (Int.natCast_nonneg ℓ) (effective P)))) bounded
      refine ⟨V ⊓ ⨅ P : Place K F, (P.atLeast (-B P + (B - D k) P)).comap (φ P),
        Submodule.finiteDimensional_of_le inf_le_left, ?_, fun p ⟨hp, new⟩ => ?_⟩
      · rw [sum_range_succ] at dim
        rw [map_sub] at cost
        omega
      refine ⟨(hV p hp).1, fun P i hi => ?_⟩
      rcases hi.eq_or_lt with rfl | lt
      exacts [mem_of_le ((Submodule.mem_iInf _).1 new P) (by rw [Finsupp.sub_apply]; omega), (hV p hp).2 P i lt]
  obtain ⟨V, -, dim, hV⟩ := descend ℓ 0 (zero_add ℓ)
  exact ⟨V, by rwa [sum_range_zero, add_zero] at dim, fun p hp => ⟨(hV p hp).1.1, fun P i => (hV p hp).2 P i i.zero_le⟩⟩

namespace IsArtinSchreier

variable [Fintype K] [Algebra K F'] [Algebra F F'] {u : F} {z : F'} (hz : IsArtinSchreier ℓ u z) (hK : IsSquareField K ℓ)
include hz hK

/-- If `u - lhs w` has a pole of order at most `s`, then so have the first `ℓ` powers of `z - w`. -/
theorem aeval_mem {P : Place K F} {P' : Place K F'} {e n s : ℤ} (above : P'.Over P e) {w : F} (hs : 0 ≤ s)
    (hw : u - lhs ℓ w ∈ P.atLeast (-s)) {p : F[X]} (hp : p ∈ degreeLT F ℓ)
    (coeffs : ∀ i, (taylor w p).coeff i ∈ P.atLeast (if i = 0 then n else n + s)) : aeval z p ∈ P'.atLeast (e * n) := by
  have order := min_ord_root (z := z - algebraMap F F' w) (u := u - lhs ℓ w) hK.two_le
    (by rw [lhs_sub hK, hz.root, map_sub, map_lhs]) above
  rw [show aeval z p = aeval (z - algebraMap F F' w) (taylor w p) by simp [taylor_apply, aeval_comp],
    aeval_eq_sum_range' (n := ℓ + 1) (by simpa [Nat.lt_succ_iff] using mem_degreeLT_succ.1 (degreeLT_mono ℓ.le_succ hp))]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Algebra.smul_def]
  refine mem_of_le (Place.mul_mem ((mem_above_iff above).2 (coeffs i))
    (Place.pow_mem (P'.mem_of_le_ord (min_le_right 0 _)) i)) ?_
  split_ifs with i0
  · simp [i0]
  have weak := mul_le_mul_of_nonneg_left
    (le_min (neg_nonpos.2 hs) ((P.mem_atLeast_of_nonpos (neg_nonpos.2 hs)).1 hw)) above.pos.le
  have few := mul_le_mul_of_nonpos_right (show (i : ℤ) ≤ ℓ by have := mem_range.1 hi; omega)
    (min_le_left 0 (P'.ord (z - algebraMap F F' w)))
  linarith

/-- **The genus of an Artin–Schreier extension.** The function `f` is any that has a pole. -/
theorem genusAtMost [IsScalarTower K F F'] [FiniteDimensional F F']
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]
    [Algebra (RatFunc K) F'] [IsScalarTower K (RatFunc K) F'] [FunctionField K F']
    (genus : GenusAtMost K F g) {S : Divisor K F} (effective : 0 ≤ S)
    (reduce : ∀ P : Place K F, ∃ w, u - lhs ℓ w ∈ P.atLeast (-S P)) {f : F} (hf : 0 < deg (poles K f)) :
    GenusAtMost K F' (ℓ * (g - 1) + (ℓ - 1) * deg S + 1) := by
  have two := hK.two_le
  -- Where `u` has no pole, the centre is zero, so one divisor `W` bounds the poles of all the centres.
  have centres (P : Place K F) : ∃ w, u - lhs ℓ w ∈ P.atLeast (-S P) ∧ (P.ord u = 0 → w = 0) := by
    by_cases unit : P.ord u = 0
    · exact ⟨0, mem_of_le (Submodule.sub_mem _ (P.mem_of_le_ord unit.ge) (lhs_regular (Submodule.zero_mem _)))
        (neg_nonpos.2 (effective P)), fun _ => rfl⟩
    · simpa [unit] using reduce P
  choose w reduced zero using centres
  let W : Divisor K F := .onFinset (principal K u).support (fun P => max 0 (-P.ord (w P))) fun P pole =>
    Finsupp.mem_support_iff.2 fun unit => pole (by simp [zero P unit])
  have degree : deg (poles K (algebraMap F F' f)) = ℓ * deg (poles K f) := by rw [deg_poles_algebraMap, hz.degree]
  refine genusAtMost_of_multiples (poles K (algebraMap F F' f)) (degree ▸ mul_pos (by omega) hf) fun n => ?_
  let E := (n : ℤ) • poles K f
  obtain ⟨V, dim, hV⟩ := exists_polynomials genus ℓ (w := w) (W := W) (E := E) (fun _ => le_max_left _ _)
    (fun P => P.mem_of_le_ord (by simp only [W, Finsupp.onFinset_apply]; omega)) (fun i => if i = 0 then E else E - S)
    fun i => by split_ifs <;> simp [effective]
  have small_poles (p : V) : aeval z p.1 ∈ riemannRoch ((n : ℤ) • poles K (algebraMap F F' f)) := by
    refine mem_riemannRoch.2 fun P' => ?_
    obtain ⟨P, e, above⟩ := P'.exists_below F
    refine mem_of_le (hz.aeval_mem hK (n := -E P) above (effective P) (reduced P) (hV p p.2).1 fun i =>
      mem_of_le ((hV p p.2).2 P i) (by split_ifs <;> simp)) (le_of_eq ?_)
    have : max 0 (-(e * P.ord f)) = e * max 0 (-P.ord f) := by rw [mul_max_of_nonneg _ _ above.pos.le, mul_zero, mul_neg]
    simp only [E, Finsupp.smul_apply, smul_eq_mul, poles_apply, above.ord_eq, this]
    ring
  have many := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict _ ((aeval (R := F) z).toLinearMap.restrictScalars K ∘ₗ V.subtype) small_poles)
    ((injective_iff_map_eq_zero _).2 fun p h => Subtype.ext (hz.independent p (hV p p.2).1 (congrArg Subtype.val h)))
  refine le_trans (le_of_eq ?_) (dim.trans (Int.ofNat_le.2 many))
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  simp only [sum_range_succ', Nat.succ_ne_zero, ite_false, ite_true, sum_const, card_range, nsmul_eq_mul, map_sub, E,
    map_zsmul, smul_eq_mul, degree]
  push_cast
  ring

end IsArtinSchreier

end PermutedCodes.Tower
