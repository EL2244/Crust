import WorstCaseEquivalence.Background.RationalMatrices
import WorstCaseEquivalence.Lattice.Integrality

/-!
# Central elements that tell the components apart

The Galois group acts on characters by replacing `g` with a power `gᵏ`, for `k` prime to the order. So the mean of these powers,
averaged over conjugates, acts on each rational component `E` as the small fraction `tr (E g) / tr E`. This will let us find the
components without factoring polynomials, where the paper cites Friedl and Rónyai.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv Finset Matrix
open scoped BigOperators Nat

/-! ## Means over the units -/

/-- The numbers below `N` that are prime to it. -/
def unitsBelow (N : ℕ) : Finset ℕ := {k ∈ range N | N.gcd k = 1}

theorem mem_unitsBelow {k N : ℕ} : k ∈ unitsBelow N ↔ k < N ∧ k.Coprime N := by simp [unitsBelow, Nat.gcd_comm]

theorem card_unitsBelow_ne_zero {N : ℕ} (pos : 0 < N) : (#(unitsBelow N) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.totient_pos.2 pos).ne'

private theorem expect_units {N : ℕ} [NeZero N] (f : ℕ → ℚ) : 𝔼 u : (ZMod N)ˣ, f u.1.val = 𝔼 k ∈ unitsBelow N, f k :=
  expect_bij (fun u _ => u.1.val) (fun u _ => mem_unitsBelow.2 ⟨u.1.val_lt, ZMod.val_coe_unit_coprime u⟩) (fun _ _ => rfl)
    (fun _ _ _ _ h => Units.ext (ZMod.val_injective N h))
    fun k hk => ⟨ZMod.unitOfCoprime k (mem_unitsBelow.1 hk).2, mem_univ _, ZMod.val_cast_of_lt (mem_unitsBelow.1 hk).1⟩

/-- A random unit modulo `N` is a random unit modulo each divisor `ℓ`. -/
theorem mean_unitsBelow {ℓ N : ℕ} {f : ℕ → ℚ} (pos : 0 < N) (dvd : ℓ ∣ N) (periodic : ∀ k, f (k % ℓ) = f k) :
    𝔼 k ∈ unitsBelow N, f k = 𝔼 k ∈ unitsBelow ℓ, f k := by
  have := NeZero.of_pos pos
  have := NeZero.of_pos (Nat.pos_of_dvd_of_pos dvd pos)
  have uniform (F : (ZMod ℓ)ˣ → ℚ) : 𝔼 u, F (ZMod.unitsMap dvd u) = 𝔼 v, F v := by
    have left (u) : 𝔼 v, F (u * v) = 𝔼 v, F v := Fintype.expect_equiv (.mulLeft u) _ _ fun _ => rfl
    have right (v) : 𝔼 u, F (ZMod.unitsMap dvd u * v) = 𝔼 u, F (ZMod.unitsMap dvd u) := by
      obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective dvd v
      exact Fintype.expect_equiv (.mulRight v) _ _ (by simp)
    simpa only [left, right, Fintype.expect_const] using (expect_comm univ univ fun u v => F (ZMod.unitsMap dvd u * v)).symm
  rw [← expect_units, ← expect_units, ← uniform]
  simp only [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast, periodic]

/-! ## Powers prime to the order have the same rational traces -/

variable {n : ℕ} {G : Subgroup (Perm (Fin n))} {E : Square ℚ n} {g : Perm (Fin n)}

private theorem pow_factorial (g : Perm (Fin n)) : g ^ n ! = 1 := by simpa [Fintype.card_perm] using pow_card_eq_one (x := g)

/-- For a large prime `p`, the two traces are small integers that agree modulo `p`. -/
theorem IsCentral.trace_pow_prime (hE : IsCentral G E) (idem : E * E = E) (hg : g ∈ G) {p : ℕ} (prime : p.Prime)
    (large : 2 * n < p) : (E * permMatrix ℚ (g ^ p)).trace = (E * permMatrix ℚ g).trace := by
  have := Fact.mk prime
  have lt : n < p := by omega
  obtain ⟨s, hs, s_le⟩ := hE.exists_trace_eq_int idem (G.pow_mem hg p)
  obtain ⟨t, ht, t_le⟩ := hE.exists_trace_eq_int idem hg
  have congruent : (s : 𝔽 p) = t := by
    have residue (g) := ((hE.isReduction idem lt).mul (.perm g)).trace.2
    have fermat := FiniteField.trace_pow_card (reduce p E * permMatrix (𝔽 p) g)
    rw [FiniteField.pow_card, 𝔽.card, Commute.mul_pow ((hE.isCentral_reduce idem lt).comm g hg).symm,
      IsIdempotentElem.pow_eq (hE.reduce_idem idem lt) prime.ne_zero,
      ← show permMatrix (𝔽 p) (g ^ p) = permMatrix (𝔽 p) g ^ p from map_pow (permMatrixHom (R := 𝔽 p)) g p] at fermat
    simpa only [← residue, hs, ht, Rat.cast_intCast] using fermat
  have dvd : (p : ℤ) ∣ s - t := (CharP.intCast_eq_zero_iff (𝔽 p) p _).1 (by push_cast; rw [congruent, sub_self])
  rw [abs_le] at s_le t_le
  rw [hs, ht, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega))]

/-- By Dirichlet's theorem, any exponent that is prime to the order may be taken to be such a prime. -/
theorem IsCentral.trace_pow_unit (hE : IsCentral G E) (idem : E * E = E) (hg : g ∈ G) {k : ℕ} (unit : k.Coprime n !) :
    (E * permMatrix ℚ (g ^ k)).trace = (E * permMatrix ℚ g).trace := by
  obtain ⟨p, large, prime, same⟩ := Nat.forall_exists_prime_gt_and_modEq (2 * n) n.factorial_ne_zero unit
  rw [← pow_eq_pow_of_modEq same (pow_factorial g), hE.trace_pow_prime idem hg prime large]

/-! ## The rational part of a permutation -/

/-- The mean of the powers of `g` that generate the same group. -/
def rationalPart (g : Perm (Fin n)) : Square ℚ n := (#(unitsBelow n !) : ℚ)⁻¹ • ∑ k ∈ unitsBelow n !, permMatrix ℚ (g ^ k)

/-- The mean over a cyclic group is a projection. -/
private theorem sum_powers_mem {L : ℕ} (hg : g ∈ G) (order : g ^ L = 1) :
    ∑ k ∈ range L, permMatrix ℚ (g ^ k) ∈ Submodule.span ℚ {P | P ∈ groupAlgebra ℚ G ∧ P * P = P} := by
  obtain rfl | ne := eq_or_ne L 0
  · simp
  have shift : permMatrix ℚ g * ∑ k ∈ range L, permMatrix ℚ (g ^ k) = ∑ k ∈ range L, permMatrix ℚ (g ^ k) := by
    have := (sum_range_succ' (fun k => permMatrix ℚ (g ^ k)) L).symm.trans (sum_range_succ _ L)
    simpa only [order, pow_zero, add_left_inj, pow_succ', permMatrix_mul, ← Finset.mul_sum] using this
  have shifts (j : ℕ) : permMatrix ℚ (g ^ j) * ∑ k ∈ range L, permMatrix ℚ (g ^ k) = ∑ k ∈ range L, permMatrix ℚ (g ^ k) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, permMatrix_mul, mul_assoc, shift, ih]
  replace ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ne
  refine (Submodule.smul_mem_iff _ (inv_ne_zero ne)).1 (Submodule.subset_span
    ⟨Subalgebra.smul_mem _ (sum_mem fun k _ => groupAlgebra.perm_mem (G.pow_mem hg k)) _, ?_⟩)
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, sum_congr rfl fun j _ => shifts j, sum_const, card_range,
    ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ ne]

open ArithmeticFunction in
/-- By Möbius inversion, the rational part is a combination of such projections. -/
theorem rationalPart_mem_span (hg : g ∈ G) : rationalPart g ∈ Submodule.span ℚ {P | P ∈ groupAlgebra ℚ G ∧ P * P = P} := by
  refine Submodule.smul_mem _ _ ?_
  have sieve (k : ℕ) (X : Square ℚ n) :
      (if (n !).gcd k = 1 then X else 0) = ∑ d ∈ (n !).divisors, moebius d • if d ∣ k then X else 0 := by
    have common : {d ∈ (n !).divisors | d ∣ k} = ((n !).gcd k).divisors := by ext; simp [Nat.dvd_gcd_iff, n.factorial_ne_zero]
    simp only [smul_ite, smul_zero, ← sum_filter, ← sum_smul]
    rw [common, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply, ite_smul, one_smul, zero_smul]
  simp only [unitsBelow, sum_filter, sieve]
  rw [sum_comm]
  refine sum_mem fun d hd => ?_
  have pos := Nat.pos_of_mem_divisors hd
  obtain ⟨L, hL⟩ := Nat.dvd_of_mem_divisors hd
  have multiples : {k ∈ range (d * L) | d ∣ k} = (range L).image (d * ·) := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    exact ⟨by rintro ⟨lt, j, rfl⟩; exact ⟨j, Nat.lt_of_mul_lt_mul_left lt, rfl⟩, by rintro ⟨j, lt, rfl⟩; simpa [pos]⟩
  rw [← smul_sum, ← sum_filter, hL, multiples, sum_image fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left pos]
  simpa only [pow_mul] using zsmul_mem (sum_powers_mem (G.pow_mem hg d) (by rw [← pow_mul, ← hL, pow_factorial])) (moebius d)

/-- **On a component, the class average of the rational part of `g` is the scalar `tr (E g) / tr E`.** -/
theorem IsComponent.mul_classAverage_rationalPart (hE : IsComponent G E) (hg : g ∈ G) :
    E * classAverage G (rationalPart g) = ((E * permMatrix ℚ g).trace / E.trace) • E := by
  have trace : (E * rationalPart g).trace = (E * permMatrix ℚ g).trace := by
    rw [rationalPart, Matrix.mul_smul, trace_smul, Finset.mul_sum, trace_sum,
      sum_congr rfl fun k hk => hE.trace_pow_unit hE.idem hg (mem_unitsBelow.1 hk).2, sum_const, ← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (card_unitsBelow_ne_zero (Nat.factorial_pos _))]
  rw [← trace, ← classAverageMap_apply]
  have mem := rationalPart_mem_span hg
  generalize rationalPart g = X at mem
  induction mem using Submodule.span_induction with
  | mem P hP => rw [classAverageMap_apply, hE.mul_classAverage_of_idem charAbove_rat hP.1 hP.2]
  | zero => simp
  | add X Y _ _ hX hY => rw [map_add, mul_add, hX, hY, mul_add, trace_add, add_div, add_smul]
  | smul c X _ hX => rw [map_smul, Matrix.mul_smul, hX, Matrix.mul_smul, trace_smul, smul_smul, smul_eq_mul, mul_div_assoc]

theorem rationalPart_mem (hg : g ∈ G) : rationalPart g ∈ groupAlgebra ℚ G :=
  (Submodule.span_le (p := (groupAlgebra ℚ G).toSubmodule)).2 (fun _ h => h.1) (rationalPart_mem_span hg)

/-- The rational part can be computed one cycle at a time. -/
theorem ptime_rationalPart {α : Type} {e : α → Tree} {n : α → ℕ} {g : ∀ a, Perm (Fin (n a))} (hn : PTime e n) (hg : PTime e g) :
    PTime e fun a => rationalPart (g a) := by
  obtain ⟨ℓ, hℓ, cycle⟩ := PDec.exists_ptime (e := ext e fun a => Fin (n a)) (ι := fun p => Fin (n p.1 + 1))
    (p := fun p ℓ => 0 < ℓ.val ∧ (g p.1 ^ ℓ.val) p.2 = p.2) (by ptime) (by ptime) fun ⟨a, j⟩ =>
      ⟨⟨MulAction.period (g a) j, Nat.lt_succ_of_le (Function.minimalPeriod_le_card.trans_eq (Fintype.card_fin _))⟩,
        MulAction.period_pos_of_orderOf_pos (orderOf_pos (g a)) j, MulAction.pow_period_smul (g a) j⟩
  refine ptime_ratMatrix (.fin hn) (.fin hn) <| .congr (f := fun p =>
    (∑ k ∈ unitsBelow (ℓ ⟨p.1.1, p.2⟩), if p.1.2 = (g p.1.1 ^ k) p.2 then (1 : ℚ) else 0) / #(unitsBelow (ℓ ⟨p.1.1, p.2⟩))) ?_ ?_
  · have : PTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p => ℓ ⟨p.1.1, p.2⟩ := hℓ⟪fun p => ⟨p.1.1, p.2⟩⟫
    polytime
  rintro ⟨⟨a, i⟩, j⟩
  obtain ⟨pos, returns⟩ := cycle ⟨a, j⟩
  rw [← expect_eq_sum_div_card, ← mean_unitsBelow (n a).factorial_pos (Nat.dvd_factorial pos (ℓ ⟨a, j⟩).is_le) fun k => ?_]
  · simp only [expect_eq_sum_div_card, rationalPart, Matrix.smul_apply, Matrix.sum_apply, permMatrix_apply, smul_eq_mul,
      inv_mul_eq_div]
  · conv_rhs => rw [← k.mod_add_div (ℓ ⟨a, j⟩), pow_add, Perm.mul_apply, pow_mul, Perm.pow_apply_eq_self_of_apply_eq_self returns]

end WorstCaseEquivalence
