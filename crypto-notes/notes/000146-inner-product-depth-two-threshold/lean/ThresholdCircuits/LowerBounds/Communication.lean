import ThresholdCircuits.LowerBounds.Rigidity
import ThresholdCircuits.LowerBounds.Classes
import Shared.Complexity.Boolean.Smolensky

/-!
# Inner product is outside the polynomial hierarchy of communication

This is Razborov's argument. A small circuit of constant depth mostly agrees with a polynomial of low degree modulo 3,
and each monomial in Alice's and Bob's bits is a matrix of rank 1.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset Filter Complexity

variable {n s h : ℕ}

/-- A circuit after preprocessing is close to a matrix of low rank modulo 3. -/
theorem lowRank_of_circuit {f : Bits n → Bits n → Bool} (hf : HasCircuitAfterPreprocessing f s h) {t : ℕ} (ht : 1 ≤ t) :
    ∃ L : Bits n → Bits n → ZMod 3, LowRank (ZMod 3) L ((2 * s + 1) ^ (2 * t) ^ h) ∧
      fraction (fun x y => L x y ≠ if f x y then -1 else 1) ≤ s / 3 ^ t := by
  have := Fact.mk Nat.prime_three
  obtain ⟨alice, bob, g, circuit, eq⟩ := hf
  let bits (p : Bits n × Bits n) := Sum.elim (alice p.1) (bob p.2)
  obtain ⟨g', ⟨P, degree, value⟩, close⟩ :=
    ((circuit.mono_gates fun _ => GateSet.andOr.andOrMod (m := 3)).razborov_smolensky ht).exists_close (law bits)
  have polynomial : HasDegreeLEIn (fun p => cubePoint (R := ZMod 3) (bits p))
      (fun p => if g' (bits p) then 1 else 0) ((2 * t) ^ h) := ⟨P, degree, fun p => value _⟩
  refine ⟨_, (LowRank.of_degree (R := 1) (fun i => ?_) (polynomial.add (.const 1))).mono (by simp [two_mul]),
    le_trans ?_ (close.trans (by simp))⟩
  · rcases i with i | i
    exacts [.left fun x => if alice x i then 1 else 0, .right fun y => if bob y i then 1 else 0]
  · refine Law.pr_mono (unif (Bits n × Bits n)) fun p ne (same : g' (bits p) = g (bits p)) => ne ?_
    simp only [eq, same]
    show (if g (bits p) then 1 else 0) + 1 = if g (bits p) then -1 else (1 : ZMod 3)
    cases g (bits p) <;> rfl

/-- By rigidity modulo 3, a circuit of depth `h` whose size has `r` bits satisfies `√n = O(r) ^ (h + 1)`. -/
theorem sqrt_le_of_circuit (rigid : ExplicitRigidity) (circuit : HasCircuitAfterPreprocessing (@innerProduct n) s h)
    {A r : ℕ} (hA : (1 / 3) ^ A ≤ sparsity / 4) (hr : 1 ≤ r) (hs : 2 * (s + 1) < 2 ^ r) :
    √(n : ℝ) ≤ (100 * (A + 1) * r) ^ (h + 1) := by
  have two : (2 : ZMod 3) ≠ 0 := by decide
  have := Fact.mk Nat.prime_three
  obtain ⟨L, rank, close⟩ := lowRank_of_circuit circuit (t := r + A) (by omega)
  have bits : (2 * s + 1) ^ (2 * (r + A)) ^ h ≤ 2 ^ (r * (2 * (r + A)) ^ h) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have error : (s : ℝ) / 3 ^ (r + A) ≤ (1 / 3) ^ A := by
    have : s ≤ 3 ^ r := (by omega : s ≤ 2 ^ r).trans (Nat.pow_le_pow_left (by decide) r)
    rw [pow_add, ← div_div, one_div_pow]
    gcongr
    exact (div_le_one (by positivity)).2 (by exact_mod_cast this)
  have root := sqrt_le_of_lowRank rigid (F := ZMod 3) two (Nat.mul_pos hr (by positivity)) (rank.mono bits)
    (close.trans (error.trans hA))
  have power : 100 * (r * (2 * (r + A)) ^ h) ≤ (100 * (A + 1) * r) ^ (h + 1) := by
    rw [pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul (by nlinarith only []) (Nat.pow_le_pow_left (by nlinarith only [hr]) _)
  exact root.trans (by exact_mod_cast power)

/-- **Preprocessing does not help.** -/
theorem preprocessingDoesNotHelp (rigid : ExplicitRigidity) : PreprocessingDoesNotHelp := by
  intro h _
  obtain ⟨A, hA⟩ := exists_pow_lt_of_lt_one (div_pos sparsity_pos four_pos) (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨c, hc, large⟩ :=
    eventually_two_rpow_le (β := 1 / (2 * h + 2)) (K := 200 * (A + 1)) (by positivity) (by positivity) two_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [large, eventually_ge_atTop 1] with n large pos s circuit
  have le : 2 * (s + 1 : ℝ) ≤ 2 * n * (s + 1) := by
    gcongr; exact le_mul_of_one_le_right zero_le_two (by exact_mod_cast pos)
  obtain ⟨r, hr, digits, log⟩ := exists_digits (le_trans (by linarith [s.cast_nonneg (α := ℝ)]) le)
  have root := sqrt_le_of_circuit rigid circuit hA.le hr (by exact_mod_cast le.trans_lt digits)
  have : (n : ℝ) ^ (1 / (2 * h + 2) : ℝ) ≤ 100 * (A + 1) * r := by
    refine le_of_pow_le_pow_left₀ h.succ_ne_zero (by positivity) (le_of_eq_of_le ?_ root)
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg, Real.sqrt_eq_rpow]
    congr 1; push_cast; field_simp
  exact large s (by linarith [mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ A + 1)])

/-- The bound exceeds every quasi-polynomial. -/
theorem innerProduct_notMem_PHcc (hard : PreprocessingDoesNotHelp) : @innerProduct ∉ PHcc := by
  intro mem
  obtain ⟨s, h, small, circuit⟩ := (hierarchyIsConstantDepth _).1 mem
  obtain ⟨c, hc, large⟩ := hard (h + 1) (by omega)
  have slower (β : ℝ) (hβ : 0 < β) : ∀ᶠ n : ℕ in atTop, (s n : ℝ) < 2 ^ (c * (n : ℝ) ^ β) := by
    have hc : 0 < c := hc
    growth
  obtain ⟨n, large, slower⟩ := (large.and (slower (1 / (2 * (h + 1 : ℕ) + 2)) (by positivity))).exists
  obtain ⟨alice, bob, g, hg, eq⟩ := circuit n
  exact slower.not_ge (large _ ⟨alice, bob, g, hg.mono le_rfl h.le_succ, eq⟩)

/-- **Inner product separates the hierarchy from ⊕P and from polynomial space.** -/
theorem communicationClassesDiffer (hard : PreprocessingDoesNotHelp) : CommunicationClassesDiffer :=
  have outside := innerProduct_notMem_PHcc hard
  have differ : ¬ParityPcc ⊆ PHcc := fun sub => outside (sub innerProduct_mem_ParityPcc)
  ⟨outside, innerProduct_mem_ParityPcc, ParityPcc_subset_PSPACEcc, differ,
    PHcc_subset_PSPACEcc, fun sub => differ (ParityPcc_subset_PSPACEcc.trans sub)⟩

end ThresholdCircuits.LowerBounds
