import Majority.Background.Segments
import Majority.SmallFormulas.RestrictedDegree
import Shared.Probability.Concentration.Jensen

/-!
# Small formulas under random restrictions

Section 11. A formula of size L is small for the rate p if γ = p √L is below a certain constant. The polynomial of
Theorem 3.2 shows that its Fourier weight decays above level √L (`FourierTails`). So after the restriction it has degree
d with probability O(γ)^d (`RestrictedDegree`), and a function of degree d has a formula of size 2^O(d) (`Degree`).

Together these give `ex_L_pow_le`: the restricted size has a bounded fourth moment. We draw three conclusions from that.

* The formula keeps k variables with probability O(γ^k). We restrict in two stages. The first leaves a formula of
  bounded size, and the second, whose rate is of order γ, rarely spares k of its variables.
* The sensitivity is O(√L) in the fourth moment, since a restriction keeps a fraction p of the sensitive variables.
* A formula of any size shrinks to O(p² L + 1) in the second moment. We cut it into small segments.

Part (b) of the paper's lemma is proved where it is used, in `DecisionLists/TinyTests`. All constants are explicit, and
none is optimized.
-/

namespace Majority
open Finset SmallFormulas

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p γ : ℝ}

/-- A constant that is large enough for all of Sections 11 and 12. -/
@[irreducible] noncomputable def C₀ : ℝ := 2 ^ 12 * C₁ ^ 4

theorem one_le_C₀ : 1 ≤ C₀ := by norm_num [C₀, C₁]

namespace SmallFormulas
variable {g : BoolFn ι}

/-- The restricted size of a small formula has bounded moments up to the fourth. -/
theorem ex_L_pow_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (small : p ^ 2 * L g ≤ C₁⁻¹ ^ 2) {j : ℕ} (hj : j ≤ 4) :
    ((ℛ ι p).ex fun ρ => (L (g ↾ ρ) : ℝ) ^ j) ≤ 2 := by
  have moment := ex_pow_degree_le h0 h1 (inv_nonneg.2 C₁_pos.le) (mul_inv_cancel₀ C₁_pos.ne').le small 0
  rw [pow_zero, mul_one] at moment
  refine (Law.ex_mono _ fun ρ => ?_).trans moment
  rw [ite_eq_left (Nat.zero_le _), pow_right_comm]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (L_le_pow_degree _) j).trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hj)

/-- The restrictions that keep k variables contribute O(γ^k) to these moments. -/
theorem ex_L_pow_of_relevant_le (h0 : 0 < p) (h1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ' : C₁ * γ ≤ 1) (small : p ^ 2 * L g ≤ γ ^ 2)
    (j k : ℕ) (hk : 1 ≤ k) (hjk : j + k ≤ 4) :
    ((ℛ ι p).ex fun ρ => if k ≤ #(relevant (g ↾ ρ)) then (L (g ↾ ρ) : ℝ) ^ j else 0) ≤ 2 * (C₁ * γ) ^ k := by
  have second {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (h : BoolFn ι) :
      ((ℛ ι q).ex fun ρ => if k ≤ #(relevant (h ↾ ρ)) then (L (h ↾ ρ) : ℝ) ^ j else 0) ≤ (L h : ℝ) ^ (j + k) * q ^ k := by
    rw [pow_add, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pr_le_card_relevant q0 q1 h k) (by positivity))
    rw [Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun ρ => ?_
    split_ifs
    · simpa using pow_le_pow_left₀ (Nat.cast_nonneg _) (L_restrict_le h ρ) j
    · simp
  have C0 := C₁_pos
  obtain hL | hL := (L g).eq_zero_or_pos
  · refine (second h0.le h1 g).trans ?_
    rw [hL, Nat.cast_zero, zero_pow (by omega), zero_mul]
    positivity
  have le : p ≤ γ :=
    le_of_pow_le_pow_left₀ two_ne_zero hγ ((le_mul_of_one_le_right (sq_nonneg p) (by exact_mod_cast hL)).trans small)
  have γ0 := h0.trans_le le
  have p0 : 0 ≤ p / (C₁ * γ) := by positivity
  have p1 : p / (C₁ * γ) ≤ 1 := (div_le_one (by positivity)).2 (by unfold C₁; linarith)
  have small' : (p / (C₁ * γ)) ^ 2 * L g ≤ C₁⁻¹ ^ 2 :=
    calc _ = p ^ 2 * L g / (C₁ * γ) ^ 2 := by ring
      _ ≤ γ ^ 2 / (C₁ * γ) ^ 2 := by gcongr
      _ = _ := by field_simp
  rw [← div_mul_cancel₀ p (mul_pos C0 γ0).ne',
    ex_restrict_mul p0 p1 (by positivity) hγ' g fun h => if k ≤ #(relevant h) then (L h : ℝ) ^ j else 0]
  refine (Law.ex_mono _ fun ρ => second (by positivity) hγ' _).trans ?_
  rw [Law.ex_mul_const]
  exact mul_le_mul_of_nonneg_right (ex_L_pow_le p0 p1 small' hjk) (by positivity)

/-- **Lemma 11.2(d).** The fourth moment of the sensitivity is O(L²). -/
theorem ex_sensitivity_pow_four_le (g : BoolFn ι) :
    ((unif (ι → Bool)).ex fun x => (sensitivity g x : ℝ) ^ 4) ≤ 2 * C₁ ^ 4 * L g ^ 2 := by
  have le_L (h : BoolFn ι) (x : ι → Bool) : (sensitivity h x : ℝ) ^ 4 ≤ L h ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.2 (sensitivity_le_card_relevant h x)).trans (card_relevant_le_L h)) 4
  obtain hL | hL := (L g).eq_zero_or_pos
  · exact Law.ex_le_const _ fun x => by simpa [hL] using le_L g x
  have hL : (1 : ℝ) ≤ L g := by exact_mod_cast hL
  have C0 := C₁_pos
  obtain ⟨p, h0, h1, rate⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p ^ 2 = C₁⁻¹ ^ 2 / L g :=
    ⟨_, Real.sqrt_nonneg _, Real.sqrt_le_one.2 ((div_le_one (by linarith)).2 (le_trans (by norm_num [C₁]) hL)),
      Real.sq_sqrt (by positivity)⟩
  have kept (x : ι → Bool) : p * sensitivity g x = (randomSubset ι p).ex fun J => #{i ∈ J | g (flipAt i x) ≠ g x} := by
    have mean := (randomSubset ι p).ex_card_filter {i | g (flipAt i x) ≠ g x} (· ∈ ·)
    simp only [pr_randomSubset_mem h0 h1, sum_const, nsmul_eq_mul', filter_mem_eq_inter, filter_inter, univ_inter] at mean
    exact mean.symm
  calc _ = ((unif (ι → Bool)).ex fun x => (p * sensitivity g x) ^ 4) * (C₁ ^ 4 * L g ^ 2) := by
        simp only [mul_pow, Law.ex_const_mul, pow_mul p 2 2, rate]
        field_simp
    _ ≤ 2 * (C₁ ^ 4 * L g ^ 2) := mul_le_mul_of_nonneg_right ?_ (by positivity)
    _ = _ := by ring
  calc _ ≤ (unif (ι → Bool)).ex fun x => (randomSubset ι p).ex fun J => (#{i ∈ J | g (flipAt i x) ≠ g x} : ℝ) ^ 4 :=
        Law.ex_mono _ fun x => kept x ▸ Law.jensen_pow _ (fun _ _ => Nat.cast_nonneg _) 4
    _ = (ℛ ι p).ex fun ρ => (unif (ι → Bool)).ex fun x => (sensitivity (g ↾ ρ) x : ℝ) ^ 4 := by
        simp only [sensitivity_restrict]
        rw [Law.ex_comm, ex_free_fill fun J x => (#{i ∈ J | g (flipAt i x) ≠ g x} : ℝ) ^ 4]
    _ ≤ (ℛ ι p).ex fun ρ => (L (g ↾ ρ) : ℝ) ^ 4 := Law.ex_mono _ fun ρ => Law.ex_le_const _ (le_L _)
    _ ≤ 2 := ex_L_pow_le h0 h1 (by rw [rate, div_mul_cancel₀ _ (by positivity)]) le_rfl

/-! ## Formulas of any size -/

/-- The root mean square of the restricted size. -/
private noncomputable def rms (p : ℝ) (g : BoolFn ι) : ℝ := √((ℛ ι p).ex fun ρ => (L (g ↾ ρ) : ℝ) ^ 2)

/-- By Minkowski's inequality, it is a complexity measure. -/
private theorem isMeasure_rms : IsMeasure (rms p : BoolFn ι → ℝ) where
  const b := by simp [rms, show ∀ ρ, (L ((fun _ : ι → Bool => b) ↾ ρ) : ℝ) = 0 from fun _ => isMeasure_L.const b]
  not f := congrArg Real.sqrt (Law.ex_congr _ fun ρ => congrArg (· ^ 2) (isMeasure_L.not (f ↾ ρ)))
  and_le f g := by
    have h := (ℛ ι p).minkowski (fun ρ => L (f ↾ ρ)) (fun ρ => L (g ↾ ρ)) one_le_two
    simp only [← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] at h
    exact (Real.sqrt_le_sqrt (Law.ex_mono _ fun ρ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (isMeasure_L.and_le (f ↾ ρ) (g ↾ ρ)) 2)).trans h

/-- If formulas of size 2l are small, then a larger formula shrinks to a constant for each of its O(L / l) segments. -/
private theorem rms_le (h0 : 0 ≤ p) (h1 : p ≤ 1) {l : ℝ} (l0 : 0 < l) (small : p ^ 2 * (2 * l) ≤ C₁⁻¹ ^ 2) (large : l < L g) :
    rms p g ≤ 8 * (4 / l) * L g := by
  obtain hl | hl := le_total l 1
  · calc rms p g ≤ L g := Real.sqrt_le_iff.2
          ⟨Nat.cast_nonneg _, Law.ex_le_const _ fun ρ => pow_le_pow_left₀ (Nat.cast_nonneg _) (L_restrict_le g ρ) 2⟩
      _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [(one_le_div l0).2 (show l ≤ 4 by linarith)])
  obtain ⟨F, rfl, smallest⟩ := exists_smallest_formula g
  have zero (F : Complexity.DeMorganFormula ι) : sumMaximal l (fun _ => 0) F = 0 := by induction F <;> simp [sumMaximal, *]
  rw [← smallest] at large ⊢
  refine (le_of_segments (G := rms p) (w := fun _ => 0) (B := 4) hl (isMeasure_rms.const _).le
    (fun c f g => (isMeasure_rms.gate_le c f g).trans (by linarith)) (fun ms f _ total => ?_) large).trans_eq
    (by rw [zero, zero_add])
  have segment (b : Bool) : rms p (path ms fun _ => b) ≤ 2 := by
    have size : (L (path ms fun _ => b) : ℝ) ≤ 2 * l := (isMeasure_L.decisionList_le_sum _ _).trans <| by
      rw [isMeasure_L.const, zero_add]
      exact (List.sum_le_sum fun m _ => Member.L_test_le m).trans total
    exact Real.sqrt_le_iff.2 ⟨zero_le_two, (ex_L_pow_le h0 h1 (le_trans (by gcongr) small) (by norm_num)).trans (by norm_num)⟩
  refine (isMeasure_rms.decisionList_le ms f).trans ?_
  rw [List.sum_map_zero]
  linarith [segment false, segment true]

end SmallFormulas

/-- **Lemma 11.2(c).** A formula much smaller than 1/p² rarely keeps three variables. -/
theorem pr_three_relevant_le (h0 : 0 < p) (h1 : p ≤ 1) (hγ : 0 ≤ γ) {g : BoolFn ι} (small : p ^ 2 * L g ≤ γ ^ 2) :
    ((ℛ ι p).pr fun ρ => 3 ≤ #(relevant (g ↾ ρ))) ≤ C₀ * γ ^ 3 := by
  refine le_trans (b := 2 * (C₁ * γ) ^ 3) ?_ (by unfold C₀ C₁; linarith [pow_nonneg hγ 3])
  obtain hγ' | hγ' := le_total (C₁ * γ) 1
  · simpa only [Law.pr_eq, pow_zero] using ex_L_pow_of_relevant_le h0 h1 hγ hγ' small 0 3 (by norm_num) (by norm_num)
  · exact (Law.pr_le_one _ _).trans (by linarith [one_le_pow₀ (n := 3) hγ'])

/-- **Lemma 11.2(e).** Shrinkage in the second moment. -/
theorem ex_L_restrict_sq_le (h0 : 0 < p) (h1 : p ≤ 1) (g : BoolFn ι) :
    ((ℛ ι p).ex fun ρ => if 2 ≤ L (g ↾ ρ) then (L (g ↾ ρ) : ℝ) ^ 2 else 0) ≤ C₀ * (p ^ 2 * L g) * (1 + p ^ 2 * L g) := by
  obtain ⟨γ, hγ, e⟩ : ∃ γ : ℝ, 0 ≤ γ ∧ γ ^ 2 = p ^ 2 * L g := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have C0 := C₁_pos
  have powers := And.intro (pow_nonneg hγ 2) (pow_nonneg hγ 4)
  rw [← e]
  obtain small | large := le_or_gt (C₁ * γ) 1
  · calc _ ≤ (ℛ ι p).ex fun ρ => if 2 ≤ #(relevant (g ↾ ρ)) then (L (g ↾ ρ) : ℝ) ^ 2 else 0 := Law.ex_mono _ fun ρ => by
          split_ifs with two few
          exacts [le_rfl, (few (two_le_card_relevant two)).elim, sq_nonneg _, le_rfl]
      _ ≤ 2 * (C₁ * γ) ^ 2 := ex_L_pow_of_relevant_le h0 h1 hγ small e.ge 2 2 (by norm_num) le_rfl
      _ ≤ _ := by unfold C₀ C₁; linarith [powers.1, powers.2]
  · have shrinks : rms p g ≤ 64 * (C₁ * γ) ^ 2 := by
      refine (rms_le (l := 1 / (2 * (C₁ * p) ^ 2)) h0.le h1 (by positivity) (le_of_eq (by field_simp)) ?_).trans_eq ?_
      · have := one_lt_pow₀ large two_ne_zero
        rw [mul_pow, e] at this
        rw [div_lt_iff₀ (by positivity)]
        linarith
      · rw [mul_pow _ γ, e]; field_simp; ring
    calc _ ≤ (ℛ ι p).ex fun ρ => (L (g ↾ ρ) : ℝ) ^ 2 := Law.ex_mono _ fun ρ => by split_ifs; exacts [le_rfl, sq_nonneg _]
      _ ≤ (64 * (C₁ * γ) ^ 2) ^ 2 := (Real.sqrt_le_iff.1 shrinks).2
      _ ≤ _ := by unfold C₀ C₁; linarith [powers.1]

end Majority
