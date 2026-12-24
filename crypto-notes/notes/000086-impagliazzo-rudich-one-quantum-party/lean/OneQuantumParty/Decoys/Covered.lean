import Shared.Quantum.Queries.Indicators
import Shared.Algebra.MvPolynomial.Cube
import OneQuantumParty.Decoys.Rank
import OneQuantumParty.Decoys.Learner

/-!
# Alice's side, with the values that the crowd has covered (Lemma 8.6)

An answer that the learner reads is either the value of Alice's table or the answer of a view that covers it. In the
second case we leave the covered value on Alice's side, in superposition. This can only add to what her side knows. Once
the answers are known, her side then depends only on the set of covered points, and so it has low rank whatever the
number of possible answers.
-/

noncomputable section
namespace OneQuantumParty.Decoys
open Finset Function Matrix Shared.Quantum
open scoped BigOperators ComplexOrder
variable {X Y B Q : Type}

/-! ## Covered points -/

open Classical in
/-- The answers at the points that no view in the crowd has queried. These are values of Alice's table. -/
def uncovered (r : PartialTable X Y) (crowd : List (View X Y B)) : PartialTable X Y :=
  fun x => if ∃ v ∈ crowd, v.table x ≠ none then none else r x

open Classical in
/-- The answers at the other points. -/
def covered (r : PartialTable X Y) (crowd : List (View X Y B)) : PartialTable X Y :=
  fun x => if ∃ v ∈ crowd, v.table x ≠ none then r x else none

variable [Fintype X] [Fintype Y] [Nonempty Y]

/-- The likelihood of the answers at the covered points, which does not depend on Alice's table. -/
def coveredFit (r : PartialTable X Y) (crowd : List (View X Y B)) : ℝ :=
  fit (covered r crowd) (withCrowd (fun _ => Classical.ofNonempty) crowd)

theorem fit_withCrowd (r : PartialTable X Y) (G : X → Y) (crowd : List (View X Y B)) :
    fit r (withCrowd G crowd) = coveredFit r crowd * fit (uncovered r crowd) G := by
  rw [coveredFit, fit, fit, fit, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  by_cases h : ∃ v ∈ crowd, v.table x ≠ none
  · rw [covered, uncovered, withCrowd, withCrowd, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
    exact (mul_one _).symm
  · rw [covered, uncovered, withCrowd, ite_eq_right h, ite_eq_right h, ite_eq_right h]
    exact (one_mul _).symm

variable [DecidableEq X]

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem overwrite_update {D : PartialTable X Y} {x : X} (new : D x = none) (G : X → Y) (y : Y) :
    overwrite G (update D x (some y)) = overwrite (update G x y) D := by
  funext z
  by_cases hz : z = x <;> simp [overwrite, hz, new]

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem update_overwrite {D : PartialTable X Y} {x : X} (new : D x = none) (G : X → Y) (y : Y) :
    update (overwrite G D) x y = overwrite (update G x y) D := by
  funext z
  by_cases hz : z = x <;> simp [overwrite, hz, new]

/-- To condition a uniform table on some of its values is to write these values into it. -/
theorem ex_fit_mul (D : PartialTable X Y) (φ : (X → Y) → ℝ) :
    ((unif (X → Y)).ex fun G => fit D G * φ G) = (unif (X → Y)).ex fun G => φ (overwrite G D) := by
  classical
  induction size : (domain D).card generalizing D φ with
  | zero =>
    obtain rfl : D = fun _ => none := funext fun x => by
      simpa using eq_empty_iff_forall_notMem.1 (card_eq_zero.1 size) x
    simp [fit]
  | succ m ih =>
    obtain ⟨x, hx⟩ := card_pos.1 (m.succ_pos.trans_eq size.symm)
    obtain ⟨y, value⟩ := Option.ne_none_iff_exists'.1 (mem_domain.1 hx)
    obtain ⟨D, new, rfl⟩ : ∃ D' : PartialTable X Y, D' x = none ∧ update D' x (some y) = D :=
      ⟨update D x none, update_self .., by rw [update_idem, ← value, update_eq_self]⟩
    have other (G : X → Y) (b : Y) : fit D (update G x b) = fit D G :=
      prod_congr rfl fun z _ => by by_cases hz : z = x <;> simp [hz, new]
    rw [domain_update, card_insert_of_notMem (by simpa using new)] at size
    rw [← ex_resample x]
    simp only [overwrite_update new, ← update_overwrite new]
    rw [← ih D (fun G => φ (update G x y)) (by omega)]
    refine Law.ex_congr _ fun G => ?_
    simp [ex_unif, fit_update new, other, mul_assoc]

/-- Given the crowd, a history fixes the values of the table at the uncovered points and says nothing else about it. -/
theorem weighted_joint (ν : Law (View X Y B)) (h : History X Y B) (v : View X Y B) (φ : (X → Y) → ℝ) :
    weighted (h.joint ν v) φ = (draw ν h.hidden).ex fun l => coveredFit h.answers (v :: (l ++ h.received)) *
      (unif (X → Y)).ex fun G => φ (overwrite G (uncovered h.answers (v :: (l ++ h.received)))) := by
  refine (ex_weighted (draw ν h.hidden) (fun l G => fit h.answers (h.oracle v l G)) φ).symm.trans ?_
  simp only [weighted, History.oracle, fit_withCrowd, mul_assoc, Law.ex_const_mul, ex_fit_mul]

/-! ## The state -/

variable (U : (X → Y) → Ket Q)

/-- The vector of Alice's side when the values in `D` have been read from her table. -/
def reading (D : PartialTable X Y) : Ket ((X → Y) × Q) := superposition fun G => U (overwrite G D)

/-- The state of Alice's side, given the answers and the crowd, times the likelihood of the answers. -/
def crowdSide (r : PartialTable X Y) (crowd : List (View X Y B)) : Op ((X → Y) × Q) :=
  coveredFit r crowd • ketbra (reading U (uncovered r crowd)) (reading U (uncovered r crowd))

theorem crowdSide_perm (r : PartialTable X Y) {l l' : List (View X Y B)} (h : l.Perm l') :
    crowdSide U r l = crowdSide U r l' := by
  unfold crowdSide coveredFit covered uncovered
  simp only [withCrowd_perm _ h, h.mem_iff]

variable (ν : Law (View X Y B)) (h : History X Y B)

/-- The same, given the history and Bob's view. -/
def wideSide (v : View X Y B) : Op ((X → Y) × Q) :=
  averageState (draw ν h.hidden) fun l => crowdSide U h.answers (v :: (l ++ h.received))

/-- The same, given the history alone. -/
def wide : Op ((X → Y) × Q) := averageState ν (wideSide U ν h)

/-- Bob is just like the next decoy. -/
theorem wide_receive {h : History X Y B} (left : 0 < h.hidden) (v : View X Y B) :
    wide U ν (h.receive v) = wideSide U ν h v := by
  rw [wideSide, ← Nat.sub_add_cancel left, draw, averageState_bind]
  simp only [averageState_map]
  have swap (d : View X Y B) (l : List (View X Y B)) :
      crowdSide U h.answers (d :: (l ++ v :: h.received)) = crowdSide U h.answers (v :: (d :: l ++ h.received)) :=
    crowdSide_perm U _ ((List.perm_middle.cons d).trans (.swap ..))
  simp only [← swap]
  rfl

variable [Fintype Q]

theorem posSemidef_crowdSide (r : PartialTable X Y) (crowd : List (View X Y B)) : (crowdSide U r crowd).PosSemidef :=
  (posSemidef_ketbra _).smul (fit_nonneg _ _)

theorem posSemidef_wideSide (v : View X Y B) : (wideSide U ν h v).PosSemidef :=
  posSemidef_sum _ fun _ _ => (posSemidef_crowdSide U _ _).smul (Law.mass_nonneg _ _)

theorem posSemidef_wide : (wide U ν h).PosSemidef :=
  posSemidef_sum _ fun v _ => (posSemidef_wideSide U ν h v).smul (Law.mass_nonneg _ _)

variable [DecidableEq Y] [DecidableEq Q]

/-- A mean over the vectors of the state is a mean over tables, weighted by the likelihood of the history. -/
theorem expectation_conj_wideSide (M K : Op ((X → Y) × Q)) (v : View X Y B) {φ : (X → Y) → ℝ}
    (value : ∀ D : PartialTable X Y, domain D ⊆ domain h.answers →
      expectation M (ketbra (K *ᵥ reading U D) (K *ᵥ reading U D)) = (unif (X → Y)).ex fun G => φ (overwrite G D)) :
    expectation M (K * wideSide U ν h v * Kᴴ) = weighted (h.joint ν v) φ := by
  rw [weighted_joint, expectation_conj, wideSide, expectation_averageState]
  refine Law.ex_congr _ fun l => ?_
  rw [crowdSide, expectation_smul_right, ← expectation_conj, conj_ketbra, value]
  intro x
  simp only [mem_domain, uncovered]
  split_ifs <;> simp

theorem trace_conj_wide (K : Op ((X → Y) × Q)) {φ : (X → Y) → ℝ}
    (value : ∀ D : PartialTable X Y, domain D ⊆ domain h.answers →
      normSq (K *ᵥ reading U D) = (unif (X → Y)).ex fun G => φ (overwrite G D)) :
    (K * wide U ν h * Kᴴ).trace.re = weighted (h.likelihood ν) φ := by
  rw [← expectation_one_left, wide, (hasKraus_conj K).map_averageState, expectation_averageState]
  refine (ν.ex_congr fun v => expectation_conj_wideSide U ν h 1 K v fun D hD => ?_).trans (ex_weighted ν _ φ)
  rw [expectation_one_left, trace_ketbra_self, Complex.ofReal_re, value D hD]

theorem trace_wide : (wide U ν h).trace.re = weighted (h.likelihood ν) fun G => normSq (U G) := by
  simpa using trace_conj_wide U ν h 1 fun D _ => by rw [one_mulVec, reading, normSq_superposition, mass]

theorem entropy_wide_start (J : ℕ) : entropy (wide U ν (.start J)) = 0 := by
  unfold wide wideSide crowdSide coveredFit covered uncovered
  simp [History.start, fit, entropy_ketbra]

/-! ## The covered values can only add information -/

/-- The operator that keeps the part of a vector with the values of `G` in `R`, and then resets these values. -/
def fixOn (R : Finset X) (G : X → Y) : Op ((X → Y) × Q) :=
  of fun z z' => if z' = (R.piecewise G z.1, z.2) then 1 else 0

omit [Nonempty Y] in
theorem fixOn_mulVec (R : Finset X) (G : X → Y) :
    fixOn R G *ᵥ superposition U = superposition fun G' => U (R.piecewise G G') := by
  funext z
  simp [fixOn, mulVec, dotProduct, superposition]

/-- Forgetting the values in `R` is a channel. -/
theorem isChannel_forget (R : Finset X) :
    IsChannel fun ρ : Op ((X → Y) × Q) => averageState (unif (X → Y)) fun G => fixOn R G * ρ * (fixOn R G)ᴴ := by
  have hN : (0 : ℝ) ≤ (Fintype.card (X → Y) : ℝ)⁻¹ := by positivity
  refine (isChannel_kraus (K := fun G => √(Fintype.card (X → Y) : ℝ)⁻¹ • fixOn R G)
    (sum_conjTranspose_mul_eq_one fun ψ => ?_)).congr fun ρ => ?_
  · obtain ⟨V, rfl⟩ := exists_superposition ψ
    have := IsLikelihood.weighted_piecewise (R := R) (w := fun _ => 1) ⟨fun _ => zero_le_one, fun _ _ _ => rfl⟩
      fun G => normSq (V G)
    simp only [weighted, one_mul] at this
    simp only [smul_mulVec, fixOn_mulVec, ← Complex.coe_smul, normSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hN, normSq_superposition, mass, ← this, ← Finset.mul_sum]
    rw [ex_unif, div_eq_inv_mul]
  · simp only [averageState_eq_sum, mass_unif, one_div, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hN]

theorem side_eq_forget (v : View X Y B) : side U (domain h.answers) (h.joint ν v) = averageState (unif (X → Y)) fun G =>
    fixOn (domain h.answers) G * wideSide U ν h v * (fixOn (domain h.answers) G)ᴴ := by
  refine eq_of_expectation_eq fun M => ?_
  simp only [expectation_side, weighted_joint, expectation_averageState, expectation_conj, wideSide, crowdSide,
    expectation_smul_right]
  rw [Law.ex_comm (unif (X → Y))]
  refine Law.ex_congr _ fun l => ?_
  rw [Law.ex_const_mul]
  refine congrArg _ (Law.ex_congr _ fun G => ?_)
  have tables (G' : X → Y) :
      (domain h.answers).piecewise (overwrite G (uncovered h.answers (v :: (l ++ h.received)))) G' =
        overwrite ((domain h.answers).piecewise G G') (uncovered h.answers (v :: (l ++ h.received))) := by
    funext x
    cases answer : h.answers x <;> simp [Finset.piecewise, overwrite, uncovered, answer]
  simp only [← expectation_conj, conj_ketbra, reading, fixOn_mulVec, tables]

theorem holevo_side_le : (holevo ν fun v => side U (domain h.answers) (h.joint ν v)) ≤ holevo ν (wideSide U ν h) := by
  simp only [side_eq_forget]
  exact holevo_channel_le (isChannel_forget _) ν (posSemidef_wideSide U ν h)

/-! ## The rank -/

/-- The number of sets of at most `k` out of `t` points. -/
theorem sum_choose_le (t k : ℕ) : ∑ j ∈ range (k + 1), t.choose j ≤ (t + 1) ^ k := by
  rw [add_pow]
  refine sum_le_sum fun j hj => (Nat.choose_le_pow t j).trans ?_
  rw [one_pow, mul_one]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hj)))

omit [DecidableEq Q] in
/-- **Counting dimensions.** The vector of Alice's side is a polynomial of degree at most `k` in the bits that say which
of the points read are covered. -/
theorem rank_wide_le {R : Finset X} {k : ℕ} (degree : DegreeOutside R k U) (fresh : domain h.answers ⊆ Rᶜ) :
    (wide U ν h).rank ≤ ((domain h.answers).card + 1) ^ k := by
  classical
  let part (s : domain h.answers → Bool) : PartialTable X Y :=
    fun x => if hx : x ∈ domain h.answers then (if s ⟨x, hx⟩ then h.answers x else none) else none
  let vectors : Matrix ((X → Y) × Q) (domain h.answers → Bool) ℂ := of fun z s => reading U (part s) z
  have average {α : Type} (μ : Law α) {ρ : α → Op ((X → Y) × Q)} (factor : ∀ a, ∃ A, ρ a = vectors * A) :
      ∃ A, averageState μ ρ = vectors * A := by
    choose A hA using factor
    exact ⟨∑ a ∈ μ.support, μ.mass a • A a, by simp only [averageState, hA, Matrix.mul_sum, Matrix.mul_smul]⟩
  obtain ⟨A, factor⟩ : ∃ A, wide U ν h = vectors * A := average _ fun v => average _ fun l => by
    generalize v :: (l ++ h.received) = crowd
    let s (x : domain h.answers) : Bool := decide ¬∃ v ∈ crowd, v.table x ≠ none
    have same : uncovered h.answers crowd = part s := by
      funext x
      cases answer : h.answers x <;> simp [uncovered, part, s, answer, ← ite_not (∃ v ∈ crowd, _)]
    refine ⟨coveredFit h.answers crowd • of fun s' z => if s' = s then star (reading U (part s) z) else 0, ?_⟩
    rw [crowdSide, same, Matrix.mul_smul]
    congr 1
    ext z z'
    simp [vectors, Matrix.mul_apply, ketbra_apply]
  have rows (z : (X → Y) × Q) : vectors.row z ∈ lowDegreeIn (R := ℂ) cubePoint k := by
    have polynomial := (degree z.1).comp (table' := fun s : domain h.answers → Bool => s)
      (g := fun s => overwrite z.1 (part s)) (m := 1) fun x => by
        by_cases hx : x ∈ domain h.answers
        · exact ⟨{⟨x, hx⟩}, by simp, fun s s' same => by
            simp only [overwrite, part, dite_eq_left hx, show s _ = s' _ from same _ (mem_singleton_self _)]⟩
        · exact ⟨∅, by simp, fun s s' _ => by simp only [overwrite, part, dite_eq_right hx]⟩
    have tables (s : domain h.answers → Bool) : R.piecewise z.1 (overwrite z.1 (part s)) = overwrite z.1 (part s) := by
      funext x
      by_cases hx : x ∈ R
      · simp only [Finset.piecewise, overwrite, part, ite_eq_left hx, dite_eq_right (mt (@fresh x) (notMem_compl.2 hx))]
        rfl
      · simp [Finset.piecewise, hx]
    simp only [mul_one, tables] at polynomial
    exact ((polynomial.apply z.2).map (((√(Fintype.card (X → Y) : ℝ)⁻¹ : ℝ) : ℂ) * ·) (mul_add _)).hasCubeDegreeLE
  calc _ ≤ vectors.rank := factor ▸ rank_mul_le_left _ _
    _ ≤ Module.finrank ℂ (lowDegreeIn (R := ℂ) (cubePoint (σ := domain h.answers)) k) := by
        rw [rank_eq_finrank_span_row]
        exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 rows))
    _ ≤ _ := by rw [finrank_lowDegreeIn_cubePoint, Fintype.card_coe]; exact sum_choose_le _ _

/-! ## Reading one point -/

/-- The projection that averages over the value at `x`. -/
def meanOp (x : X) : Op ((X → Y) × Q) := 𝔼 y, fixAt x y

theorem meanOp_mulVec (x : X) : meanOp x *ᵥ superposition U = superposition (meanAt x U) := by
  simp only [meanOp, Finset.expect, smul_mulVec, sum_mulVec, fixAt_mulVec]
  funext z
  simp [superposition, meanAt, Finset.expect, Finset.sum_apply, ← Finset.mul_sum]

theorem one_sub_meanOp_mulVec (x : X) :
    (1 - meanOp x) *ᵥ superposition U = superposition fun G => U G - meanAt x U G := by
  rw [sub_mulVec, one_mulVec, meanOp_mulVec]
  funext z
  simp [superposition, mul_sub]

theorem meanOp_mul_fixAt (x : X) (y : Y) : meanOp x * fixAt x y = (fixAt x y : Op ((X → Y) × Q)) :=
  ext_ket fun i => by
    obtain ⟨V, hV⟩ := exists_superposition (ket i : Ket ((X → Y) × Q))
    rw [← hV, ← mulVec_mulVec, fixAt_mulVec, meanOp_mulVec]
    exact congrArg _ (funext fun G => by simp [meanAt])

theorem meanOp_projection (x : X) : (meanOp x)ᴴ * meanOp x = (meanOp x : Op ((X → Y) × Q)) := by
  have idem : meanOp x * meanOp x = (meanOp x : Op ((X → Y) × Q)) := by
    nth_rw 2 [meanOp]
    simp only [Finset.expect, Matrix.mul_smul, Matrix.mul_sum, meanOp_mul_fixAt]
    rfl
  have total := sum_conjTranspose_mul_eq_one (K := ![meanOp x, (1 - meanOp x : Op ((X → Y) × Q))]) fun ψ => by
    obtain ⟨V, rfl⟩ := exists_superposition ψ
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, meanOp_mulVec, one_sub_meanOp_mulVec,
      normSq_superposition, mass]
    have split := Law.ex_congr (unif (X → Y)) fun G => ex_normSq_update_sub x V G 0
    have variance := ex_resample x fun G => normSq (V G - meanAt x V G)
    simp only [meanAt_update] at variance
    simp only [sub_zero, zero_sub, normSq_neg, Law.ex_add, variance, ex_resample x fun G => normSq (V G)] at split
    linarith
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one] at total
  have := congrArg (· * meanOp x) total
  rwa [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, idem, sub_self,
    Matrix.mul_zero, add_zero] at this

/-- At a covered point nothing happens on Alice's side. At any other point the answer moves her vector away from its
mean, in a direction that is zero on average. -/
theorem posSemidef_crowdSide_read {r : PartialTable X Y} {x : X} (new : r x = none) (crowd : List (View X Y B)) :
    (meanOp x * (averageState (unif Y) fun y => crowdSide U (update r x (some y)) crowd) * (meanOp x)ᴴ -
      meanOp x * crowdSide U r crowd * (meanOp x)ᴴ).PosSemidef := by
  by_cases hx : ∃ v ∈ crowd, v.table x ≠ none
  · have same (y : Y) : uncovered (update r x (some y)) crowd = uncovered r crowd := by
      funext z
      by_cases hz : z = x <;> simp [uncovered, hz, hx]
    have more (y : Y) : covered (update r x (some y)) crowd = update (covered r crowd) x (some y) := by
      funext z
      by_cases hz : z = x <;> simp [covered, hz, hx]
    have : (averageState (unif Y) fun y => crowdSide U (update r x (some y)) crowd) = crowdSide U r crowd :=
      eq_of_expectation_eq fun M => by
        simp only [expectation_averageState, crowdSide, expectation_smul_right, same, coveredFit, more]
        exact ex_fit_update (by simp [covered, new]) _ fun _ => _
    rw [this, sub_self]
    exact .zero
  · have same (y : Y) : covered (update r x (some y)) crowd = covered r crowd := by
      funext z
      by_cases hz : z = x <;> simp [covered, hz, hx]
    have more (y : Y) : uncovered (update r x (some y)) crowd = update (uncovered r crowd) x (some y) := by
      funext z
      by_cases hz : z = x <;> simp [uncovered, hz, hx]
    have read (y : Y) :
        crowdSide U (update r x (some y)) crowd = fixAt x y * crowdSide U r crowd * (fixAt x y)ᴴ := by
      simp only [crowdSide, coveredFit, same, more, Matrix.mul_smul, Matrix.smul_mul, conj_ketbra, reading,
        fixAt_mulVec, overwrite_update (show uncovered r crowd x = none by simp [uncovered, new])]
    have kept (y : Y) (σ : Op ((X → Y) × Q)) :
        meanOp x * (fixAt x y * σ * (fixAt x y)ᴴ) * (meanOp x)ᴴ = fixAt x y * σ * (fixAt x y)ᴴ := by
      conv_rhs => rw [← meanOp_mul_fixAt]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [(hasKraus_conj (meanOp x)).map_averageState]
    simp only [read, kept]
    rw [averageState_conj (K₀ := meanOp x) (Fintype.sum_balance (fixAt x)), add_sub_cancel_left]
    exact posSemidef_sum _ fun y _ =>
      ((posSemidef_crowdSide U r crowd).mul_mul_conjTranspose_same _).smul (Law.mass_nonneg _ _)

variable {h} in
/-- **Reading a point costs little entropy,** in terms of a bound `D` on the rank before and after. -/
theorem ex_entropy_wide_read {x : X} (new : h.answers x = none) {D T : ℝ} (before : ((wide U ν h).rank : ℝ) ≤ D)
    (after : ∀ y, ((wide U ν (h.read x y)).rank : ℝ) ≤ D) (hD : 1 ≤ D) (hT : 0 < T) :
    ((unif Y).ex fun y => entropy (wide U ν (h.read x y))) ≤ entropy (wide U ν h) +
      Real.log (T * D) * (weighted (h.likelihood ν) fun G => normSq (U G - meanAt x U G)) +
      2 * (weighted (h.likelihood ν) fun G => normSq (U G)) / T := by
  have spread := trace_conj_wide U ν h (1 - meanOp x) (φ := fun G => normSq (U G - meanAt x U G)) fun D hD => by
    have unread : D x = none := by_contra fun read => mem_domain.1 (hD (mem_domain.2 read)) new
    simp only [reading, one_sub_meanOp_mulVec, normSq_superposition, mass, meanAt, update_overwrite unread]
  rw [← spread, ← trace_wide, mul_comm (Real.log _)]
  refine ex_entropy_le_of_rank (meanOp_projection x) (posSemidef_wide U ν h) before _
    (fun y => posSemidef_wide U ν _) after ?_ ?_ hD hT
  · rw [← expectation_one_left, expectation_averageState]
    simp only [expectation_one_left, trace_wide, ex_weighted, History.ex_likelihood_read ν new]
  · have each := posSemidef_crowdSide_read (B := B) U new
    have : meanOp x * (averageState (unif Y) fun y => wide U ν (h.read x y)) * (meanOp x)ᴴ -
        meanOp x * wide U ν h * (meanOp x)ᴴ = averageState ν fun v => averageState (draw ν h.hidden) fun l =>
          meanOp x * (averageState (unif Y) fun y => crowdSide U (update h.answers x (some y))
            (v :: (l ++ h.received))) * (meanOp x)ᴴ -
          meanOp x * crowdSide U h.answers (v :: (l ++ h.received)) * (meanOp x)ᴴ :=
      eq_of_expectation_eq fun M => by
        simp only [expectation_sub_right, expectation_conj, expectation_averageState, wide, wideSide, History.read,
          Law.ex_sub, Law.ex_comm (unif Y)]
    rw [this]
    exact posSemidef_sum _ fun v _ => (posSemidef_sum _ fun l _ => (each _).smul (Law.mass_nonneg _ _)).smul
      (Law.mass_nonneg _ _)

end OneQuantumParty.Decoys
