import OrDegree.Contrasts
import OrDegree.LowerBound
import Shared.Probability.PMF

/-! # The definitions agree with Mathlib's notions, and give the expected values on small examples -/

namespace OrDegree

open Function MvPolynomial

variable {ι : Type} {f : (ι → Bool) → Bool}

/-- A function depends on all of its variables exactly when it is not a function of all but one of them. -/
theorem dependsOnAll_iff [DecidableEq ι] : DependsOnAll f ↔ ∀ i, ¬DependsOn f {i}ᶜ := by
  refine forall_congr' fun i => ⟨fun ⟨x, flips⟩ h => flips (h fun j hj => update_of_ne hj _ _), fun h => ?_⟩
  contrapose! h
  intro x y agree
  rw [eq_update_iff.2 ⟨rfl, agree⟩]
  obtain same | flipped := Bool.eq_or_eq_not (x i) (y i)
  · rw [same, update_eq_self]
  · rw [flipped, h]

variable [Fintype ι]

/-- The uniform measure of a set is the fraction of the cube that lies in it. -/
theorem μ_eq_ncard_div (B : Set (ι → Bool)) : μ B = B.ncard / 2 ^ Fintype.card ι := by
  simp [μ, pr_unif', Nat.card_fun]

/-- Each `i` is in the random set of Lemma 2.1 with probability `p i`, and the probabilities multiply. -/
theorem mass_independentSubset [DecidableEq ι] {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (R : Finset ι) :
    (independentSubset p).mass R = ∏ i, if i ∈ R then p i else 1 - p i := by
  have same : (independentSubset p).mass R = (Law.pi fun i => coin (p i)).mass fun i => decide (i ∈ R) :=
    Law.pr_congr (Law.pi fun i => coin (p i)) fun b => by
      simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      exact forall_congr' fun i => by cases b i <;> simp
  rw [same, Law.mass_pi]
  exact Finset.prod_congr rfl fun i _ => by simp [mass_coin (hp i).1 (hp i).2]

/-- The random sets of Lemma 2.1 include the `η`-random subset. -/
theorem independentSubset_const (η : ℝ) : (independentSubset fun _ : ι => η) = randomSubset ι η := rfl

/-- The random sets of Lemma 2.1 are all the random sets for which the events `i ∈ R` are independent. -/
theorem eq_independentSubset [DecidableEq ι] (ρ : Law (Finset ι)) (h : ρ.MutuallyIndep fun i R => decide (i ∈ R)) :
    ρ = independentSubset fun i => ρ.pr (i ∈ ·) := by
  simp only [Law.MutuallyIndep, Law.map_eq_coin, decide_eq_true_eq] at h
  rw [independentSubset, ← h, Law.map_map]
  simp

/-- The distribution `νₘ` is the mean of the product distributions with bias `θʲ / 2`, for `j = 1, …, m`. -/
theorem mass_scaleMixture (m : ℕ) [NeZero m] (x : ι → Bool) : (scaleMixture ι m).mass x =
    (∑ j ∈ Finset.Icc 1 m, ∏ i, if x i then θ ^ j / 2 else 1 - θ ^ j / 2) / m := by
  have bias (j : ℕ) (b : Bool) : (coin (θ ^ j / 2)).mass b = if b then θ ^ j / 2 else 1 - θ ^ j / 2 :=
    mass_coin (by linarith [(θ_pow_mem_Icc j).1]) (by linarith [(θ_pow_mem_Icc j).2]) b
  simp only [scaleMixture, Law.mass_bind, ex_unif, Law.mass_pi, bias, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range fun j => ∏ i, if x i then θ ^ (j + 1) / 2 else 1 - θ ^ (j + 1) / 2,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [add_comm 1, Nat.add_sub_cancel]

/-- **Definition 1.1 in Mathlib's terms alone.** The distribution need not even have finite support, because one polynomial
can stand for all those that are right at the same inputs. -/
theorem pdeg_le_iff_exists_pmf (F : Type*) [Field F] {ε : ℝ} (hε : 0 ≤ ε) (d : ℕ) :
    pdeg F ε f ≤ d ↔ ∃ p : PMF (MvPolynomial ι F), (∀ P ∈ p.support, totalDegree P ≤ d) ∧
      ∀ x : ι → Bool, .ofReal (1 - ε) ≤ p.toOuterMeasure {P | eval (fun i => ((x i).toNat : F)) P = (f x).toNat} := by
  let right (P : MvPolynomial ι F) := {x | eval (cubePoint x) P = bit (f x)}
  have cast (b : Bool) : (b.toNat : F) = bit b := by cases b <;> simp
  simp only [cast]
  constructor
  · intro low
    obtain ⟨p, hp⟩ := pdeg_attained F hε f
    refine ⟨p.toPMF, fun P hP => (hp.degree_le P (by simpa using hP)).trans low, fun x => ?_⟩
    rw [Law.toPMF_toOuterMeasure]
    exact ENNReal.ofReal_le_ofReal (hp.correct x)
  · rintro ⟨p, degree, correct⟩
    let representative := invFunOn right p.support
    obtain ⟨q, hq⟩ := Law.exists_toPMF_eq (p.map (representative ∘ right)) <| by
      rw [PMF.support_map, Set.image_comp]
      exact (Set.toFinite _).image _
    refine Nat.sInf_le ⟨q, fun Q hQ => ?_, fun x => ?_⟩
    · rw [← Finset.mem_coe, ← Law.support_toPMF, hq, PMF.mem_support_map_iff] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      exact degree _ (invFunOn_apply_mem hP)
    · rw [← ENNReal.ofReal_le_ofReal_iff (q.pr_nonneg _)]
      refine le_of_le_of_eq ((correct x).trans ?_) (q.toPMF_toOuterMeasure {P | x ∈ right P})
      rw [hq, PMF.toOuterMeasure_map_apply]
      exact p.toOuterMeasure_mono fun P ⟨hx, hP⟩ => (invFunOn_apply_eq (f := right) hP).ge hx

open MeasureTheory in
/-- A polynomial drawn from any probability space is no better than one with finite support. The sets of outcomes with a wrong
value need not be measurable: each lies in a measurable set of the same outer measure. -/
theorem pdeg_le_of_measure (F : Type*) [Field F] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (P : Ω → MvPolynomial ι F) {ε : ℝ} {d : ℕ} (degree : ∀ᵐ ω ∂ν, totalDegree (P ω) ≤ d)
    (error : ∀ x, ν.real {ω | eval (cubePoint x) (P ω) ≠ bit (f x)} ≤ ε) : pdeg F ε f ≤ d := by
  classical
  let hull (x : ι → Bool) := toMeasurable ν {ω | eval (cubePoint x) (P ω) ≠ bit (f x)}
  let pattern (ω : Ω) (x : ι → Bool) : Bool := ω ∈ hull x
  have measurable : Measurable pattern := measurable_pi_iff.2 fun x =>
    measurable_to_bool (by simp [pattern, Set.preimage, hull])
  have : IsProbabilityMeasure (ν.map pattern) := ⟨by simp [Measure.map_apply measurable]⟩
  obtain ⟨q, hq⟩ := Law.exists_toPMF_eq (ν.map pattern).toPMF (Set.toFinite _)
  have pr (E : Set ((ι → Bool) → Bool)) : q.pr (· ∈ E) = ν.real (pattern ⁻¹' E) := by
    rw [← Law.toPMF_toMeasure_real, hq, Measure.toPMF_toMeasure, map_measureReal_apply measurable .of_discrete]
  have exists_low (s) (hs : s ∈ q.support) : ∃ ω, pattern ω = s ∧ totalDegree (P ω) ≤ d := by
    have pos : ν (pattern ⁻¹' {s}) ≠ 0 := fun zero => (Law.mem_support_iff_pos.1 hs).ne' <|
      (pr {s}).trans (by rw [Measure.real, zero, ENNReal.toReal_zero])
    exact ((frequently_ae_mem_iff.2 pos).and_eventually degree).exists
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure ν
  choose! ω same low using exists_low
  refine pdeg_le q (fun s x => eval (cubePoint x) (P (ω s))) (fun s hs => .of_eval (low s hs)) fun x => ?_
  calc _ ≤ q.pr (· ∈ {s | s x}) := Law.pr_mono_support _ fun s hs wrong => by
        rw [← same s hs]
        exact decide_eq_true (subset_toMeasurable _ _ wrong)
    _ = ν.real (hull x) := by rw [pr]; congr 1; ext; simp [pattern]
    _ ≤ ε := by rw [Measure.real, measure_toMeasurable]; exact error x

/-! ## Examples -/

variable (F : Type*) [Field F]

omit [Fintype ι] in
/-- At error `1 / 2` a fair coin will do, for every function. -/
theorem pdeg_half (f : (ι → Bool) → Bool) : pdeg F (1 / 2) f = 0 := by
  refine Nat.le_zero.1 (pdeg_le (unif Bool) (fun b _ => bit b) (fun _ _ => .const _) fun x => ?_)
  simp only [ne_eq, bit_injective.eq_iff, Law.pr_not, pr_unif_eq]
  norm_num

/-- Below error `1 / 2` constants will not do, even the constant `1` for OR, which is wrong on only one input. -/
theorem pdeg_ne_zero {ε : ℝ} (h0 : 0 ≤ ε) (small : ε < 1 / 2) {x y : ι → Bool} (ne : f x ≠ f y) : pdeg F ε f ≠ 0 := by
  intro zero
  obtain ⟨p, degree, error⟩ := exists_optimal F h0 f
  have always : p.pr (fun P => P x ≠ bit (f x) ∨ P y ≠ bit (f y)) = 1 := Law.pr_eq_one_iff.2 fun P hP => by
    obtain ⟨Q, hQ, value⟩ := degree P hP
    rw [zero, Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at hQ
    by_contra! right
    refine ne (bit_injective (F := F) ?_)
    rw [← right.1, ← right.2, value, value, hQ, eval_C, eval_C]
  linarith [p.pr_or_le (fun P => P x ≠ bit (f x)) fun P => P y ≠ bit (f y), error x, error y]

/-- A random choice helps. Each of `x₀ + x₁`, `x₀`, `x₁` and `1` is wrong on a different input, while the exact degree is `2`. -/
theorem pdeg_OR_two : pdeg F (1 / 4) (OR (Fin 2)) = 1 := by
  refine le_antisymm ?_ (Nat.pos_of_ne_zero
    (pdeg_ne_zero F (by norm_num) (by norm_num) (x := origin) (y := fun _ => true) (by simp)))
  refine pdeg_le (unif (Bool × Bool))
    (fun w x => (if w.1 then bit (x 1) else 0) + (if w.2 then bit (x 0) else 0) + if w.1 || w.2 then 0 else 1)
    (fun w _ => ?_) fun x => ?_
  · refine .add (.add ?_ ?_) (.const _) <;> split_ifs <;> first | exact degree_bit _ | exact .const _
  · refine (Law.pr_mono _ (E' := (· = (x 0, x 1))) fun (a, b) wrong => ?_).trans (pr_unif_eq _).le |>.trans (by norm_num)
    revert wrong
    simp only [OR, Fin.exists_fin_two]
    cases a <;> cases b <;> cases x 0 <;> cases x 1 <;> simp

theorem dependsOnAll_OR [DecidableEq ι] : DependsOnAll (OR ι) := fun i =>
  ⟨origin, by simpa [origin] using ⟨i, by simp⟩⟩

/-- A single bit has degree at most `1`, and does not depend on the other bits. -/
theorem one_bit {i j : ι} [DecidableEq ι] (ne : i ≠ j) :
    pdeg F (1 / 3) (fun x : ι → Bool => x i) ≤ 1 ∧ ¬DependsOnAll fun x : ι → Bool => x i :=
  ⟨pdeg_le_of_exact (by norm_num) (degree_bit i), fun h => (h j).elim fun _ flips => flips (update_of_ne ne _ _)⟩

/-- The three cubes of Figure 2. -/
theorem figure_of_cubes : let B := supp ((1 - X 0) * (1 - X 1 - X 2) : MvPolynomial (Fin 3) F)
    μ B = 1 / 4 ∧ μ (cylinder B {1, 2}) = 1 / 2 ∧ μ (cylinder B {0, 1}) = 1 := by
  intro B
  have points : B = {x | x 0 = false ∧ x 1 = x 2} := by
    ext x
    simp only [B, supp, mem_support, Set.mem_ofPred_eq, map_mul, map_sub, map_one, eval_X, cubePoint]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> simp
  have count (E : (Fin 3 → Bool) → Prop) [DecidablePred E] (c : ℕ) (h : (Finset.univ.filter E).card = c) :
      (unif (Fin 3 → Bool)).pr E = c / 8 := by
    rw [pr_unif, h]
    norm_num
  simp only [points, μ, cylinder, Set.mem_ofPred_eq]
  exact ⟨(count _ 2 (by decide)).trans (by norm_num), (count _ 4 (by decide)).trans (by norm_num),
    (count _ 8 (by decide)).trans (by norm_num)⟩

/-- Lemma 2.1 needs its bound on the degree. The support of a product of `k` variables grows by a factor of `(1 + η)ᵏ`. -/
theorem growth_of_product [DecidableEq ι] {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    ((randomSubset ι η).ex fun R => μ (cylinder (supp (∏ i, X i : MvPolynomial ι F)) R)) =
      (1 + η) ^ Fintype.card ι * μ (supp (∏ i, X i : MvPolynomial ι F)) := by
  have grown (R : Finset ι) :
      μ (cylinder (supp (∏ i, X i : MvPolynomial ι F)) R) = (∏ _i ∈ R, 2) / 2 ^ Fintype.card ι := by
    have mem (x) : x ∈ cylinder (supp (∏ i, X i : MvPolynomial ι F)) R ↔ ∀ i ∈ Rᶜ, x i = true := by
      simp only [cylinder, supp, mem_support, Set.mem_ofPred_eq, map_prod, eval_X, Finset.prod_ne_zero_iff, cubePoint]
      exact ⟨fun ⟨y, hy, agree⟩ i hi => by simpa [agree i (Finset.mem_compl.1 hi)] using hy i (Finset.mem_univ i),
        fun h => ⟨fun _ => true, by simp, fun i hi => (h i (Finset.mem_compl.2 hi)).symm⟩⟩
    rw [μ, Law.pr_congr _ mem, unif_pi, Law.pr_pi_forall_mem (fun _ => unif Bool) Rᶜ fun _ b => b = true,
      ← Finset.card_add_card_compl R]
    simp [pr_unif_eq, pow_add, -Finset.card_add_card_compl, div_mul_eq_div_div]
  have start := grown ∅
  rw [cylinder_empty] at start
  simp only [grown, start, Law.ex_div_const, ex_randomSubset_prod hη.1 hη.2]
  simp
  ring

/-- The chance of an escape from a zero of `x₀ + x₁ - 1` is not zero, over the reals too. -/
theorem escapeProb_two {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    escapeProb (∑ i, X i - C 1 : MvPolynomial (Fin 2) ℝ) η = (1 - (1 - η) ^ 2) / 2 := by
  rw [escapeProb_sum ℝ 1 hη.1 hη.2, Law.pr_congr _ (F := fun x => x 0 ≠ x 1) fun x => ?_, pr_unif]
  · rw [show (Finset.univ.filter fun x : Fin 2 → Bool => x 0 ≠ x 1).card = 2 by decide]
    simp
    ring
  · rw [Fin.sum_univ_two]
    cases x 0 <;> cases x 1 <;> norm_num

/-- Theorem 5.1 needs its bound on the degree. The polynomial for `1 - OR` is `1` at the origin and is rarely nonzero. -/
theorem exists_pr_scaleMixture_lt (m : ℕ) [NeZero m] {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (P : MvPolynomial (Fin n) F), eval 0 P = 1 ∧ (scaleMixture (Fin n) m).pr (· ∈ supp P) < c := by
  have pos : 0 < θ ^ m / 2 := by unfold θ; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log c / (θ ^ m / 2))
  refine ⟨n, ∏ i, (1 - X i), by simp, (Law.pr_mono _ (E' := (· = origin)) fun x hx => ?_).trans_lt
    ((pr_scaleMixture_origin_le m).trans_lt ?_)⟩
  · refine eq_origin_iff.2 fun i => Bool.eq_false_iff.2 fun one => hx ?_
    exact (map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [cubePoint, one]))
  · rw [← Real.lt_log_iff_exp_lt hc, Fintype.card_fin]
    linarith [(div_lt_iff₀ pos).1 hn]

end OrDegree
