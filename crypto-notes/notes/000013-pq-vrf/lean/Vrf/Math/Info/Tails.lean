import Vrf.Math.Info.Product
/-! # Hoeffding, Pinsker and McDiarmid on finite spaces, and the bridge from PMF to weights -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Math.Info
open Finset Real LowerBounds.Entropy
open scoped Classical

section PMF
variable {α : Type*} [Fintype α]
theorem isProb_toReal (μ : PMF α) : IsProb fun a => (μ a).toReal :=
  ⟨fun _ => ENNReal.toReal_nonneg, by
    rw [← ENNReal.toReal_sum fun a _ => μ.apply_ne_top a, ← tsum_fintype (L := SummationFilter.unconditional _), μ.tsum_coe]; rfl⟩
theorem toOuterMeasure_toReal (μ : PMF α) (E : α → Prop) :
    (μ.toOuterMeasure {a | E a}).toReal = prob (fun a => (μ a).toReal) E := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun a _ => by
    by_cases h : E a <;> simp [Set.indicator, h, μ.apply_ne_top]]
  exact sum_congr rfl fun a _ => by by_cases h : E a <;> simp [Set.indicator, h]
/-- Weights as a PMF. -/
def toPMF {p : α → ℝ} (hp : IsProb p) : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hp.nonneg a, hp.sum_one, ENNReal.ofReal_one])
theorem toPMF_toReal {p : α → ℝ} (hp : IsProb p) (a : α) : (toPMF hp a).toReal = p a :=
  ENNReal.toReal_ofReal (hp.nonneg a)
theorem isProb_unif [Nonempty α] : IsProb fun _ : α => (Fintype.card α : ℝ)⁻¹ :=
  ⟨fun _ => by positivity, by simp⟩
end PMF

variable {α : Type*} [Fintype α] {p q : α → ℝ}

/-- **Hoeffding's lemma.** -/
theorem hoeffding_lemma (hp : IsProb p) (f : α → ℝ) {a c : ℝ} (hf : ∀ x, f x ∈ Set.Icc a (a + c)) (t : ℝ) :
    ∑ x, p x * exp (t * f x) ≤ exp (t * ∑ x, p x * f x + t ^ 2 * c ^ 2 / 8) := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hI : ∀ g : α → ℝ, ∫ k, g k ∂(toPMF hp).toMeasure = ∑ k, p k * g k := fun g => by
    rw [PMF.integral_eq_sum]; simp [toPMF_toReal]
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := (toPMF hp).toMeasure) (X := f) (a := a) (b := a + c)
    (measurable_from_top.aemeasurable) (Filter.Eventually.of_forall hf)).mgf_le t
  rw [ProbabilityTheory.mgf, hI, hI] at h
  have e : ∑ x, p x * exp (t * f x) = (∑ x, p x * exp (t * (f x - ∑ x, p x * f x))) * exp (t * ∑ x, p x * f x) := by
    rw [sum_mul]; exact sum_congr rfl fun x _ => by rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [e, add_comm, exp_add]
  refine mul_le_mul_of_nonneg_right (h.trans (le_of_eq ?_)) (exp_pos _).le
  congr 1; simp [div_pow]; ring
/-- Hoeffding's lemma for a variable whose values differ by at most c. -/
theorem hoeffding_lemma' (hp : IsProb p) (f : α → ℝ) {c : ℝ} (hf : ∀ x y, f x - f y ≤ c) (t : ℝ) :
    ∑ x, p x * exp (t * f x) ≤ exp (t * ∑ x, p x * f x + t ^ 2 * c ^ 2 / 8) := by
  obtain ⟨x₀, -, -⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := p) (s := univ) (by simp [hp.sum_one])
  obtain ⟨m, -, hm⟩ := exists_min_image univ f ⟨x₀, mem_univ _⟩
  exact hoeffding_lemma hp f (a := f m) (fun x => ⟨hm x (mem_univ _), by linarith [hf x m]⟩) t

/-- **Pinsker's inequality**, for a variable in [0, 1]. -/
theorem pinsker (hp : IsProb p) (hq : IsProb q) (h : AC p q) (f : α → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    2 * (∑ x, p x * f x - ∑ x, q x * f x) ^ 2 ≤ kl p q := by
  set d := ∑ x, p x * f x - ∑ x, q x * f x with hd
  have k := dv hp hq.nonneg h fun x => 4 * d * f x
  have l := hoeffding_lemma hq f (a := 0) (c := 1) (by simpa using hf) (4 * d)
  have pos : 0 < ∑ a, q a * exp (4 * d * f a) := by
    obtain ⟨a, -, ha⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := q) (s := univ) (by simp [hq.sum_one])
    exact lt_of_lt_of_le (mul_pos ha (exp_pos _)) (single_le_sum (f := fun a => q a * exp (4 * d * f a))
      (fun a _ => mul_nonneg (hq.nonneg a) (exp_pos _).le) (mem_univ a))
  have := (log_le_log pos l).trans (log_exp _).le
  have e : ∑ x, p x * (4 * d * f x) = 4 * d * ∑ x, p x * f x := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e] at k
  have : ∑ x, p x * f x = d + ∑ x, q x * f x := by rw [hd]; ring
  rw [this] at k; nlinarith
theorem pinsker_event (hp : IsProb p) (hq : IsProb q) (h : AC p q) (E : α → Prop) :
    2 * (prob p E - prob q E) ^ 2 ≤ kl p q := by
  simpa [prob] using pinsker hp hq h (fun x => if E x then 1 else 0) fun x => by split_ifs <;> simp
/-- Pinsker's inequality for the sum of absolute differences, which is twice the statistical distance. -/
theorem pinsker_l1 (hp : IsProb p) (hq : IsProb q) (h : AC p q) : (∑ x, |p x - q x|) ^ 2 ≤ 2 * kl p q := by
  have k := pinsker_event hp hq h fun x => q x ≤ p x
  have : ∑ x, |p x - q x| = 2 * (prob p (fun x => q x ≤ p x) - prob q fun x => q x ≤ p x) := by
    have e : ∑ x, |p x - q x| + (∑ x, p x - ∑ x, q x) =
        2 * (prob p (fun x => q x ≤ p x) - prob q fun x => q x ≤ p x) := by
      rw [prob_eq, prob_eq, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    rw [hp.sum_one, hq.sum_one] at e; linarith
  rw [this]; linarith
/-- **Chernoff's step.** -/
theorem prob_le_mgf (hp : ∀ a, 0 ≤ p a) (f : α → ℝ) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    prob p (fun x => u ≤ f x) ≤ (∑ x, p x * exp (t * f x)) * exp (-(t * u)) := by
  rw [prob_eq, sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc, ← exp_add]
  split_ifs with h
  · exact le_mul_of_one_le_right (hp x) (one_le_exp (by nlinarith))
  · exact mul_nonneg (hp x) (exp_pos _).le

variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, Fintype (Y i)] {w : (i : ι) → Y i → ℝ}
  {f : ((i : ι) → Y i) → ℝ} {s : Finset ι}

theorem part_singleton (hw : ∀ i, IsProb (w i)) (i : ι) (f : ((i : ι) → Y i) → ℝ) (x : (i : ι) → Y i) :
    part w {i} f x = ∑ y, w i y * f (Function.update x i y) := by
  have e : ∀ z : (i : ι) → Y i, ({i} : Finset ι).piecewise z x = Function.update x i (z i) := fun z => by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [piecewise, h]
  simp only [part, e, ex]
  rw [sum_mul_comp (piW w) (fun z => z i) fun y => f (Function.update x i y)]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  have := Fintype.prod_sum (ι := ι) fun j (a : Y j) => if h : j = i then (if h ▸ a = y then w j a else 0) else w j a
  rw [prod_eq_single i (fun j _ hj => by simp [hj, (hw j).sum_one]) (by simp)] at this
  simp only [dif_pos, sum_ite_eq', mem_univ, if_true] at this
  rw [this, mass, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  split_ifs with h
  · exact prod_congr rfl fun j _ => by by_cases hj : j = i <;> simp [hj]; subst hj; simp [h]
  · exact (prod_eq_zero (mem_univ i) (by simp [h])).symm

/-- **McDiarmid's inequality**, exponential form, over the coordinates in s. -/
theorem mcdiarmid_part (hw : ∀ i, IsProb (w i)) {c : ι → ℝ}
    (hf : ∀ x i y, f (Function.update x i y) - f x ≤ c i) (t : ℝ) (s : Finset ι) (x : (i : ι) → Y i) :
    part w s (fun x => exp (t * f x)) x ≤ exp (t * part w s f x + t ^ 2 * (∑ i ∈ s, c i ^ 2) / 8) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [part_empty hw]
  | insert i s hi ih =>
    rw [insert_eq, ← part_part hw, ← part_part hw, part_singleton hw, part_singleton hw,
      sum_union (disjoint_singleton_left.2 hi), sum_singleton]
    have l := hoeffding_lemma' (hw i) (fun y => part w s f (Function.update x i y)) (c := c i) (fun y y' => by
      rw [part, part, ← ex_sub]
      refine ex_le hw fun z => ?_
      have : s.piecewise z (Function.update x i y) = Function.update (s.piecewise z (Function.update x i y')) i y := by
        funext j; by_cases h : j = i
        · subst h; simp [piecewise, hi]
        · simp [piecewise, h]
      rw [this]; exact hf _ _ _) t
    calc _ ≤ ∑ y, w i y * exp (t * part w s f (Function.update x i y)) * exp (t ^ 2 * (∑ i ∈ s, c i ^ 2) / 8) :=
          sum_le_sum fun y _ => by
            rw [mul_assoc, ← exp_add]; exact mul_le_mul_of_nonneg_left (ih _) ((hw i).nonneg y)
      _ ≤ _ := by
          rw [← sum_mul]
          refine (mul_le_mul_of_nonneg_right l (exp_pos _).le).trans (le_of_eq ?_)
          rw [← exp_add]; congr 1; ring
theorem mcdiarmid_mgf (hw : ∀ i, IsProb (w i)) {c : ι → ℝ} (hf : ∀ x i y, f (Function.update x i y) - f x ≤ c i)
    (t : ℝ) : ex w (fun x => exp (t * f x)) ≤ exp (t * ex w f + t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  obtain ⟨x, -, -⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := piW w) (s := univ)
    (by simp [(isProb_piW hw).sum_one])
  simpa [part_univ] using mcdiarmid_part hw hf t univ x
/-- **McDiarmid's inequality**, upper tail. For the lower tail apply it to -f. -/
theorem mcdiarmid (hw : ∀ i, IsProb (w i)) {c : ι → ℝ} (hf : ∀ x i y, f (Function.update x i y) - f x ≤ c i)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hc : ∑ i, c i ^ 2 ≤ v) :
    prob (piW w) (fun x => ex w f + u ≤ f x) ≤ exp (-(2 * u ^ 2 / v)) := by
  refine (prob_le_mgf (isProb_piW hw).nonneg f _ (t := 4 * u / v) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mcdiarmid_mgf hw hf _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have : (4 * u / v) ^ 2 * (∑ i, c i ^ 2) ≤ (4 * u / v) ^ 2 * v := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  have e : (4 * u / v) ^ 2 * v = 16 * (u ^ 2 / v) := by field_simp; ring
  have e2 : 4 * u / v * u = 4 * (u ^ 2 / v) := by field_simp
  rw [mul_add, e2, mul_div_assoc 2]; linarith
/-- **Hoeffding's inequality** for a sum of independent variables, each within a range of width c i. -/
theorem hoeffding (hw : ∀ i, IsProb (w i)) (X : (i : ι) → Y i → ℝ) {c : ι → ℝ} (hX : ∀ i y y', X i y - X i y' ≤ c i)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hc : ∑ i, c i ^ 2 ≤ v) :
    prob (piW w) (fun x => ∑ i, ∑ y, w i y * X i y + u ≤ ∑ i, X i (x i)) ≤ exp (-(2 * u ^ 2 / v)) := by
  have e : ex w (fun x => ∑ i, X i (x i)) = ∑ i, ∑ y, w i y * X i y := by
    rw [ex_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← ex_part hw {i}, ← ex_const hw (∑ y, _)]; congr 1; funext x; simp [part_singleton hw]
  rw [← e]
  refine mcdiarmid hw (f := fun x => ∑ i, X i (x i)) (fun x i y => ?_) hu hv hc
  rw [← sum_sub_distrib, sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simpa using hX i y (x i)

/-- **Far sets.** Two sets whose points on a line differ in at least d places cannot both be large on it. -/
theorem far_sets (hw : ∀ i, IsProb (w i)) (A B : ((i : ι) → Y i) → Prop) (x : (i : ι) → Y i) {d n : ℝ} (hd : 0 ≤ d)
    (hn : 0 < n) (hs : (#s : ℝ) ≤ n) (h : ∀ z z', A (s.piecewise z x) → B (s.piecewise z' x) →
      d ≤ #{i ∈ s | z i ≠ z' i}) :
    part w s (fun x => if A x then 1 else 0) x * part w s (fun x => if B x then 1 else 0) x ≤ exp (-(d ^ 2 / n)) := by
  by_cases hA : ∃ z, A (s.piecewise z x)
  swap
  · have : part w s (fun x => if A x then 1 else 0) x = 0 := by
      refine Eq.trans ?_ (ex_const hw 0); rw [part]; congr 1; funext z; exact if_neg fun h => hA ⟨z, h⟩
    rw [this, zero_mul]; exact (exp_pos _).le
  let S := univ.filter fun z => A (s.piecewise z x)
  have hS : S.Nonempty := hA.imp fun z hz => by simpa [S] using hz
  let D : ((i : ι) → Y i) → ℝ := fun v => S.inf' hS fun z => (#{i ∈ s | z i ≠ v i} : ℝ)
  have lip : ∀ v v' i, (∀ j, j ≠ i → v j = v' j) → D v - D v' ≤ 1 := fun v v' i hv => by
    obtain ⟨z, hz, e⟩ := exists_mem_eq_inf' hS fun z => (#{i ∈ s | z i ≠ v' i} : ℝ)
    have h1 : D v ≤ #{i ∈ s | z i ≠ v i} := inf'_le _ hz
    have h2 : #{j ∈ s | z j ≠ v j} ≤ #{j ∈ s | z j ≠ v' j} + 1 :=
      (card_le_card (t := insert i _) fun j hj => by
        by_cases hji : j = i
        · simp [hji]
        · simpa [hji, hv j hji] using hj).trans (card_insert_le _ _)
    have h3 : (#{j ∈ s | z j ≠ v j} : ℝ) ≤ #{j ∈ s | z j ≠ v' j} + 1 := by exact_mod_cast h2
    simp only [D] at *; linarith
  set t := 2 * d / n with ht
  have t0 : 0 ≤ t := by positivity
  have m1 := mcdiarmid_part hw (f := D) (c := fun _ => 1) (fun v i y => lip _ _ i fun j hj => by simp [hj]) t s x
  have m2 := mcdiarmid_part hw (f := D) (c := fun _ => 1) (fun v i y => lip _ _ i fun j hj => by simp [hj]) (-t) s x
  have a : part w s (fun x => if A x then 1 else 0) x ≤ part w s (fun x => exp (-t * D x)) x := ex_mono hw fun z => by
    beta_reduce
    split_ifs with hz
    · have : D (s.piecewise z x) ≤ 0 := (inf'_le _ (show z ∈ S by simpa [S] using hz)).trans (by
        rw [filter_false_of_mem fun i hi => by simp [piecewise, hi]]; simp)
      exact one_le_exp (by nlinarith)
    · exact (exp_pos _).le
  have b : part w s (fun x => if B x then 1 else 0) x ≤ part w s (fun x => exp (t * D x)) x * exp (-(t * d)) := by
    rw [part, part, ← ex_mul_right]
    refine ex_mono hw fun z' => ?_
    rw [← exp_add]
    split_ifs with hz
    · have : d ≤ D (s.piecewise z' x) := le_inf' _ _ fun z hz' => by
        refine (h z z' (by simpa [S] using hz') hz).trans (le_of_eq ?_)
        congr 2; exact filter_congr fun i hi => by simp [piecewise, hi]
      exact one_le_exp (by nlinarith)
    · exact (exp_pos _).le
  have b0 := part_nonneg (s := s) hw (f := fun x => if B x then 1 else 0) (fun x => by split_ifs <;> norm_num) x
  refine (mul_le_mul (a.trans m2) (b.trans (mul_le_mul_of_nonneg_right m1 (exp_pos _).le)) b0 (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, even_two, Even.neg_pow]
  have : t ^ 2 * #s ≤ t ^ 2 * n := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have e : t ^ 2 * n = 4 * (d ^ 2 / n) := by rw [ht]; field_simp; ring
  have e2 : t * d = 2 * (d ^ 2 / n) := by rw [ht]; field_simp
  linarith

end Vrf.Math.Info
