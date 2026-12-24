import Shared.Algebra.MvPolynomial.Functions

/-!
# The Schwartz–Zippel lemma

A nonzero polynomial is nonzero on most of a large grid. All forms follow from one count, `footprint_bound`: if `s` is the
last monomial of the polynomial in dictionary order, then choosing the coordinates one at a time rules out at most `s i`
values for the coordinate `i`. Mathlib has the lemma for the variables `Fin n` and with values in `ℚ≥0`; the forms here are
for any finite set of variables, as real fractions and as counts.
-/

noncomputable section

open Finset
open Fintype (piFinset mem_piFinset card_piFinset)

namespace MvPolynomial

variable {σ ι R : Type*} [CommRing R] [IsDomain R]

private theorem footprint_fin [DecidableEq R] {n : ℕ} (S : Fin n → Finset R) (I : Finset ι) (hI : I.Nonempty)
    (c : ι → R) (hc : ∀ j ∈ I, c j ≠ 0) (e : ι → Fin n → ℕ) (he : ∀ j ∈ I, ∀ k ∈ I, e j = e k → j = k) :
    ∃ j ∈ I, ∏ i, (#(S i) - e j i) ≤ #{x ∈ piFinset S | ∑ j ∈ I, c j * ∏ i, x i ^ e j i ≠ 0} := by
  induction n generalizing I with
  | zero =>
    obtain ⟨j, hj⟩ := hI
    obtain rfl : I = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun k hk => he k hk j hj (_root_.funext fun i => i.elim0)⟩
    exact ⟨j, hj, by simp [hc j hj]⟩
  | succ n ih =>
    obtain ⟨m, hm, hmax⟩ := exists_max_image I (e · 0) hI
    obtain ⟨j, hj, h⟩ := ih (fun i => S i.succ) {j ∈ I | e j 0 = e m 0} ⟨m, by simp [hm]⟩
      (fun j hj => hc j (mem_filter.1 hj).1) (fun j i => e j i.succ) fun j hj k hk h =>
        he j (mem_filter.1 hj).1 k (mem_filter.1 hk).1 <|
          _root_.funext (Fin.cases ((mem_filter.1 hj).2.trans (mem_filter.1 hk).2.symm) (congrFun h))
    refine ⟨j, (mem_filter.1 hj).1, ?_⟩
    rw [Fin.prod_univ_succ, (mem_filter.1 hj).2, mul_comm]
    refine (Nat.mul_le_mul_right _ h).trans ?_
    let P (y : Fin n → R) : Polynomial R := ∑ j ∈ I, Polynomial.monomial (e j 0) (c j * ∏ i, y i ^ e j i.succ)
    refine (card_nsmul_le_sum _ (fun y => #{a ∈ S 0 | (P y).eval a ≠ 0}) _ fun y hy => ?_).trans ?_
    · have hdeg : (P y).natDegree ≤ e m 0 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => (Polynomial.natDegree_monomial_le _).trans (hmax j hj)
      have hP : P y ≠ 0 := fun h0 => (mem_filter.1 hy).2 <| by
        simpa only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sum_filter, Polynomial.coeff_zero]
          using congrArg (Polynomial.coeff · (e m 0)) h0
      have := mt (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P y) {a ∈ S 0 | (P y).eval a = 0}
        fun a ha => (mem_filter.1 ha).2) hP
      have := card_filter_add_card_filter_not (s := S 0) fun a => (P y).eval a = 0
      simp only [ne_eq]; omega
    · rw [← card_sigma]
      refine card_le_card_of_injOn (fun z => Fin.cons z.2 z.1) (fun ⟨y, a⟩ hz => ?_) fun ⟨y, a⟩ _ ⟨z, b⟩ _ h => ?_
      · simp only [mem_coe, mem_sigma, mem_filter, mem_piFinset] at hz ⊢
        refine ⟨Fin.cases hz.2.1 hz.1.1, fun h0 => hz.2.2 (Eq.trans ?_ h0)⟩
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
        exact sum_congr rfl fun _ _ => by ring
      · obtain ⟨rfl, rfl⟩ : a = b ∧ y = z := ⟨congrFun h 0, _root_.funext fun i => congrFun h i.succ⟩
        rfl

section Count
variable [Fintype σ] [DecidableEq σ] [DecidableEq R] {p : MvPolynomial σ R}

/-- A nonzero polynomial has a monomial `s` for which it is nonzero at `∏ (|S i| - s i)` points of the grid, or more. -/
theorem footprint_bound (hp : p ≠ 0) (S : σ → Finset R) :
    ∃ s ∈ p.support, ∏ i, (#(S i) - s i) ≤ #{x ∈ piFinset S | eval x p ≠ 0} := by
  obtain ⟨n, ⟨π⟩⟩ : ∃ n, Nonempty (Fin n ≃ σ) := ⟨_, ⟨(Fintype.equivFin σ).symm⟩⟩
  obtain ⟨s, hs, h⟩ := footprint_fin (fun i => S (π i)) p.support (support_nonempty.2 hp) (p.coeff ·)
    (fun _ => mem_support_iff.1) (fun s i => s (π i)) fun s _ t _ h => Finsupp.ext (π.surjective.forall.2 (congrFun h))
  refine ⟨s, hs, (π.prod_comp _).symm.trans_le (h.trans ?_)⟩
  refine card_le_card_of_injOn (fun x i => x (π.symm i)) (fun x hx => ?_) fun x _ y _ h =>
    _root_.funext fun i => by simpa using congrFun h (π i)
  simp only [mem_coe, mem_filter, mem_piFinset] at hx ⊢
  exact ⟨fun i => by simpa using hx.1 (π.symm i), by simpa only [eval_eq', ← π.prod_comp, π.symm_apply_apply] using hx.2⟩

private theorem one_sub_sum_le_prod (I : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (h : ∀ i, 1 - b i ≤ a i) :
    1 - ∑ i ∈ I, b i ≤ ∏ i ∈ I, a i := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons i I hi ih =>
    have : ∏ i ∈ I, a i ≤ 1 := prod_le_one₀ (fun i _ => (ha i).1) fun i _ => (ha i).2
    rw [sum_cons, prod_cons]
    nlinarith [h i, mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 (ha i).2)]

/-- The fraction of zeros in a grid is at most `∑ s i / |S i|` for some monomial `s`. -/
theorem exists_mem_support_zeros_le (hp : p ≠ 0) (S : σ → Finset R) :
    ∃ s ∈ p.support, (#{x ∈ piFinset S | eval x p = 0} / ∏ i, (#(S i) : ℝ) : ℝ) ≤ ∑ i, (s i / #(S i) : ℝ) := by
  obtain ⟨s, hs, h⟩ := footprint_bound hp S
  refine ⟨s, hs, ?_⟩
  obtain h0 | hpos := (prod_nonneg fun i (_ : i ∈ univ) => Nat.cast_nonneg (α := ℝ) #(S i)).eq_or_lt
  · rw [← h0, div_zero]; exact sum_nonneg fun _ _ => by positivity
  have hS (i) : (0 : ℝ) < #(S i) := (Nat.cast_nonneg _).lt_of_ne' (prod_ne_zero_iff.1 hpos.ne' i (mem_univ i))
  have key := one_sub_sum_le_prod univ (fun i => ((#(S i) - s i : ℕ) / #(S i) : ℝ)) (fun i => s i / #(S i))
    (fun i => ⟨by positivity, (div_le_one (hS i)).2 (Nat.cast_le.2 (Nat.sub_le ..))⟩) fun i => by
      rw [sub_le_iff_le_add, ← add_div, one_le_div (hS i)]; exact_mod_cast le_tsub_add
  rw [prod_div_distrib, le_div_iff₀ hpos] at key
  have total := (card_filter_add_card_filter_not (s := piFinset S) fun x => eval x p = 0).trans (card_piFinset S)
  have : (#{x ∈ piFinset S | eval x p = 0} + ∏ i, ((#(S i) - s i : ℕ) : ℝ) : ℝ) ≤ ∏ i, (#(S i) : ℝ) := by
    exact_mod_cast (Nat.add_le_add_left h _).trans_eq total
  rw [div_le_iff₀ hpos]; linarith

/-- **Schwartz–Zippel**, with the degrees in the single variables. -/
theorem schwartz_zippel_sum_degreeOf_real (hp : p ≠ 0) (S : σ → Finset R) :
    (#{x ∈ piFinset S | eval x p = 0} / ∏ i, (#(S i) : ℝ) : ℝ) ≤ ∑ i, (degreeOf i p / #(S i) : ℝ) :=
  have ⟨_, hs, h⟩ := exists_mem_support_zeros_le hp S
  h.trans <| sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 (monomial_le_degreeOf i hs)) (Nat.cast_nonneg _)

/-- **Schwartz–Zippel**: a nonzero polynomial of degree `d` vanishes on at most a fraction `d / |S|` of `S ^ σ`. -/
theorem schwartz_zippel_totalDegree_real (hp : p ≠ 0) (S : Finset R) :
    (#{x ∈ piFinset fun _ => S | eval x p = 0} / #S ^ Fintype.card σ : ℝ) ≤ p.totalDegree / #S := by
  obtain ⟨s, hs, h⟩ := exists_mem_support_zeros_le hp fun _ => S
  rw [prod_const, card_univ, ← sum_div] at h
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast sum_le_totalDegree hs) (Nat.cast_nonneg _))

/-- **Schwartz–Zippel**, as a count. -/
theorem card_zeros_mul_card_le (hp : p ≠ 0) (S : Finset R) :
    #{x ∈ piFinset fun _ => S | eval x p = 0} * #S ≤ p.totalDegree * #S ^ Fintype.card σ := by
  obtain h | h := Nat.eq_zero_or_pos #S
  · simp [h]
  have h : (0 : ℝ) < #S := Nat.cast_pos.2 h
  exact_mod_cast (div_le_div_iff₀ (pow_pos h _) h).1 (schwartz_zippel_totalDegree_real hp S)

/-- **Schwartz–Zippel** over a whole finite field, as a count. -/
theorem card_zeros_mul_card_le_univ [Fintype R] (hp : p ≠ 0) :
    #{x : σ → R | eval x p = 0} * Fintype.card R ≤ p.totalDegree * Fintype.card R ^ Fintype.card σ := by
  simpa using card_zeros_mul_card_le hp univ

/-- **Schwartz–Zippel** over a whole finite field, as a fraction. -/
theorem schwartz_zippel [Fintype R] {d : ℕ} (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    (#{x : σ → R | eval x p = 0} / Fintype.card (σ → R) : ℝ) ≤ d / Fintype.card R := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.2 hd) (Nat.cast_nonneg _))
  simpa using schwartz_zippel_totalDegree_real hp univ

/-- Two different functions of degree at most `d` agree on at most a fraction `d / |R|` of the points. -/
theorem _root_.HasDegreeLE.card_eq_mul_card_le [Fintype R] {f g : (σ → R) → R} {d : ℕ} (hf : HasDegreeLE f d)
    (hg : HasDegreeLE g d) (h : f ≠ g) : #{x | f x = g x} * Fintype.card R ≤ d * Fintype.card R ^ Fintype.card σ := by
  obtain ⟨p, hp, ep⟩ := hf.sub hg
  have h0 : p ≠ 0 := fun h0 => h (_root_.funext fun x => sub_eq_zero.1 (by simpa [h0] using ep x))
  simpa only [← ep, sub_eq_zero] using (card_zeros_mul_card_le_univ h0).trans (Nat.mul_le_mul_right _ hp)

end Count

theorem exists_eval_ne_zero [Finite σ] [Infinite R] {p : MvPolynomial σ R} (hp : p ≠ 0) : ∃ x, eval x p ≠ 0 :=
  not_forall.1 fun h => hp (MvPolynomial.funext (by simpa using h))

end MvPolynomial
