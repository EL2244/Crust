import DenseCNF.Matroids.Polytope
import Shared.Probability.Basic
/-!
# Rounding with negative correlation (Lemma 10.1)

A point of the matroid polytope is rounded by random moves with mean zero, each of which trades weight between at most
two elements. A product of affine functions that all increase, or all decrease, is concave along such a move, so its
mean never increases. The paper makes these moves by exchanges between bases; here they are made in the polytope itself.
-/
namespace DenseCNF.Polytope
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {r : Finset α → ℕ} {y : α → ℝ}

/-- In the direction `δ`, a product of nonnegative affine factors with slopes of one sign stays below its tangent. -/
def IsSwap (δ : α → ℝ) : Prop := ∀ g w : α → ℝ, (∀ e, 0 ≤ g e) → (∀ i j, 0 ≤ w i * w j) →
  ∃ slope, ∀ s, ∏ e, (g e - s * w e * δ e) ≤ ∏ e, g e + s * slope

private theorem prod_moved (g w δ : α → ℝ) (s : ℝ) (S : Finset α) (h : ∀ e ∉ S, δ e = 0) :
    ∏ e, (g e - s * w e * δ e) = (∏ e ∈ S, (g e - s * w e * δ e)) * ∏ e ∈ Sᶜ, g e := by
  rw [← prod_mul_prod_compl S]
  exact congrArg _ (prod_congr rfl fun e he => by simp [h e (mem_compl.1 he)])

theorem isSwap_single (i : α) : IsSwap (Pi.single i 1) := fun g w _ _ => ⟨-w i * ∏ e ∈ {i}ᶜ, g e, fun s => by
  rw [prod_moved g w _ s {i} (by simp_all), ← prod_mul_prod_compl {i} g]
  simp only [prod_singleton, Pi.single_eq_same]
  linarith⟩

theorem isSwap_pair {i j : α} (ne : i ≠ j) : IsSwap (Pi.single i 1 - Pi.single j 1) := fun g w hg hw =>
  ⟨(g i * w j - w i * g j) * ∏ e ∈ {i, j}ᶜ, g e, fun s => by
    rw [prod_moved g w _ s {i, j} (by simp_all), ← prod_mul_prod_compl {i, j} g]
    simp only [prod_pair ne, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne, Pi.single_eq_of_ne ne.symm]
    have : 0 ≤ s ^ 2 * (w i * w j) * ∏ e ∈ {i, j}ᶜ, g e :=
      mul_nonneg (mul_nonneg (sq_nonneg s) (hw i j)) (prod_nonneg fun e _ => hg e)
    linarith⟩

/-- A point that is not integral can make a swap in both directions. -/
theorem Feasible.exists_swap (hy : Feasible r y) (hr : IsRank r) (le_one : ∀ e, y e ≤ 1)
    (fractional : ∃ e, y e ≠ 0 ∧ y e ≠ 1) : ∃ δ e, δ e ≠ 0 ∧ Free r y δ ∧ IsSwap δ := by
  obtain ⟨i, hi, least⟩ := exists_min_image {e | y e ≠ 0 ∧ y e ≠ 1} (fun e => #(hull r y e))
    (fractional.imp (by simp))
  simp only [mem_filter, mem_univ, true_and] at hi least
  by_cases! unconstrained : ∀ A, Tight r y A → i ∉ A
  · refine ⟨Pi.single i 1, i, by simp, ⟨fun e he => ?_, fun A hA => ?_⟩, isSwap_single i⟩
    · exact Pi.single_eq_of_ne (by grind) _
    · simp [Pi.single_apply, unconstrained A hA]
  obtain ⟨A, hA, hiA⟩ := unconstrained
  -- The least tight set around `i` has integral weight, so it has a second fractional element.
  obtain ⟨j, mem, hj⟩ : ∃ j ∈ (hull r y i).erase i, y j ≠ 0 ∧ y j ≠ 1 := by
    by_contra! integral
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∑ e ∈ (hull r y i).erase i, y e = k :=
      ⟨#{e ∈ (hull r y i).erase i | y e ≠ 0}, by rw [← sum_boole]; exact sum_congr rfl (by grind)⟩
    have tight := hy.tight_hull hr hA hiA
    rw [Tight, ← add_sum_erase _ _ (self_mem_hull i), hk] at tight
    have lower : (k : ℝ) < r (hull r y i) := by linarith [(hy.nonneg i).lt_of_ne' hi.1]
    have upper : (r (hull r y i) : ℝ) < k + 1 := by linarith [(le_one i).lt_of_ne hi.2]
    norm_cast at lower upper
    omega
  obtain ⟨ne, mem⟩ := mem_erase.1 mem
  have mem' : i ∈ hull r y j := eq_of_subset_of_card_le (hull_subset_hull mem) (least j hj) ▸ self_mem_hull i
  refine ⟨_, i, by simp [ne.symm], ⟨fun e he => ?_, fun B hB => ?_⟩, isSwap_pair ne.symm⟩
  · simp [show e ≠ i by grind, show e ≠ j by grind]
  · have : i ∈ B ↔ j ∈ B := ⟨mem_hull.1 mem B hB, mem_hull.1 mem' B hB⟩
    simp [Pi.single_apply, sum_sub_distrib, this]

/-- A point of the polytope is the mean of a random independent set with negative correlation. The factor for `e` is
`c e - w e` if `e` is drawn, and `c e` if not. -/
theorem Feasible.exists_rounding (hy : Feasible r y) (hr : IsRank r) (unit : ∀ e, r {e} ≤ 1) :
    ∃ ν : Law (Finset α), (∀ D ∈ ν.support, #D ≤ r D) ∧ (∀ e, ν.pr (e ∈ ·) = y e) ∧
      ∀ c w : α → ℝ, (∀ e, 0 ≤ c e ∧ w e ≤ c e) → (∀ i j, 0 ≤ w i * w j) →
        (ν.ex fun D => ∏ e, (c e - if e ∈ D then w e else 0)) ≤ ∏ e, (c e - w e * y e) := by
  induction hn : loose r y using Nat.strong_induction_on generalizing y with | _ n ih =>
  subst hn
  have le_one (e : α) : y e ≤ 1 := by simpa using (hy.le_rank {e}).trans (Nat.cast_le.2 (unit e))
  by_cases! integral : ∀ e, y e = 0 ∨ y e = 1
  · refine ⟨.pure ({e | y e = 1} : Finset α), ?_, fun e => ?_, fun c w _ _ => ?_⟩
    · have := hy.le_rank {e | y e = 1}
      rw [sum_congr rfl fun e he => (mem_filter.1 he).2] at this
      simpa using this
    · obtain h | h := integral e <;> simp [Law.pr_pure, h]
    · exact (prod_congr rfl fun e _ => by obtain h | h := integral e <;> simp [h]).le
  -- Go as far as possible in both directions, round the two ends, and mix the results so that the mean is `y`.
  obtain ⟨δ, e, he, free, swap⟩ := hy.exists_swap hr le_one integral
  obtain ⟨s, hs, forward, fewer⟩ := hy.move free he
  obtain ⟨t, ht, backward, fewer'⟩ := hy.move (δ := -δ)
    ⟨fun e h => by simp [free.zero e h], fun A h => by simp [free.tight A h]⟩ (neg_ne_zero.2 he)
  obtain ⟨ν, independent, mean, negative⟩ := ih _ fewer forward rfl
  obtain ⟨ν', independent', mean', negative'⟩ := ih _ fewer' backward rfl
  obtain ⟨p, p_nonneg, p_le, balance⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p * (s + t) = t :=
    ⟨t / (s + t), by positivity, (div_le_one (by positivity)).2 (by linarith), div_mul_cancel₀ _ (by positivity)⟩
  refine ⟨(coin p).bind fun b => if b then ν else ν', fun D hD => ?_, fun e => ?_, fun c w hc hw => ?_⟩
  · obtain ⟨_ | _, -, h⟩ := Law.mem_support_bind.1 hD
    exacts [independent' D h, independent D h]
  · rw [Law.pr_bind, ex_coin p_nonneg p_le]
    simp only [ite_true, Bool.false_eq_true, ite_false, mean, mean', Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    linear_combination δ e * balance
  obtain ⟨slope, tangent⟩ := swap (fun e => c e - w e * y e) w (fun e => by
    linarith [mul_nonneg (sub_nonneg.2 (le_one e)) (hc e).1, mul_nonneg (hy.nonneg e) (sub_nonneg.2 (hc e).2)]) hw
  have ahead := (negative c w hc hw).trans ((prod_congr rfl fun e _ => by simp; ring).trans_le (tangent s))
  have behind := (negative' c w hc hw).trans ((prod_congr rfl fun e _ => by simp; ring).trans_le (tangent (-t)))
  rw [Law.ex_bind, ex_coin p_nonneg p_le]
  refine (add_le_add (mul_le_mul_of_nonneg_left ahead p_nonneg)
    (mul_le_mul_of_nonneg_left behind (sub_nonneg.2 p_le))).trans_eq ?_
  linear_combination slope * balance

/-- The form that Lemmas 9.2 and 9.3 use: a random independent set that meets every set of elements at least as reliably
as if each element `e` were drawn independently with probability `y e`. -/
theorem Feasible.round (hy : Feasible r y) (hr : IsRank r) (unit : ∀ e, r {e} ≤ 1) :
    ∃ ν : Law (Finset α), (∀ D ∈ ν.support, #D ≤ r D) ∧ ∀ w : α → ℝ, (∀ e, 0 ≤ w e ∧ w e ≤ 1) →
      (ν.ex fun D => ∏ e ∈ D, (1 - w e)) ≤ ∏ e, (1 - w e * y e) := by
  obtain ⟨ν, independent, -, negative⟩ := hy.exists_rounding hr unit
  refine ⟨ν, independent, fun w hw => (ν.ex_congr fun D => ?_).trans_le
    (negative 1 w (fun e => ⟨zero_le_one, (hw e).2⟩) fun i j => mul_nonneg (hw i).1 (hw j).1)⟩
  rw [← univ_inter D, ← prod_ite_mem, univ_inter]
  exact prod_congr rfl fun e _ => by split_ifs <;> simp

/-- **Lemma 10.1,** for Mathlib's matroids. A convex combination of bases is a law `mix` on them. -/
theorem exists_random_base (M : Matroid α) (mix : Law (Finset α)) (bases : ∀ B ∈ mix.support, M.IsBase B) :
    ∃ ν : Law (Finset α), (∀ B ∈ ν.support, M.IsBase B) ∧ (∀ e, ν.pr (e ∈ ·) = mix.pr (e ∈ ·)) ∧
      ∀ g : α → Bool → ℝ, (∀ e b, 0 ≤ g e b) → (∀ e, Monotone (g e)) ∨ (∀ e, Antitone (g e)) →
        (ν.ex fun B => ∏ e, g e (e ∈ B)) ≤ ∏ e, ν.ex fun B => g e (e ∈ B) := by
  have finite (A : Finset α) : M.eRk A ≠ ⊤ := ((M.eRk_le_encard A).trans_lt A.finite_toSet.encard_lt_top).ne
  let r (A : Finset α) : ℕ := (M.eRk A).toNat
  have cast (A : Finset α) : (r A : ℕ∞) = M.eRk A := ENat.natCast_toNat (finite A)
  have indep {A : Finset α} : M.Indep A ↔ #A ≤ r A := by
    rw [M.indep_iff_eRk_eq_encard_of_finite A.finite_toSet, ← Nat.cast_le (α := ℕ∞), cast,
      ← Set.encard_coe_eq_coe_finsetCard]
    exact ⟨ge_of_eq, (M.eRk_le_encard A).antisymm⟩
  have hr : IsRank r := ⟨by simp [r], fun A B h => ENat.toNat_le_toNat (M.eRk_mono h) (finite B), fun A B => by
    rw [← Nat.cast_le (α := ℕ∞)]; push_cast; rw [cast, cast, cast, cast, add_comm, coe_union, coe_inter]
    exact M.eRk_inter_add_eRk_union_le A B⟩
  have count (μ : Law (Finset α)) (A : Finset α) : ∑ e ∈ A, μ.pr (e ∈ ·) = μ.ex fun B => #(A ∩ B) := by
    simp only [Law.pr_eq, ← Law.ex_sum, sum_boole, filter_mem_eq_inter]
  have feasible : Feasible r fun e => mix.pr (e ∈ ·) := ⟨fun e => mix.pr_nonneg _, fun A => by
    rw [count]
    exact mix.ex_le_const_support fun B hB => Nat.cast_le.2 <|
      (indep.1 ((bases B hB).indep.subset (coe_subset.2 inter_subset_right))).trans (hr.mono inter_subset_left)⟩
  obtain ⟨ν, independent, mean, negative⟩ := feasible.exists_rounding hr fun e =>
    ENat.toNat_le_of_le_natCast (by simpa using M.eRk_le_encard {e})
  refine ⟨ν, fun D hD => ?_, mean, fun g nonneg monotone => ?_⟩
  · -- The mean size is that of a base, and no independent set is larger.
    obtain ⟨B, hB⟩ := mix.support_nonempty
    have same (B') (hB' : B' ∈ mix.support) : #B' = #B := by
      simpa using (bases B' hB').encard_eq_encard_of_isBase (bases B hB)
    have le (D) (hD : D ∈ ν.support) : #D ≤ #B := by
      simpa using (indep.2 (independent D hD)).encard_le_eRank.trans_eq (bases B hB).encard_eq_eRank.symm
    have size : (ν.ex fun D => #D) = #B := by
      have := (count ν univ).symm.trans ((sum_congr rfl fun e _ => mean e).trans (count mix univ))
      simp only [univ_inter] at this
      rw [this, mix.ex_congr_support fun B' hB' => by rw [same B' hB'], Law.ex_const]
    have short : (ν.ex fun D => (#B - #D : ℕ)) = 0 := by
      rw [ν.ex_congr_support fun D hD => Nat.cast_sub (le D hD), Law.ex_sub, size, Law.ex_const, sub_self]
    have := Nat.cast_eq_zero.1 ((ν.ex_eq_zero_iff fun _ => Nat.cast_nonneg _).1 short D hD)
    exact (indep.2 (independent D hD)).isBase_of_eRk_ge D.finite_toSet <| by
      rw [← (bases B hB).encard_eq_eRank, (indep.2 (independent D hD)).eRk_eq_encard]
      simpa using Nat.sub_eq_zero_iff_le.1 this
  have factor (e) (B : Finset α) : g e (e ∈ B) = g e false - if e ∈ B then g e false - g e true else 0 := by
    split_ifs with h <;> simp [h]
  simp only [factor]
  refine (negative _ _ (fun e => ⟨nonneg e _, sub_le_self _ (nonneg e _)⟩) fun i j => ?_).trans_eq
    (prod_congr rfl fun e _ => by rw [Law.ex_sub, Law.ex_const, Law.ex_ite, mean]; ring)
  obtain h | h := monotone
  · exact mul_nonneg_iff.2 (.inr ⟨sub_nonpos.2 (h i (Bool.false_le _)), sub_nonpos.2 (h j (Bool.false_le _))⟩)
  · exact mul_nonneg (sub_nonneg.2 (h i (Bool.false_le _))) (sub_nonneg.2 (h j (Bool.false_le _)))

end DenseCNF.Polytope
