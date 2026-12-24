import SemiHonest.Background.Threshold

/-!
# A random partition of a metric space

This is Lemma 8.16, due to Călinescu, Karloff and Rabani. Draw a radius, put the points in a random order, and assign each point
to the first one within that radius. The pieces are small. The point that is `j`-th closest to a given pair can cut the pair
only if it comes before all the closer ones, which has probability `1 / j`.
-/

noncomputable section
namespace SemiHonest
open Classical Finset

variable {I : Type}

namespace Partition
variable [Fintype I]

/-- Sort the points by any key. The reciprocals of their ranks have a logarithmic sum. -/
theorem sum_inv_rank_le (key : I → ℝ) {n : ℕ} (card : Fintype.card I ≤ 2 ^ n) :
    ∑ z, 1 / (#{x | key x ≤ key z} : ℝ) ≤ n + 1 := by
  have (s : Finset I) : ∑ z ∈ s, 1 / (#{x | key x ≤ key z} : ℝ) ≤ harmonic #s := by
    induction s using Finset.induction_on_max_value key with
    | empty => simp
    | insert z s new last ih =>
      have rank : #s + 1 ≤ #{x | key x ≤ key z} :=
        card_insert_of_notMem new ▸ card_le_card (insert_subset (by simp) fun x hx => by simpa using last x hx)
      rw [sum_insert new, card_insert_of_notMem new, harmonic_succ, add_comm, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
      gcongr
  have log_card : Real.log (Fintype.card I) ≤ n * Real.log 2 := by
    obtain empty | pos := (Fintype.card I).eq_zero_or_pos
    · simp only [empty, Nat.cast_zero, Real.log_zero]; positivity
    · exact Real.le_pow_iff_log_le (by positivity) two_pos |>.1 (by exact_mod_cast card)
  calc _ ≤ (harmonic (Fintype.card I) : ℝ) := this univ
    _ ≤ 1 + Real.log (Fintype.card I) := harmonic_le_one_add_log _
    _ ≤ n + 1 := by nlinarith [Real.log_two_lt_d9, n.cast_nonneg (α := ℝ)]

/-- `z` is the first point of `s` in the order that `π` gives. -/
def IsFirst (π : Equiv.Perm I) (s : Finset I) (z : I) : Prop :=
  z ∈ s ∧ ∀ z' ∈ s, Fintype.equivFin I (π z) ≤ Fintype.equivFin I (π z')

variable {π : Equiv.Perm I} {s s' : Finset I} {z z' : I}

theorem exists_isFirst (π : Equiv.Perm I) (h : s.Nonempty) : ∃ z, IsFirst π s z :=
  s.exists_min_image (fun z => Fintype.equivFin I (π z)) h

theorem IsFirst.unique (h : IsFirst π s z) (h' : IsFirst π s z') : z = z' :=
  π.injective ((Fintype.equivFin I).injective (le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)))

theorem IsFirst.subset (h : IsFirst π s z) (sub : s' ⊆ s) (mem : z ∈ s') : IsFirst π s' z := ⟨mem, fun _ hz => h.2 _ (sub hz)⟩

/-- By symmetry, all the points of `s` are equally likely to come first. -/
theorem pr_isFirst_le (mem : z ∈ s) : (unif (Equiv.Perm I)).pr (IsFirst · s z) ≤ 1 / s.card := by
  have symm (z') (mem' : z' ∈ s) : (unif (Equiv.Perm I)).pr (IsFirst · s z) ≤ (unif (Equiv.Perm I)).pr (IsFirst · s z') := by
    rw [← pr_unif_comp (law_mul_right (Equiv.swap z z')) (IsFirst · s z')]
    refine Law.pr_mono _ fun π h => ⟨mem', fun x hx => ?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact h.2 _ (by rw [Equiv.swap_apply_def]; split_ifs <;> assumption)
  rw [le_div_iff₀ (by exact_mod_cast card_pos.2 ⟨z, mem⟩), mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum symm).trans ?_
  rw [← Law.ex_card_filter]
  refine Law.ex_le_const _ fun π => ?_
  have : (s.filter (IsFirst π s ·)).card ≤ 1 := card_le_one.2 fun x hx y hy => (mem_filter.1 hx).2.unique (mem_filter.1 hy).2
  exact_mod_cast this

end Partition

open Partition in
/-- **Lemma 8.16.** A space of at most `2ⁿ` points has a random partition into pieces of diameter at most `τ` that separates two
points with probability `O(n / τ)` times their distance. A piece is named by its centre. -/
theorem exists_partition [Fintype I] (d : PseudoMetric I ℝ) {n : ℕ} (card : Fintype.card I ≤ 2 ^ n)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ pieces : Law (I → I), (∀ c ∈ pieces.support, ∀ x y, (c x = c y → d x y ≤ τ) ∧ (d x y = 0 → c x = c y)) ∧
      ∀ x y, (pieces.pr fun c => c x ≠ c y) ≤ (n + 1) * (d x y / (τ / 2) + ε) := by
  obtain ⟨radius, bounds, between⟩ := exists_threshold 0 (half_pos hτ) hε
  have near (z x y : I) : |d z x - d z y| ≤ d x y :=
    abs_le.2 ⟨by linarith [d.triangle z x y], by linarith [d.triangle z y x, d.symm x y]⟩
  let ball (r : ℝ) (x : I) := univ.filter (d · x ≤ r)
  have self {r} (hr : r ∈ radius.support) (x) : x ∈ ball r x := by simpa [ball] using (bounds r hr).1
  have found (r π x) : ∃ z, r ∈ radius.support → IsFirst π (ball r x) z := by
    by_cases hr : r ∈ radius.support
    exacts [(exists_isFirst π ⟨x, self hr x⟩).imp fun _ h _ => h, ⟨x, fun h => (hr h).elim⟩]
  choose centre first using found
  refine ⟨radius.bind fun r => (unif _).map (centre r), fun c hc x y => ?_, fun x y => ?_⟩
  · obtain ⟨r, hr, hc⟩ := Law.mem_support_bind.1 hc
    obtain ⟨π, -, rfl⟩ := Law.mem_support_map.1 hc
    refine ⟨fun same => ?_, fun zero => (first r π x hr).unique ?_⟩
    · have hx := (mem_filter.1 (first r π x hr).1).2
      have hy := (mem_filter.1 (first r π y hr).1).2
      rw [same, d.symm] at hx
      linarith [d.triangle x (centre r π y) y, (bounds r hr).2]
    · have (z : I) : d z x = d z y := sub_eq_zero.1 (abs_nonpos_iff.1 (zero ▸ near z x y))
      simpa only [ball, this] using first r π y hr
  let key (z : I) := min (d z x) (d z y)
  let closer (z : I) := univ.filter (key · ≤ key z)
  -- The pair is cut by the first point that reaches either of its members, if that point does not reach both.
  have culprit {r} (hr : r ∈ radius.support) (π) (cut : centre r π x ≠ centre r π y) :
      ∃ z, ¬(d z x ≤ r ↔ d z y ≤ r) ∧ IsFirst π (closer z) z := by
    obtain ⟨z, hz⟩ := exists_isFirst π (s := ball r x ∪ ball r y) ⟨x, mem_union_left _ (self hr x)⟩
    have mem (z) : z ∈ ball r x ∪ ball r y ↔ key z ≤ r := by simp [ball, key]
    have reaches := (mem z).1 hz.1
    refine ⟨z, fun both => cut ?_, hz.subset (fun z' h => (mem z').2 ((mem_filter.1 h).2.trans reaches)) (by simp [closer])⟩
    have hx : d z x ≤ r := (min_le_iff.1 reaches).elim id both.2
    exact ((first r π x hr).unique (hz.subset subset_union_left (by simpa [ball] using hx))).trans
      ((hz.subset subset_union_right (by simpa [ball] using both.1 hx)).unique (first r π y hr))
  have nonneg : 0 ≤ d x y / (τ / 2) + ε := by have := d.nonneg x y; positivity
  calc ((radius.prod (unif (Equiv.Perm I))).pr fun w => centre w.1 w.2 x ≠ centre w.1 w.2 y)
      ≤ (radius.prod (unif (Equiv.Perm I))).pr fun w => ∃ z, ¬(d z x ≤ w.1 ↔ d z y ≤ w.1) ∧ IsFirst w.2 (closer z) z :=
        Law.pr_mono_support _ fun w hw => culprit (Law.mem_support_prod.1 hw).1 w.2
    _ ≤ ∑ z, (d x y / (τ / 2) + ε) * (1 / (closer z).card) := by
        refine (Law.pr_exists_le _ _).trans (sum_le_sum fun z _ => ?_)
        rw [Law.pr_prod_and _ _ (fun r => ¬(d z x ≤ r ↔ d z y ≤ r)) (IsFirst · (closer z) z)]
        exact mul_le_mul ((between _ _).trans (add_le_add (div_le_div_of_nonneg_right (near z x y)
          (half_pos hτ).le) le_rfl)) (pr_isFirst_le (by simp [closer])) (Law.pr_nonneg _ _) nonneg
    _ ≤ _ := by
        rw [← mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (sum_inv_rank_le key card) nonneg

end SemiHonest
