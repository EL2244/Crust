import PolynomialFactoring.Rank.Sizes

/-!
# Rank (Lemma 10.4 and Definition 10.5)

Every type has about `n ^ k` elements for an integer `k`, its rank. Rank behaves like dimension in a vector space.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B C D : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] [Coding Ω D] (M : Coloring Ω)

/-- The rank of `a` over `b`. -/
def rk (a : A) (b : B) : ℕ := ⌊M.dim a b + 1 / 2⌋₊

/-- The rank of `a` over nothing. -/
def rank (a : A) : ℕ := M.rk a ()

variable {M} in
theorem Determines.rk_eq_zero {a : A} {b : B} (h : M.Determines b a) : M.rk a b = 0 := by
  rw [rk, h.dim_eq_zero]
  exact Nat.floor_eq_zero.2 (by norm_num)

theorem rank_unit : M.rank () = 0 := (Determines.unit M () ()).rk_eq_zero

theorem rk_near [M.Short 30 A] [M.Short 30 B] (a : A) (b : B) :
    M.rk a b ≤ M.dim a b + 1 / 2000000 ∧ M.dim a b ≤ M.rk a b + 1 / 2000000 := by
  obtain ⟨k, h⟩ := M.exists_nat_near_dim a b
  rwa [show M.rk a b = k from
    (Nat.floor_eq_iff (by linarith [M.dim_nonneg a b])).2 ⟨by linarith [h.1], by linarith [h.2]⟩]

variable {M} in
theorem invariant_dim [M.Short 30 A] [M.Short 30 B] : M.Invariant () fun p : A × B => M.dim p.1 p.2 := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  simp only [dim_eq]
  invariant

private theorem le_of_lt_add_one {j k : ℕ} (h : (j : ℝ) < k + 1) : j ≤ k := Nat.le_of_lt_succ (by exact_mod_cast h)

variable [M.Short 50 A] [M.Short 50 B] [M.Short 50 C] [M.Short 50 D]

/-! ## Rank as a dimension -/

/-- Equation (10.2). -/
theorem rk_add_rank (a : A) (b : B) : M.rk a b + M.rank b = M.rank (a, b) := by
  have := M.dim_add_dim a b
  have h₁ := M.rk_near a b
  have h₂ := M.rk_near b ()
  have h₃ := M.rk_near (a, b) ()
  unfold rank
  apply le_antisymm <;> apply le_of_lt_add_one <;> push_cast <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem rk_point_le (a : Ω) (b : B) : M.rk a b ≤ 1 := by
  have le : size Ω ^ M.dim a b ≤ size Ω ^ (1 : ℝ) := by
    rw [Real.rpow_one, ← card_tp_eq]
    exact Nat.cast_le.2 (card_le_univ _)
  rw [Real.rpow_le_rpow_left_iff M.one_lt_size] at le
  exact le_of_lt_add_one (by push_cast; linarith [(M.rk_near a b).1])

theorem rk_tuple_le {l : ℕ} [M.Short 50 (Fin l → Ω)] (u : Fin l → Ω) (b : B) : M.rk u b ≤ l := by
  have le : size Ω ^ M.dim u b ≤ size Ω ^ (l : ℝ) := by
    rw [Real.rpow_natCast, ← card_tp_eq]
    exact (Nat.cast_le.2 (card_le_univ _)).trans (by simp [size])
  rw [Real.rpow_le_rpow_left_iff M.one_lt_size] at le
  exact le_of_lt_add_one (by linarith [(M.rk_near u b).1])

/-- Every type has an element that is generic over any further parameter. -/
theorem exists_generic (a : A) (b : B) (c : C) : ∃ a', M.Same (a, b) (a', b) ∧ M.rk a' (b, c) = M.rk a b := by
  obtain ⟨a', same, large⟩ := M.exists_dim_le a b (b, c)
  have small : M.dim a' (b, c) ≤ M.dim a' b := Determines.dim_le (by determined) a'
  have equal : M.dim a b = M.dim a' b := (invariant_dim.eq_of_same same :)
  have h := M.rk_near a b
  have h' := M.rk_near a' (b, c)
  refine ⟨a', same, ?_⟩
  apply le_antisymm <;> apply le_of_lt_add_one <;> linarith [h.1, h.2, h'.1, h'.2, M.len_mul_pointLoss_le A]

variable {M} {a a' : A} {b b' : B} {c : C} {d : D} {k : ℕ} {S : Finset A}

theorem Determines.rank_le (h : M.Determines b a) : M.rank a ≤ M.rank b :=
  Nat.floor_le_floor (by linarith [h.dim_add, M.dim_nonneg b a])

/-- Rank does not grow with the parameter. -/
theorem Determines.rk_le (h : M.Determines b c) (a : A) : M.rk a b ≤ M.rk a c :=
  Nat.floor_le_floor (by linarith [h.dim_le a])

/-- Equation (10.4), the bound on the dimension of an intersection. -/
theorem rank_join_add_rank_meet_le (join : M.Determines (a, b) d) (left : M.Determines a c) (right : M.Determines b c) :
    M.rank d + M.rank c ≤ M.rank a + M.rank b := by
  have whole := join.dim_add
  have part := left.dim_add
  rw [← M.dim_add_dim a b] at whole
  unfold rank
  apply le_of_lt_add_one
  push_cast
  linarith [right.dim_le a, M.dim_nonneg (a, b) d, (M.rk_near a ()).2, (M.rk_near b ()).2, (M.rk_near c ()).1,
    (M.rk_near d ()).1]

theorem Same.rk_eq (same : M.Same (a, b) (a', b')) : M.rk a b = M.rk a' b' := by
  rw [rk, rk, show M.dim a b = M.dim a' b' from (invariant_dim.eq_of_same same :)]

theorem Same.rank_eq (same : M.Same a a') : M.rank a = M.rank a' := Same.rk_eq (by rearrange same)

@[invariant] theorem invariant_rk : M.Invariant () fun p : A × B => M.rk p.1 p.2 :=
  fun _ _ same => Same.rk_eq (by rearrange same)

@[invariant] theorem invariant_rank : M.Invariant () fun a : A => M.rank a := fun _ _ same => same.rk_eq

/-! ## Rank and size -/

/-- An invariant function takes few values. -/
theorem Invariant.card_image_le {β : Type} [DecidableEq β] {f : A → β} (hf : M.Invariant b f) (S : Finset A) :
    #(S.image f) ≤ slack Ω := by
  obtain ⟨T, few, all⟩ := M.few_types A b
  have : S.image f ⊆ T.image f := image_subset_iff.2 fun a _ =>
    let ⟨t, ht, same⟩ := all a
    mem_image.2 ⟨t, ht, (hf same).symm⟩
  rw [pointSlack_pow] at few
  exact ((Nat.cast_le.2 ((card_le_card this).trans Finset.card_image_le)).trans few).trans
    (Real.rpow_le_rpow_of_exponent_le M.one_lt_size.le (by linarith [M.len_mul_pointLoss_le A]))

/-- There are about `n ^ k` objects of rank at most `k`, or fewer. -/
theorem card_le_of_rk_le (h : ∀ a ∈ S, M.rk a b ≤ k) : #S ≤ slack Ω * size Ω ^ k := by
  rw [slack, ← Real.rpow_natCast, ← Real.rpow_add M.size_pos]
  rcases S.eq_empty_or_nonempty with rfl | nonempty
  · simpa using (Real.rpow_pos_of_pos M.size_pos _).le
  obtain ⟨a, ha, large⟩ := M.exists_large_type b nonempty
  have : (M.rk a b : ℝ) ≤ k := Nat.cast_le.2 (h a ha)
  exact large.trans (Real.rpow_le_rpow_of_exponent_le M.one_lt_size.le
    (by linarith [M.len_mul_pointLoss_le A, (M.rk_near a b).2]))

/-- Few objects of a sort are definable. -/
theorem card_le_of_determines (h : ∀ a ∈ S, M.Determines b a) : #S ≤ slack Ω := by
  simpa using card_le_of_rk_le (k := 0) fun a ha => (h a ha).rk_eq_zero.le

variable (M b) in
theorem exists_lt_rk (h : slack Ω * size Ω ^ k < #S) : ∃ a ∈ S, k < M.rk a b := by
  by_contra! none
  exact (card_le_of_rk_le none).not_gt h

/-- An invariant set with an element of rank `k` has about `n ^ k` elements, or more. -/
theorem Invariant.pow_rk_le (hS : M.Invariant b (· ∈ S)) (ha : a ∈ S) : size Ω ^ M.rk a b ≤ slack Ω * #S := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card (hS.tp_subset ha))) M.slack_pos.le)
  rw [card_tp_eq, slack, ← Real.rpow_natCast, ← Real.rpow_add M.size_pos]
  exact Real.rpow_le_rpow_of_exponent_le M.one_lt_size.le (by linarith [(M.rk_near a b).1])

theorem Invariant.rk_le (hS : M.Invariant b (· ∈ S)) (ha : a ∈ S) (small : slack Ω * #S < size Ω ^ (k + 1)) :
    M.rk a b ≤ k :=
  Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ M.one_lt_size).1 ((hS.pow_rk_le ha).trans_lt small))

/-- Equation (10.3): a bound on an average holds at every generic element. -/
theorem Invariant.markov {F : A → ℝ} (hF : M.Invariant b F) (hS : M.Invariant b (· ∈ S)) (nonneg : ∀ a ∈ S, 0 ≤ F a)
    (ha : a ∈ S) : F a * size Ω ^ M.rk a b ≤ slack Ω * ∑ x ∈ S, F x := by
  have level : M.Invariant b (· ∈ S.filter (F · = F a)) := by invariant
  have sum : #{x ∈ S | F x = F a} * F a ≤ ∑ x ∈ S, F x := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun x (h : x ∈ S.filter (F · = F a)) => (mem_filter.1 h).2]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x h _ => nonneg x h
  calc _ ≤ F a * (slack Ω * #{x ∈ S | F x = F a}) :=
        mul_le_mul_of_nonneg_left (level.pow_rk_le (mem_filter.2 ⟨ha, rfl⟩)) (nonneg a ha)
    _ = slack Ω * (#{x ∈ S | F x = F a} * F a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sum M.slack_pos.le

attribute [irreducible] rk

end PolynomialFactoring.Coloring
