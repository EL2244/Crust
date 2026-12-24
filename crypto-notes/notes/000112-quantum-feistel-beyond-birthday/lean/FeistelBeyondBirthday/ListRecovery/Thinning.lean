import FeistelBeyondBirthday.ListRecovery.Pieces
import FeistelBeyondBirthday.ListRecovery.Deletion
import FeistelBeyondBirthday.ListRecovery.Multicollision

/-! # Two ways of passing to a large subset

Dyadic pigeonholing gives a subset that uses the entries it reads about equally often. Random sampling then shortens the lists at
chosen rounds by a factor `K`, and leaves the subset as spread out as before at all other rounds. These are Steps 1 and 2 in the proof
of Lemma 11.1. -/

noncomputable section
namespace FeistelBeyondBirthday.ListRecovery
open Finset

variable {V G : Type}

/-- By the pigeonhole principle, a large subset has a single colour. -/
theorem exists_large_class {C : Type} [Fintype C] [Nonempty C] (T : Finset V) (colour : V → C) :
    ∃ T' ⊆ T, #T ≤ Fintype.card C * #T' ∧ ∀ x ∈ T', ∀ x' ∈ T', colour x = colour x' := by
  classical
  obtain ⟨j, -, large⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := T) (f := colour) (b := (#T / Fintype.card C : ℚ))
    (fun _ _ => mem_univ _) univ_nonempty (by simp [mul_div_cancel₀])
  rw [div_le_iff₀' (by positivity)] at large
  exact ⟨{x ∈ T | colour x = j}, filter_subset _ _, mod_cast large,
    fun x hx x' hx' => (mem_filter.1 hx).2.trans (mem_filter.1 hx').2.symm⟩

/-- Each member of `T` has at most `n` random counts. In some outcome, half of the members have no count above `2 n` times its mean. -/
theorem exists_half_near_mean {Ω ι : Type} [Fintype ι] {n : ℕ} (hn : Fintype.card ι ≤ n) (μ : Law Ω) (T : Finset V)
    (count : V → Ω → ι → ℕ) :
    ∃ ω, ∃ T' ⊆ T, #T ≤ 2 * #T' ∧ ∀ x ∈ T', ∀ i, count x ω i ≤ 2 * n * μ.ex fun ω => count x ω i := by
  classical
  let high (x ω) := ∃ i, (2 * n * μ.ex fun ω => count x ω i) < count x ω i
  have rare (x) : μ.pr (high x) ≤ 1 / 2 := by
    refine (μ.pr_exists_le_card_mul_const (p := 1 / (2 * n)) fun i => ?_).trans ?_
    · have : (0 : ℝ) < n := Nat.cast_pos.2 ((Fintype.card_pos_iff.2 ⟨i⟩).trans_le hn)
      exact markov μ (fun _ => Nat.cast_nonneg _) (mul_nonneg (by positivity) (μ.ex_nonneg _ fun _ => Nat.cast_nonneg _))
        (by positivity) (le_of_eq (by field_simp))
    · rw [mul_one_div]
      exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith [(Nat.cast_le (α := ℝ)).2 hn])
  obtain ⟨ω, hω⟩ := μ.exists_le_ex fun ω => #{x ∈ T | high x ω}
  have few := (hω.trans_eq (μ.ex_card_filter T high)).trans (sum_le_sum fun x _ => rare x)
  rw [sum_const, nsmul_eq_mul] at few
  refine ⟨ω, {x ∈ T | ¬high x ω}, filter_subset _ _, ?_, fun x hx i => not_lt.1 fun h => (mem_filter.1 hx).2 ⟨i, h⟩⟩
  have := card_filter_add_card_filter_not (s := T) (high · ω)
  have : 2 * #{x ∈ T | high x ω} ≤ #T := (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith)
  omega

variable [Fintype V] [DecidableEq G] {z : V → ℕ → G} {r Ξ : ℕ}

/-- **Dyadic pigeonholing.** In a large subset, no entry is read much more often than the average entry that is read at all. -/
theorem exists_regular_subset (z : V → ℕ → G) (r : ℕ) [NeZero Ξ] (hΞ : Fintype.card V < 2 ^ Ξ) (T : Finset V) :
    ∃ T' ⊆ T, #T ≤ Ξ ^ r * #T' ∧ ∀ h < r, ∀ y, #{x ∈ T' | z x h = y} * #(T'.image (z · h)) ≤ 2 * #T := by
  obtain ⟨T', sub, large, same⟩ := exists_large_class T fun x (h : Fin r) =>
    (⟨Nat.log 2 #{x' ∈ T | z x' h = z x h}, Nat.log_lt_of_lt_pow' (NeZero.ne Ξ) ((card_le_univ _).trans_lt hΞ)⟩ : Fin Ξ)
  refine ⟨T', sub, by simpa using large, fun h hr y => ?_⟩
  obtain empty | ⟨x, reads⟩ := eq_empty_or_nonempty {x ∈ T' | z x h = y}
  · simp [empty]
  obtain ⟨hx, rfl⟩ := mem_filter.1 reads
  have close : ∀ y ∈ T'.image (z · h), #{x' ∈ T' | z x' h = z x h} ≤ 2 * #{x' ∈ T | z x' h = y} := fun y hy => by
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hy
    have logs := congrArg Fin.val (congrFun (same x hx x' hx') ⟨h, hr⟩)
    have upper := Nat.lt_pow_succ_log_self one_lt_two #{a ∈ T | z a h = z x h}
    have lower := Nat.pow_log_le_self 2 (card_pos.2 ⟨x', (mem_filter (p := (z · h = z x' h))).2 ⟨sub hx', rfl⟩⟩).ne'
    have := card_le_card (filter_subset_filter (z · h = z x h) sub)
    simp only at logs
    rw [logs, Nat.pow_succ] at upper
    omega
  rw [card_eq_sum_card_image (z · h) T, mul_sum, mul_comm]
  exact (card_nsmul_le_sum _ _ _ close).trans (sum_le_sum_of_subset (image_subset_image sub))

variable [Fintype G] {K : ℕ} [NeZero K] {U : Finset ℕ}

omit [Fintype V] in
/-- About one entry in `K` has the same colour as a given one. -/
theorem ex_same_colour_le (L : Finset G) (y : G) :
    ((unif (G → Fin K)).ex fun c => #{y' ∈ L | c y' = c y}) ≤ #L / K + 1 := by
  rw [Law.ex_card_filter]
  refine (sum_le_sum (g := fun y' => (1 / K : ℝ) + if y' = y then 1 else 0) fun y' _ => ?_).trans ?_
  · split_ifs with h
    · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (by positivity))
    · simpa using pr_same_colour_le (K := K) h
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div, sum_ite_eq']
    split_ifs <;> simp

/-- Colour the entries of the rounds in `U`. Of the plaintexts that collide with `x` in another round, about one in `K ^ #U` has all the
colours of `x`, because few of them collide with `x` a second time. -/
theorem ex_same_colours_le (few : FewShareTwo z r Ξ) (hU : U ⊆ range r) {h : ℕ} (hr : h < r) (other : h ∉ U) (T : Finset V) (x : V) :
    ((unif (U → G → Fin K)).ex fun c => #{x' ∈ {x' ∈ T | z x' h = z x h} | ∀ v : U, c v (z x' v) = c v (z x v)}) ≤
      #{x' ∈ T | z x' h = z x h} / K ^ #U + r * Ξ := by
  rw [Law.ex_card_filter]
  refine (sum_le_sum (g := fun x' => (1 / K ^ #U : ℝ) + ∑ v ∈ U, if z x' v = z x v then 1 else 0) fun x' _ => ?_).trans ?_
  · rw [sum_boole]
    obtain never | again := eq_empty_or_nonempty {v ∈ U | z x' v = z x v}
    · rw [unif_pi, Law.pr_pi_forall _ fun (v : U) (c : G → Fin K) => c (z x' v) = c (z x v)]
      exact (prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun (v : U) _ =>
        pr_same_colour_le (filter_eq_empty_iff.1 never v.2)).trans (by simp)
    · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_of_le (by positivity) (Nat.one_le_cast.2 (card_pos.2 again)))
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div, sum_comm]
    refine add_le_add le_rfl ((sum_le_sum (g := fun _ => (Ξ : ℝ)) fun v hv => ?_).trans ?_)
    · rw [sum_boole, filter_filter]
      exact Nat.cast_le.2 ((card_le_card (filter_subset_filter _ (subset_univ T))).trans
        (few h hr v (mem_range.1 (hU hv)) (fun e => other (e ▸ hv)) _ _))
    · rw [sum_const, nsmul_eq_mul]; gcongr
      simpa using card_le_card hU

/-- **Sampling.** Keep one of `K` colours in each round of `U`. The lists there get `K` times shorter, while in every other round the
readers of an entry are thinned as much as the whole set is. -/
theorem exists_thinned_subset (few : FewShareTwo z r Ξ) (hU : U ⊆ range r) (K : ℕ) [NeZero K] (T : Finset V) :
    ∃ T' ⊆ T, #T ≤ 2 * (K ^ #U * #T') ∧
      (∀ v ∈ U, #(T'.image (z · v)) ≤ (4 * r * (#(T.image (z · v)) / K + 1) : ℝ)) ∧
      ∀ h < r, h ∉ U → ∀ y, #{x ∈ T' | z x h = y} ≤ (4 * r * (#{x ∈ T | z x h = y} / K ^ #U + r * Ξ) : ℝ) := by
  have counts : Fintype.card (U ⊕ Fin r) ≤ 2 * r := by simpa [two_mul] using card_le_card hU
  obtain ⟨c, T₁, sub₁, half, near⟩ := exists_half_near_mean counts (unif (U → G → Fin K)) T fun x c => Sum.elim
    (fun v => #{y ∈ T.image (z · v) | c v y = c v (z x v)})
    fun h => #{x' ∈ {x' ∈ T | z x' h = z x h} | ∀ v : U, c v (z x' v) = c v (z x v)}
  rw [show (2 * (2 * r : ℕ) : ℝ) = 4 * r by push_cast; ring] at near
  obtain ⟨T', sub, large, same⟩ := exists_large_class T₁ fun x (v : U) => c v (z x v)
  refine ⟨T', sub.trans sub₁, half.trans (by simpa using large), fun v hv => ?_, fun h hr other y => ?_⟩
  · obtain rfl | ⟨x, hx⟩ := T'.eq_empty_or_nonempty
    · rw [image_empty, card_empty, Nat.cast_zero]; generalize #(T.image (z · v)) = n; positivity
    refine le_trans (Nat.cast_le.2 (card_le_card (image_subset_iff.2 fun x' hx' => ?_)))
      ((near x (sub hx) (.inl ⟨v, hv⟩)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · exact mem_filter.2 ⟨mem_image_of_mem _ (sub₁ (sub hx')), congrFun (same x' hx' x hx) ⟨v, hv⟩⟩
    · exact (ex_unif_comp (law_apply (K := fun _ : U => G → Fin K) ⟨v, hv⟩) _).trans_le (ex_same_colour_le _ (z x v))
  · obtain empty | ⟨x, reads⟩ := eq_empty_or_nonempty {x ∈ T' | z x h = y}
    · rw [empty, card_empty, Nat.cast_zero]; generalize #{x ∈ T | z x h = y} = n; positivity
    obtain ⟨hx, rfl⟩ := mem_filter.1 reads
    refine le_trans (Nat.cast_le.2 (card_le_card fun x' hx' => ?_)) ((near x (sub hx) (.inr ⟨h, hr⟩)).trans
      (mul_le_mul_of_nonneg_left (ex_same_colours_le few hU hr other T x) (by positivity)))
    obtain ⟨hx', collide⟩ := mem_filter.1 hx'
    exact mem_filter.2 ⟨mem_filter.2 ⟨sub₁ (sub hx'), collide⟩, congrFun (same x' hx' x hx)⟩

end FeistelBeyondBirthday.ListRecovery
