import ConcreteGap.Protocol.Excluded
import ConcreteGap.Protocol.UniformBits
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.McDiarmid

/-!
# Few rows are excluded

In a uniform conversation each row is excluded with a small probability, and one visit excludes only a few rows. So by
McDiarmid's inequality, the excluded rows contain little more than their share of any fixed set of bits.
-/

namespace ConcreteGap.Layout
open Complexity Finset

variable (L : Layout)

/-- A bound on the probability that a row is excluded in stage `j`: the paper's `δ`. -/
def excludedShare (j : ℕ) : ℚ :=
  L.hullSize (L.word j) j / 2 ^ L.a +
    ∑ k ∈ range j, if L.word k = L.word j then 0
      else 1 / 2 ^ (L.a + (L.label k).length + 2 * meet (L.word j) (L.word k))

/-- A positive bound on the number of rows that one visit of stage `k` excludes for stage `j`. -/
def spoils (j k : ℕ) : ℕ :=
  max 1 (if j ≤ k then 0 else if L.word k = L.word j then 2 ^ L.depth j * L.hullSize (L.word j) j
    else 2 ^ (L.depth k - meet (L.word j) (L.word k)))

variable {L} {j k β n : ℕ}

theorem Valid.div_lt_buckets (valid : L.Valid) (hj : j < L.K) {ρ : ℕ} (hρ : ρ < L.columns) :
    ρ / 2 ^ L.depth j < L.buckets j := Nat.div_lt_div_of_lt_of_dvd (valid.dvd_columns j hj) hρ

/-- A uniform visit reaches a given run of columns in a given tile only if all the relevant bits are right. -/
theorem pr_reaches_run_le (hn : n ≤ L.depth k) (x : Point L.a) (run : ℕ) :
    (unif (Fin (L.talkLength k) → F2)).pr
        (fun v => L.Reaches k (pad v) n ∧ L.tile (pad v) = x ∧ L.descend k β (pad v) n = run) ≤
      1 / 2 ^ (L.a + (L.label k).length + 2 * n) := by
  refine (pr_le_of_determines (S := Ico L.a (2 * L.a + (L.label k).length + 2 * n))
    (E := fun v => L.Reaches k v n ∧ L.tile v = x ∧ L.descend k β v n = run)
    (fun i hi => by rw [mem_Ico] at hi; rw [talkLength]; omega) ?_).trans_eq (by rw [Nat.card_Ico]; congr 2; omega)
  rintro v w ⟨rv, tv, dv⟩ ⟨rw, tw, dw⟩ i hi
  obtain ⟨low, high⟩ := mem_Ico.1 hi
  have turns (l) (hl : l < n) (X) : L.turn k v X l = L.turn k w X l := by
    have same (l) (hl : l ≤ n) : L.descend k β v l = L.descend k β w l := by
      simp only [← descend_div_of_le hl, dv, dw]
    have step := same (l + 1) hl
    simp only [descend, same l hl.le, Nat.add_right_inj] at step
    have := ZMod.val_injective 2 step
    cases X
    exacts [this, (rv.2 l hl).symm.trans (this.trans (rw.2 l hl))]
  rcases lt_or_ge i (2 * L.a) with first | later
  · simpa only [tile, Nat.add_sub_cancel' low] using congrFun (tv.trans tw.symm) ⟨i - L.a, by omega⟩
  rcases lt_or_ge i (2 * L.a + (L.label k).length) with second | third
  · simpa only [reported, Nat.add_sub_cancel' later] using (rv.1 (i - 2 * L.a) (by omega)).trans (rw.1 _ (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le third
  rcases Nat.mod_two_eq_zero_or_one d with parity | parity
  · convert turns (d / 2) (by omega) alice using 1 <;> exact congrArg _ (by simp; omega)
  · convert turns (d / 2) (by omega) bob using 1 <;> exact congrArg _ (by simp; omega)

theorem pr_said (hj : j < L.K) (hβ : β < L.buckets j) (E : Talk → Prop) :
    (unif L.Messages).pr (fun m => E (L.said m j β)) = (unif (Fin (L.talkLength j) → F2)).pr fun v => E (pad v) := by
  simp only [said_eq _ hj hβ]
  exact pr_unif_comp (law_apply (K := fun v : L.visits => Fin (L.talkLength v.1.1) → F2) ⟨(j, β), _⟩) fun v => E (pad v)

/-- By symmetry under translations, all tiles are equally likely to lie in the hull. -/
theorem pr_mem_spanned_le (hj : j < L.K) (hβ : β < L.buckets j) (x : Point L.a) :
    (unif L.Messages).pr (fun m => x ∈ L.spanned (L.said m) (L.word j) β j) ≤ L.hullSize (L.word j) j / 2 ^ L.a := by
  classical
  have same (x') : (unif L.Messages).pr (fun m => x' ∈ L.spanned (L.said m) (L.word j) β j) =
      (unif L.Messages).pr fun m => x ∈ L.spanned (L.said m) (L.word j) β j := by
    let shift : L.Messages := fun _ i => pad (x' - x) (i - L.a)
    have moved (m : L.Messages) (k) (hk : k ≤ j) :
        L.spanned (L.said (m + shift)) (L.word j) β k = (L.spanned (L.said m) (L.word j) β k).map (· + (x' - x)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [spanned, spanned, ih (by omega)]
        split_ifs with word
        swap; rfl
        have hβ' : β < L.buckets k := by rwa [buckets, depth, word]
        rw [map_joinHull fun _ _ _ => by linear_combination -ZModModule.add_self (x' - x), said_eq _ (by omega) hβ',
          said_eq _ (by omega) hβ']
        refine congrArg _ (funext fun i => ?_)
        have inside : L.a + i < L.talkLength k := by rw [talkLength]; omega
        simp [tile, pad_of_lt _ inside, shift]
    rw [← pr_unif_equiv (Equiv.addRight shift)]
    exact Law.pr_congr _ fun m => by simp [moved m j le_rfl, ← eq_sub_iff_add_eq]
  have total := Law.ex_card_filter (unif L.Messages) univ fun x m => x ∈ L.spanned (L.said m) (L.word j) β j
  rw [sum_congr rfl fun x' _ => same x'] at total
  rw [le_div_iff₀ (by positivity)]
  refine le_of_eq_of_le (.trans (by simp [mul_comm]) total.symm) (Law.ex_le_const _ fun m => ?_)
  rw [← L.length_spanned (L.said m) _ β]
  exact_mod_cast (card_le_card fun x hx => List.mem_toFinset.2 (mem_filter.1 hx).2).trans (List.toFinset_card_le _)

/-- A given row is rarely excluded. -/
theorem Valid.pr_excluded_le (valid : L.Valid) (hj : j < L.K) {ρ : ℕ} (hρ : ρ < L.columns) (x : Point L.a) :
    (unif L.Messages).pr (fun m => L.Excluded (L.said m) j ρ x) ≤ L.excludedShare j := by
  rw [excludedShare]
  push_cast
  refine (Law.pr_or_le _ _ _).trans (add_le_add (pr_mem_spanned_le hj (valid.div_lt_buckets hj hρ) x) ?_)
  simp only [← mem_range (n := j)]
  refine (Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun k hk => ?_)
  have hk := (mem_range.1 hk).trans hj
  split_ifs with same
  · simp [same]
  · refine (Law.pr_mono _ fun m h => h.2).trans ?_
    rw [pr_said hk (valid.div_lt_buckets hk hρ) fun v => L.Blocks k v (L.word j) ρ x]
    push_cast
    exact pr_reaches_run_le (meet_le_depth _ _) x _

open Classical in
/-- Changing one visit excludes only a few more rows. -/
theorem exists_newly_excluded {c c' : Conversation} (same : ∀ k' β', (k', β') ≠ (k, β) → c' k' β' = c k' β') :
    ∃ rows : Finset (ℕ × Point L.a), #rows ≤ L.spoils j k ∧
      ∀ ρ x, L.Excluded c' j ρ x → L.Excluded c j ρ x ∨ (ρ, x) ∈ rows := by
  let run (e i : ℕ) : Finset ℕ := (range (2 ^ e)).image (2 ^ e * i + ·)
  have card_run (e i) : #(run e i) ≤ 2 ^ e := card_image_le.trans (card_range _).le
  have mem_run (e ρ) : ρ ∈ run e (ρ / 2 ^ e) :=
    mem_image.2 ⟨ρ % 2 ^ e, mem_range.2 (Nat.mod_lt _ (Nat.two_pow_pos e)), Nat.div_add_mod _ _⟩
  let n := meet (L.word j) (L.word k)
  refine ⟨if j ≤ k then ∅ else if L.word k = L.word j then run (L.depth j) β ×ˢ (L.spanned c' (L.word j) β j).toFinset
    else run (L.depth k - n) (L.descend k β (c' k β) n) ×ˢ {L.tile (c' k β)}, le_max_of_le_right ?_, ?_⟩
  · split_ifs
    · rfl
    · rw [card_product, ← L.length_spanned c' _ β]
      exact Nat.mul_le_mul (card_run _ _) (List.toFinset_card_le _)
    · rw [card_product, card_singleton, mul_one]
      exact card_run _ _
  rintro ρ x (spanned | ⟨k', hk', other, blocks⟩)
  · by_cases touched : k < j ∧ L.word k = L.word j ∧ ρ / 2 ^ L.depth j = β
    · obtain ⟨hk, word, rfl⟩ := touched
      rw [ite_eq_right (not_le.2 hk), ite_eq_left word]
      exact .inr (mem_product.2 ⟨mem_run _ _, List.mem_toFinset.2 spanned⟩)
    · rw [spanned_congr (c' := c) fun k' hk' word => same _ _ (by grind)] at spanned
      exact .inl (.inl spanned)
  · by_cases touched : (k', ρ / 2 ^ L.depth k') = (k, β)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj touched
      rw [ite_eq_right (not_le.2 hk'), ite_eq_right other]
      exact .inr (mem_product.2 ⟨blocks.2.2 ▸ mem_run _ _, mem_singleton.2 blocks.2.1.symm⟩)
    · exact .inl (.inr ⟨k', hk', other, same _ _ touched ▸ blocks⟩)

theorem sum_visits (f : ℕ → ℝ) : ∑ v : L.visits, f v.1.1 = ∑ k ∈ range L.K, L.buckets k * f k := by
  rw [sum_coe_sort L.visits fun v => f v.1, visits, sum_filter, sum_product]
  refine sum_congr rfl fun k _ => ?_
  have : L.buckets k ≤ L.columns := Nat.div_le_self _ _
  have : {β ∈ range L.columns | β < L.buckets k} = range (L.buckets k) := by ext; simp; omega
  dsimp only
  rw [← sum_filter, this, sum_const, card_range, nsmul_eq_mul]

open Classical in
/-- **The excluded rows contain little more than their share of any set `J` of bits.** Each row has the places `X`. -/
theorem Valid.pr_many_excluded (valid : L.Valid) (hj : j < L.K) (pos : 0 < L.columns) {X : Type} [Fintype X] [Nonempty X]
    (J : Finset ((Fin L.columns × Point L.a) × X)) {Δ : ℝ} (nonneg : 0 ≤ Δ)
    (large : 19 * ∑ k ∈ range L.K, L.buckets k * (L.spoils j k * Fintype.card X : ℝ) ^ 2 ≤ Δ ^ 2) :
    (unif L.Messages).pr (fun m => L.excludedShare j * #J + Δ < #{i ∈ J | L.Excluded (L.said m) j i.1.1 i.1.2}) ≤
      1 / 2 ^ 54 := by
  let count (m : L.Messages) : ℝ := #{i ∈ J | L.Excluded (L.said m) j i.1.1 i.1.2}
  have mean : (unif _).ex count ≤ L.excludedShare j * #J := by
    rw [Law.ex_card_filter, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => valid.pr_excluded_le hj i.1.1.2 _
  have change (v : L.visits) (m m' : L.Messages) (same : ∀ w ≠ v, m' w = m w) :
      count m' - count m ≤ L.spoils j v.1.1 * Fintype.card X := by
    obtain ⟨rows, few, covers⟩ := exists_newly_excluded (L := L) (j := j) (k := v.1.1) (β := v.1.2) (c := L.said m)
      (c' := L.said m') fun k β ne => by
        simp only [said, continued]
        split_ifs with h
        · rw [same _ fun e => ne (congrArg Subtype.val e)]
        · rfl
    have new : #{i ∈ J | (i.1.1.1, i.1.2) ∈ rows} ≤ #(rows ×ˢ (univ : Finset X)) :=
      card_le_card_of_injOn (fun i => ((i.1.1.1, i.1.2), i.2)) (fun i hi => by simp_all)
        fun i _ i' _ h => by simpa [Prod.ext_iff, Fin.ext_iff] using h
    rw [card_product, card_univ] at new
    rw [sub_le_iff_le_add']
    dsimp only [count]
    norm_cast
    refine ((card_le_card ?_).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left (new.trans (Nat.mul_le_mul_right _ few)) _)
    intro i hi
    simp only [mem_union, mem_filter] at hi ⊢
    exact (covers _ _ hi.2).imp (⟨hi.1, ·⟩) (⟨hi.1, ·⟩)
  have tail := Law.mcdiarmid_upper (μ := fun _ => unif _) (f := count) (t := Δ)
    (c := fun v => L.spoils j v.1.1 * Fintype.card X) (fun v m a => abs_sub_le_iff.2
      ⟨change v _ _ fun w hw => Function.update_of_ne hw _ _,
        change v _ _ fun w hw => (Function.update_of_ne hw _ _).symm⟩) nonneg
  have positive : 0 < ∑ v : L.visits, (L.spoils j v.1.1 * Fintype.card X : ℝ) ^ 2 :=
    sum_pos (fun v _ => by
      have : 0 < L.spoils j v.1.1 := lt_max_of_lt_left one_pos
      have : 0 < Fintype.card X := Fintype.card_pos
      positivity) ⟨⟨_, mem_visits.2 ⟨hj, valid.div_lt_buckets hj pos⟩⟩, mem_univ _⟩
  rw [← sum_visits fun k => (L.spoils j k * Fintype.card X : ℝ) ^ 2] at large
  rw [← unif_pi] at tail
  refine ((Law.pr_mono _ fun m many => by linarith [show _ < count m from many]).trans tail).trans ?_
  calc Real.exp _ ≤ Real.exp (-38) := Real.exp_le_exp.2 (by rw [neg_le_neg_iff, le_div_iff₀ positive]; linarith)
    _ ≤ 1 / 2 ^ 54 := by numerical

end ConcreteGap.Layout
