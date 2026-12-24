import Shared.Probability.Birthday

/-! # A uniform subset of a given size

The law is `unifOn (s.powersetCard k) h`. -/

noncomputable section

open Finset

variable {α ι : Type*}

/-- A law that lives on `s` and has equal masses there is uniform on `s`. -/
theorem Law.eq_unifOn_of_mass_eq {μ : Law α} {s : Finset α} (hs : s.Nonempty) (sub : μ.support ⊆ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, μ.mass a = μ.mass b) : μ = unifOn s hs := by
  have mass (a) (ha : a ∈ s) : μ.mass a = 1 / s.card := eq_one_div_of_mul_eq_one_right (by
    rw [← μ.sum_mass_of_subset sub, sum_congr rfl fun b hb => h b hb a ha, sum_const, nsmul_eq_mul])
  refine Law.ext' fun φ => ?_
  rw [μ.ex_eq_sum_of_subset sub, ex_unifOn, sum_div]
  exact sum_congr rfl fun a ha => by rw [mass a ha, one_div_mul_eq_div]

variable [DecidableEq α] {s t : Finset α} {k j : ℕ}

/-- The number of `k`-subsets of `s` that meet `t` in `j` points. -/
theorem Finset.card_powersetCard_filter_inter (sub : t ⊆ s) (le : j ≤ k) :
    ((s.powersetCard k).filter fun u => (u ∩ t).card = j).card = t.card.choose j * (s.card - t.card).choose (k - j) := by
  rw [← card_sdiff_of_subset sub, ← card_powersetCard, ← card_powersetCard, ← card_product]
  have parts {a b : Finset α} (ha : a ⊆ t) (hb : b ⊆ s \ t) : (a ∪ b) ∩ t = a ∧ (a ∪ b) \ t = b := by
    constructor <;> ext x <;> have := @ha x <;> have := @hb x <;> simp only [mem_inter, mem_union, mem_sdiff] at * <;> tauto
  refine card_bij' (fun u _ => (u ∩ t, u \ t)) (fun w _ => w.1 ∪ w.2) (fun u hu => ?_) (fun w hw => ?_)
    (fun u _ => ?_) fun w hw => ?_
  · simp only [mem_filter, mem_powersetCard, mem_product] at hu ⊢
    have := card_sdiff_add_card_inter u t
    exact ⟨⟨inter_subset_right, hu.2⟩, sdiff_subset_sdiff hu.1.1 subset_rfl, by omega⟩
  · simp only [mem_filter, mem_powersetCard, mem_product] at hw ⊢
    have count := card_sdiff_add_card_inter (w.1 ∪ w.2) t
    rw [(parts hw.1.1 hw.2.1).1] at count ⊢
    rw [(parts hw.1.1 hw.2.1).2] at count
    exact ⟨⟨union_subset (hw.1.1.trans sub) (hw.2.1.trans sdiff_subset), by omega⟩, hw.1.2⟩
  · ext x
    simp only [mem_inter, mem_union, mem_sdiff]
    tauto
  · simp only [mem_powersetCard, mem_product] at hw
    exact Prod.ext (parts hw.1.1 hw.2.1).1 (parts hw.1.1 hw.2.1).2

variable (h : (s.powersetCard k).Nonempty)

/-- The hypergeometric law. -/
theorem pr_powersetCard_inter_eq (sub : t ⊆ s) (le : j ≤ k) : ((unifOn _ h).pr fun u => (u ∩ t).card = j) =
    t.card.choose j * (s.card - t.card).choose (k - j) / s.card.choose k := by
  rw [pr_unifOn, card_powersetCard_filter_inter sub le, card_powersetCard, Nat.cast_mul]

/-- The probability of containing a given set. -/
theorem pr_powersetCard_superset (sub : t ⊆ s) : (unifOn _ h).pr (t ⊆ ·) = k.choose t.card / s.card.choose t.card := by
  rcases lt_or_ge k t.card with lt | le
  · rw [Nat.choose_eq_zero_of_lt lt, Nat.cast_zero, zero_div, Law.pr_eq_zero_iff, support_unifOn]
    exact fun u hu tu => not_le.2 lt ((mem_powersetCard.1 hu).2 ▸ card_le_card tu)
  have event (u : Finset α) : t ⊆ u ↔ (u ∩ t).card = t.card :=
    ⟨fun e => by rw [inter_eq_right.2 e], fun e => inter_eq_right.1 (eq_of_subset_of_card_le inter_subset_right e.ge)⟩
  rw [Law.pr_congr _ event, pr_powersetCard_inter_eq h sub le, Nat.choose_self, Nat.cast_one, one_mul,
    div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.choose_pos (powersetCard_nonempty.1 h)).ne')
      (Nat.cast_ne_zero.2 (Nat.choose_pos (card_le_card sub)).ne'), mul_comm, mul_comm (k.choose _ : ℝ)]
  exact_mod_cast (Nat.choose_mul le).symm

theorem pr_powersetCard_mem {a : α} (ha : a ∈ s) : (unifOn _ h).pr (a ∈ ·) = k / s.card := by
  simpa using pr_powersetCard_superset h (singleton_subset_iff.2 ha)

private theorem choose_div_choose_le {k n : ℕ} (le : k ≤ n) (j : ℕ) : (k.choose j / n.choose j : ℝ) ≤ (k / n) ^ j := by
  have desc : (k.choose j / n.choose j : ℝ) = k.descFactorial j / n.descFactorial j := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 j.factorial_ne_zero)).symm
  rw [desc]
  clear desc
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, pow_succ']
    refine mul_le_mul ?_ ih (by positivity) (by positivity)
    rcases le_or_gt k j with kj | jk
    · rw [Nat.sub_eq_zero_of_le kj, Nat.cast_zero, zero_div]; positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), Nat.cast_sub jk.le, Nat.cast_sub (by omega)]
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.2 le : (k : ℝ) ≤ n) (Nat.cast_nonneg j)]

theorem pr_powersetCard_superset_le (sub : t ⊆ s) : (unifOn _ h).pr (t ⊆ ·) ≤ (k / s.card) ^ t.card :=
  (pr_powersetCard_superset h sub).trans_le (choose_div_choose_le (powersetCard_nonempty.1 h) _)

/-- The probability of lying inside a given set. -/
theorem pr_powersetCard_subset (sub : t ⊆ s) : (unifOn _ h).pr (· ⊆ t) = t.card.choose k / s.card.choose k := by
  rw [pr_unifOn, ← card_powersetCard, ← card_powersetCard]
  congr 3
  ext u
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun e => ⟨e.2, e.1.2⟩, fun e => ⟨⟨e.1.trans sub, e.2⟩, e.1⟩⟩

theorem pr_powersetCard_subset_le (sub : t ⊆ s) : (unifOn _ h).pr (· ⊆ t) ≤ (t.card / s.card) ^ k :=
  (pr_powersetCard_subset h sub).trans_le (choose_div_choose_le (card_le_card sub) _)

/-- The probability of missing a given set. -/
theorem pr_powersetCard_disjoint_le (sub : t ⊆ s) :
    (unifOn _ h).pr (Disjoint · t) ≤ ((s.card - t.card) / s.card) ^ k := by
  rw [← Nat.cast_sub (card_le_card sub), ← card_sdiff_of_subset sub]
  refine (Law.pr_mono_support _ fun u hu apart => ?_).trans (pr_powersetCard_subset_le h sdiff_subset)
  exact subset_sdiff.2 ⟨(mem_powersetCard.1 (support_unifOn _ h ▸ hu)).1, apart⟩

/-- The image of a set under a random permutation is a uniform set of the same size. -/
theorem law_perm_image [Fintype α] (t : Finset α) (h : (univ.powersetCard t.card).Nonempty) :
    (law fun π : Equiv.Perm α => t.image π) = unifOn _ h := by
  refine Law.eq_unifOn_of_mass_eq h (fun u hu => ?_) fun u hu v hv => ?_
  · obtain ⟨π, rfl⟩ := mem_support_law.1 hu
    exact mem_powersetCard.2 ⟨subset_univ _, card_image_of_injective _ π.injective⟩
  have card : v.card = u.card := (mem_powersetCard.1 hv).2.trans (mem_powersetCard.1 hu).2.symm
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm α, ∀ a, decide (e a ∈ u) = decide (a ∈ v) := by
    have fiber (b : Bool) : Fintype.card {a // decide (a ∈ v) = b} = Fintype.card {a // decide (a ∈ u) = b} := by
      have count (w : Finset α) : Fintype.card {a // decide (a ∈ w) = b} = (if b then w else wᶜ).card :=
        Fintype.card_of_subtype _ fun a => by cases b <;> simp
      rw [count, count]
      cases b <;> simp [card_compl, card]
    exact ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (fiber b),
      Equiv.ofFiberEquiv_map (g := fun a => decide (a ∈ u)) _⟩
  have image : v.image e = u := eq_of_subset_of_card_le
    (image_subset_iff.2 fun a ha => by simpa [ha] using he a) (by rw [card_image_of_injective _ e.injective, card])
  refine (pr_unif_comp (law_mul_left e) fun π : Equiv.Perm α => t.image π = u).symm.trans
    (Law.pr_congr (unif (Equiv.Perm α)) (F := fun π => t.image π = v) fun π => ?_)
  rw [← (image_injective e.injective).eq_iff (a := t.image π) (b := v), image, image_image]
  rfl
