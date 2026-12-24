import Vrf.Hash.Walk.Proof.Trials
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Quantum.Textbook
open scoped ENNReal
variable {t m Q : ℕ}
theorem mem_passes {a : Fin m → Fin t} {b : Fin Q → Fin t} {C : Finset (Fin m)} {n : Fin m} :
    n ∈ passes a b C ↔ n ∉ C ∧ ((∃ c ∈ C, a c = a n) ∨ ∃ i : Fin Q, (i : ℕ) < Q - #C ∧ b i = a n) := by simp [passes]
theorem le_G (a : Fin m → Fin t) (b : Fin Q → Fin t) {C : Finset (Fin m)} (h : #C ≤ Q) : #(passes a b C) ≤ G a b :=
  le_sup (f := fun C => #(passes a b C)) (by simpa using h)
theorem exists_G (a : Fin m → Fin t) (b : Fin Q → Fin t) : ∃ C, #C ≤ Q ∧ G a b = #(passes a b C) := by
  obtain ⟨C, hC, e⟩ := exists_mem_eq_sup ({C | #C ≤ Q} : Finset (Finset (Fin m))) ⟨∅, by simp⟩ fun C => #(passes a b C)
  exact ⟨C, by simpa using hC, e⟩
theorem G_le (a : Fin m → Fin t) (b : Fin Q → Fin t) : G a b ≤ m := by
  obtain ⟨C, -, e⟩ := exists_G a b; rw [e]; simpa using card_le_univ (passes a b C)
/-- The first m members of a stream. -/
def first {N : ℕ} (a : Fin N → Fin t) (h : m ≤ N) : Fin m → Fin t := fun i => a (i.castLE h)
theorem G_first_mono {N m' : ℕ} (a : Fin N → Fin t) (b : Fin Q → Fin t) (h : m ≤ m') (h' : m' ≤ N) :
    G (first a (h.trans h')) b ≤ G (first a h') b := by
  obtain ⟨C, hC, e⟩ := exists_G (first a (h.trans h')) b
  rw [e]
  refine le_trans ?_ (le_G _ b (C := C.map (Fin.castLEEmb h)) (by simpa using hC))
  rw [← card_map (Fin.castLEEmb h)]
  refine card_le_card fun n hn => ?_
  obtain ⟨n, hn', rfl⟩ := mem_map.1 hn
  obtain ⟨h1, h2⟩ := mem_passes.1 hn'
  refine mem_passes.2 ⟨fun e => h1 ((mem_map' _).1 e), h2.imp (fun ⟨c, hc, e⟩ => ⟨_, mem_map_of_mem _ hc, e⟩) ?_⟩
  rw [card_map]; exact id
/-- The indices that a choice exposes. -/
def shown (a : Fin m → Fin t) (b : Fin Q → Fin t) (C : Finset (Fin m)) : Finset (Fin t) :=
  C.image a ∪ ({i | (i : ℕ) < Q - #C} : Finset (Fin Q)).image b
theorem card_shown (a : Fin m → Fin t) (b : Fin Q → Fin t) {C : Finset (Fin m)} (h : #C ≤ Q) : #(shown a b C) ≤ Q := by
  have := card_union_le (C.image a) (({i | (i : ℕ) < Q - #C} : Finset (Fin Q)).image b)
  have h1 := card_image_le (s := C) (f := a)
  have h2 := card_image_le (s := ({i | (i : ℕ) < Q - #C} : Finset (Fin Q))) (f := b)
  rw [Fin.card_filter_val_lt] at h2
  unfold shown; omega
theorem mem_shown {a : Fin m → Fin t} {b : Fin Q → Fin t} {C : Finset (Fin m)} {n : Fin m} :
    n ∈ passes a b C ↔ n ∉ C ∧ a n ∈ shown a b C := by simp [mem_passes, shown]
/-- At most z chosen members are needed. -/
theorem few (a : Fin m → Fin t) (b : Fin Q → Fin t) {z : ℕ} (h : z ≤ G a b) :
    ∃ C, #C ≤ min Q (min z m) ∧ z ≤ #(passes a b C) := by
  obtain ⟨C, hC, e⟩ := exists_G a b
  have top (C : Finset (Fin m)) : #C ≤ m := by simpa using card_le_univ C
  by_cases hz : #C ≤ z
  · exact ⟨C, le_min hC (le_min hz (top C)), e ▸ h⟩
  obtain ⟨Z, hZ, rfl⟩ := exists_subset_card_eq (e ▸ h)
  obtain ⟨c₀, h₀⟩ : C.Nonempty := card_pos.1 (by omega)
  let f (n : Fin m) : Fin m := if k : ∃ c ∈ C, a c = a n then k.choose else c₀
  have fC (n) : f n ∈ C := by simp only [f]; split; exacts [(‹∃ c ∈ C, a c = a n›).choose_spec.1, h₀]
  have small : #(Z.image f) ≤ #Z := card_image_le
  refine ⟨Z.image f, le_min (by omega) (le_min small (top _)), card_le_card fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := mem_passes.1 (hZ hn)
  refine mem_passes.2 ⟨fun k => h1 ?_, h2.imp (fun k => ⟨f n, mem_image_of_mem _ hn, ?_⟩) fun ⟨i, hi, e⟩ => ⟨i, by omega, e⟩⟩
  · obtain ⟨n', -, rfl⟩ := mem_image.1 k; exact fC n'
  · simp only [f, dif_pos k]; exact k.choose_spec.2
/-- The blind indices and those before n. -/
def seen (b : Fin Q → Fin t) (n : Fin m) (a : Fin m → Fin t) : Finset (Fin t) := univ.image b ∪ (Iio n).image a
theorem repeats (a : Fin m → Fin t) (b : Fin Q → Fin t) (C : Finset (Fin m)) :
    #(passes a b C) ≤ #{n | a n ∈ seen b n a} := by
  have key (n) (hn : n ∈ passes a b C) : ∃ c, a c = a n ∧ a c ∈ seen b c a ∧ (c = n ∨ c ∈ C ∧ a n ∉ seen b n a) := by
    by_cases k : a n ∈ seen b n a
    · exact ⟨n, rfl, k, .inl rfl⟩
    obtain ⟨h1, ⟨c, hc, e⟩ | ⟨i, -, e⟩⟩ := mem_passes.1 hn
    · refine ⟨c, e, ?_, .inr ⟨hc, k⟩⟩
      rcases lt_trichotomy c n with l | rfl | l
      · exact (k (mem_union_right _ (mem_image.2 ⟨c, mem_Iio.2 l, e⟩))).elim
      · exact (h1 hc).elim
      · exact mem_union_right _ (mem_image.2 ⟨n, mem_Iio.2 l, e.symm⟩)
    · exact (k (mem_union_left _ (mem_image.2 ⟨i, mem_univ _, e⟩))).elim
  choose! f hf using key
  refine card_le_card_of_injOn f (fun n hn => by simpa using (hf n hn).2.1) fun n hn n' hn' e => ?_
  obtain ⟨e1, -, k⟩ := hf n hn
  obtain ⟨e2, -, k'⟩ := hf n' hn'
  have v : a n = a n' := by rw [← e1, ← e2, e]
  rcases k with k | k <;> rcases k' with k' | k'
  · rw [← k, ← k', e]
  · exact ((mem_passes.1 hn).1 (k ▸ e ▸ k'.1)).elim
  · exact ((mem_passes.1 hn').1 (k' ▸ e ▸ k.1)).elim
  · rcases lt_trichotomy n n' with l | l | l
    · exact (k'.2 (mem_union_right _ (mem_image.2 ⟨n, mem_Iio.2 l, v⟩))).elim
    · exact l
    · exact (k.2 (mem_union_right _ (mem_image.2 ⟨n', mem_Iio.2 l, v.symm⟩))).elim
theorem sum_choose_le {c : ℕ} (h : c ≤ m) : (∑ i ∈ range (c + 1), m.choose i : ℝ) ≤ (Real.exp 1 * m / c) ^ c := by
  rcases c.eq_zero_or_pos with rfl | hc
  · simp
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (hc.trans_le h)
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 hc
  set x : ℝ := c / m with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1 := (div_le_one hm).2 (Nat.cast_le.2 h)
  have : x ^ c * ∑ i ∈ range (c + 1), (m.choose i : ℝ) ≤ Real.exp 1 ^ c := calc
    _ ≤ ∑ i ∈ range (c + 1), x ^ i * 1 ^ (m - i) * m.choose i := by
      rw [mul_sum]; refine sum_le_sum fun i hi => ?_
      rw [one_pow, mul_one]; gcongr ?_ * _
      exact pow_le_pow_of_le_one x0.le x1 (Nat.lt_succ_iff.1 (mem_range.1 hi))
    _ ≤ (x + 1) ^ m := by
      rw [add_pow]; exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
    _ ≤ Real.exp x ^ m := by gcongr; exact Real.add_one_le_exp x
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hx]; congr 1; field_simp
  rw [show Real.exp 1 * m / c = Real.exp 1 / x by rw [hx]; field_simp, div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact this
theorem card_small (c : ℕ) : #({C | #C ≤ c} : Finset (Finset (Fin m))) ≤ ∑ i ∈ range (c + 1), m.choose i := by
  refine le_trans (card_le_card (t := (range (c + 1)).biUnion fun i => powersetCard i univ) fun C hC => ?_)
    (card_biUnion_le.trans (by simp [card_powersetCard]))
  simp only [mem_filter, mem_univ, true_and] at hC
  simpa [mem_powersetCard, Nat.lt_succ_iff] using hC

variable [NeZero t]
theorem mean_mixed (C : Finset (Fin m)) (F : (Fin m → Fin t) → ℝ≥0∞) : mean (unif (Fin m → Fin t)) F =
    mean (unif (Fin m → Fin t)) fun a => mean (unif (Fin m → Fin t)) fun a' => F (C.piecewise a a') := by
  let f (u : (Fin m → Fin t) × (Fin m → Fin t)) := (C.piecewise u.1 u.2, C.piecewise u.2 u.1)
  have inv : Function.Involutive f := fun u => by ext i <;> by_cases h : i ∈ C <;> simp [f, h]
  have := mean_unif_equiv inv.toPerm fun u => F u.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa using this.symm
theorem mean_first {N : ℕ} (h : m ≤ N) (F : (Fin m → Fin t) → ℝ≥0∞) :
    mean (unif (Fin N → Fin t)) (fun a => F (first a h)) = mean (unif (Fin m → Fin t)) F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have := mean_unif_congr (Fin.appendEquiv m d (α := Fin t)) fun a => F (first a h)
  rw [← this, mean_unif_prod]
  refine congrArg _ (funext fun a => ?_)
  have (b : Fin d → Fin t) : first (Fin.appendEquiv m d (a, b)) h = a := funext fun i => Fin.append_left a b i
  simp only [this, mean_const]
theorem mean_table (φ : ℕ → ℝ≥0∞) : mean (table t Q m) φ =
    mean (unif (Fin m → Fin t)) fun a => mean (unif (Fin Q → Fin t)) fun b => φ (G a b) := by
  rw [table, mean_map, mean_unif_prod]
theorem tail_le {m' : ℕ} (h : m ≤ m') (z : ℕ) :
    mean (table t Q m) (fun g => ind (z ≤ g)) ≤ mean (table t Q m') fun g => ind (z ≤ g) := by
  rw [mean_table, mean_table, ← mean_first h]
  exact mean_mono _ fun a _ => mean_ind_mono _ fun b _ e => e.trans (G_first_mono a b h le_rfl)
theorem tail_mono {m' : ℕ} (h : m ≤ m') (z : ℕ) : pr (table t Q m) (z ≤ ·) ≤ pr (table t Q m') (z ≤ ·) := by
  rw [pr_mean, pr_mean]; exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (tail_le h z)
theorem table_le {g : ℕ} (h : g ∈ (table t Q m).support) : g ≤ m := by
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact G_le _ _
theorem fixed_set (S : Finset (Fin t)) (h : #S ≤ Q) (z : ℕ) :
    mean (unif (Fin m → Fin t)) (fun u => ind (z ≤ #{n | u n ∈ S})) ≤ tr t m (fun _ => Q) z :=
  dom m _ z (fun _ _ => S) (fun _ _ _ _ => rfl) fun _ _ => h
theorem tail_one (h : Q ≤ t) (z : ℕ) : mean (table t Q m) (fun g => ind (z ≤ g)) ≤ t.choose Q * tr t m (fun _ => Q) z := by
  rw [mean_table, mean_comm]
  refine mean_le _ fun b _ => le_trans (mean_ind_mono _
    (E' := fun a : Fin m → Fin t => ∃ S ∈ powersetCard Q (univ : Finset (Fin t)), z ≤ #{n | a n ∈ S})
    fun a _ e => ?_) ((mean_ind_exists_le _ _ fun (S : Finset (Fin t)) (a : Fin m → Fin t) => z ≤ #{n | a n ∈ S}).trans
      ((sum_le_card_nsmul _ _ (tr t m (fun _ => Q) z) fun S hS =>
      fixed_set S (mem_powersetCard.1 hS).2.le z).trans (by simp [card_powersetCard])))
  obtain ⟨C, hC, e'⟩ := exists_G a b
  obtain ⟨S, hS, eS⟩ := exists_superset_card_eq (card_shown a b hC) (by simpa using h)
  exact ⟨S, mem_powersetCard.2 ⟨subset_univ _, eS⟩, (e' ▸ e).trans (card_le_card fun n hn => by
    simpa using hS (mem_shown.1 hn).2)⟩
theorem tail_two (z : ℕ) : mean (table t Q m) (fun g => ind (z ≤ g)) ≤
    (∑ i ∈ range (min Q (min z m) + 1), m.choose i : ℕ) * tr t m (fun _ => Q) z := by
  rw [mean_table, mean_comm]
  refine mean_le _ fun b _ => le_trans (mean_ind_mono _
    (E' := fun a => ∃ C ∈ ({C | #C ≤ min Q (min z m)} : Finset (Finset (Fin m))), z ≤ #(passes a b C))
    fun a _ e => by simpa only [mem_filter, mem_univ, true_and] using few a b e) ((mean_ind_exists_le _ _ _).trans
      ((sum_le_card_nsmul _ _ (tr t m (fun _ => Q) z) fun C hC => ?_).trans ?_))
  · have hQ : #C ≤ Q := (mem_filter.1 hC).2.trans (min_le_left _ _)
    rw [mean_mixed C]
    refine mean_le _ fun a _ => le_trans (mean_ind_mono _ fun a' _ e => e.trans (card_le_card fun n hn => ?_))
      (fixed_set _ (card_shown a b hQ) z)
    obtain ⟨h1, h2⟩ := mem_shown.1 hn
    rw [piecewise_eq_of_notMem _ _ _ h1, shown, image_congr (g := a) fun i hi => piecewise_eq_of_mem _ _ _ hi] at h2
    simpa [shown] using h2
  · rw [nsmul_eq_mul]; gcongr; exact card_small _
theorem tail_three (z : ℕ) : mean (table t Q m) (fun g => ind (z ≤ g)) ≤ tr t m (Q + ·) z := by
  rw [mean_table, mean_comm]
  refine mean_le _ fun b _ => le_trans (mean_ind_mono _ fun a _ e => ?_) (dom m _ z (seen b) (fun n u u' h => ?_) fun n u => ?_)
  · obtain ⟨C, -, e'⟩ := exists_G a b; exact (e' ▸ e).trans (repeats a b C)
  · unfold seen; rw [image_congr (s := Iio n) fun i hi => h i (mem_Iio.1 hi)]
  · exact (card_union_le _ _).trans (add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
theorem tails : Tails := fun t Q m z _ h => by
  simp only [pr_mean, trials_eq]
  refine ⟨?_, ?_, ENNReal.toReal_mono (tr_ne_top _ _ _) (tail_three z)⟩
  · simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (tr_ne_top _ _ _)) (tail_one (m := m) h z)
  · refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (tr_ne_top _ _ _)) (tail_two (m := m) z)).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    gcongr
    push_cast [-Nat.cast_min]
    exact sum_choose_le ((min_le_right _ _).trans (min_le_right _ _))
end Vrf.Hash.Walk
