import FeistelBeyondBirthday.ListRecovery.Tree
import FeistelBeyondBirthday.ListRecovery.Thinning

/-! # From lists to blocks

Let a set of plaintexts be much larger than its lists. Pass to a regular subset, and in each block of four rounds sample the round in
which it reads the fewest entries. That round now has a list much shorter than the number of entries over which the subset is spread
in the other three, two of which are adjacent. So the subset has a sparse container, and the set itself cannot be large. -/

noncomputable section
namespace FeistelBeyondBirthday.ListRecovery
open Finset

variable {V G : Type} [Fintype V] [DecidableEq G] {z : V → ℕ → G} {r Ξ m : ℕ} {S : Finset ℕ} {T : Finset V}

theorem FewShareTwo.card_filter_le (few : FewShareTwo z r Ξ) {h h' : ℕ} (hr : h < r) (hr' : h' < r) (ne : h ≠ h') (T : Finset V)
    (y y' : G) : #{x ∈ T | z x h = y ∧ z x h' = y'} ≤ Ξ :=
  (card_le_card (filter_subset_filter _ (subset_univ T))).trans (few h hr h' hr' ne y y')

theorem FewShareTwo.card_le (few : FewShareTwo z r Ξ) {h h' : ℕ} (hr : h < r) (hr' : h' < r) (ne : h ≠ h') (T : Finset V) :
    #T ≤ Ξ * (#(T.image (z · h)) * #(T.image (z · h'))) := by
  rw [mul_comm #(T.image (z · h)), ← mul_assoc]
  refine card_le_mul_card_image (f := (z · h)) T _ fun y _ => ?_
  refine card_le_mul_card_image_of_maps_to (f := (z · h')) (t := T.image (z · h'))
    (fun x hx => mem_image.2 ⟨x, (mem_filter.1 hx).1, rfl⟩) Ξ fun y' _ => ?_
  rw [filter_filter]
  exact few.card_filter_le hr hr' ne T y y'

/-- The count behind sampling. An entry of a regular set is read `a` times before sampling and `a'` times after it, when `t` plaintexts
are left. Its share is then `Q` times smaller than the reciprocal of `8 r n / K`, the length of a sampled list. -/
theorem share_after_sampling_le {Q K n a a' t u : ℕ} (hr : 0 < r) (hQ : 0 < Q) (hn : 0 < n) (hK : 0 < K)
    (hKQ : 32 * r ^ 2 * (4 * Ξ ^ r + r * Ξ) * Q ≤ K) (hnt : n ≤ t) (before : a * n ≤ 2 * (Ξ ^ r * (2 * (K ^ u * t))))
    (after : a' ≤ (4 * r * (a / K ^ u + r * Ξ) : ℝ)) : (a' / t : ℝ) ≤ 1 / (Q * (8 * r * n / K)) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.2 (hn.trans_le hnt)) (by positivity)]
  calc _ ≤ (4 * r * (a / K ^ u + r * Ξ) * (Q * (8 * r * n / K)) : ℝ) := by gcongr
    _ = 32 * r ^ 2 * Q / K * (a * n / K ^ u + r * Ξ * n) := by ring
    _ ≤ 32 * r ^ 2 * Q / K * (2 * (Ξ ^ r * (2 * (K ^ u * t))) / K ^ u + r * Ξ * t) := by
      gcongr _ * (?_ / _ + _ * ?_) <;> assumption_mod_cast
    _ = (32 * r ^ 2 * (4 * Ξ ^ r + r * Ξ) * Q : ℕ) / K * t := by push_cast; field_simp; ring
    _ ≤ 1 * t := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (Nat.cast_le.2 hKQ) K.cast_nonneg) t.cast_nonneg

variable [Fintype G]

/-- A large set with a list in each block of `S` has a large subset for which each of these blocks can serve as a list or as a cut. -/
theorem exists_blocks (few : FewShareTwo z r Ξ) [NeZero Ξ] (hV : Fintype.card V < 2 ^ Ξ) {Q K : ℕ} [NeZero K] (hQ : 0 < Q)
    (hK : 8 * r ≤ K) (hKQ : 32 * r ^ 2 * (4 * Ξ ^ r + r * Ξ) * Q ≤ K) (two : 1 < #S) (inside : S ⊆ range (r / 4))
    (lists : ∀ i ∈ S, ∃ h, h / 4 = i ∧ #(T.image (z · h)) ≤ m) (large : 2 * (Ξ * K) ^ r * (Ξ * (K * m)) < #T) :
    ∃ (T' : Finset V) (hT' : T'.Nonempty), #T ≤ 2 * (Ξ * K) ^ r * #T' ∧
      ∀ i ∈ S, ∃ ℓ : ℝ, ℓ ≤ m ∧ IsBlock z (unifOn T' hT') Q i ℓ := by
  have round_lt {h} (hh : h / 4 ∈ S) : h < r := by have := mem_range.1 (inside hh); omega
  have K_pos := Nat.pos_of_neZero K
  obtain ⟨T₁, sub₁, large₁, regular⟩ := exists_regular_subset z r hV T
  have (i : ℕ) : ∃ v, v / 4 = i ∧ ∀ h, h / 4 = i → #(T₁.image (z · v)) ≤ #(T₁.image (z · h)) := by
    obtain ⟨v, hv, least⟩ := (Ico (4 * i) (4 * i + 4)).exists_min_image (fun h => #(T₁.image (z · h))) ⟨4 * i, by simp⟩
    exact ⟨v, by have := mem_Ico.1 hv; omega, fun h hh => least h (mem_Ico.2 (by omega))⟩
  choose v hv fewest using this
  have hU : S.image v ⊆ range r := image_subset_iff.2 fun i hi => mem_range.2 (round_lt (by rwa [hv]))
  obtain ⟨T₂, sub₂, large₂, shortened, thinned⟩ := exists_thinned_subset few hU K T₁
  have kept : #T ≤ Ξ ^ r * (2 * (K ^ #(S.image v) * #T₂)) := large₁.trans (by gcongr)
  have kept' : #T ≤ 2 * (Ξ * K) ^ r * #T₂ :=
    calc #T ≤ Ξ ^ r * (2 * (K ^ r * #T₂)) := kept.trans (by gcongr; simpa using card_le_card hU)
      _ = _ := by ring
  have big : Ξ * (K * m) < #T₂ := Nat.lt_of_mul_lt_mul_left (large.trans_le kept')
  have nonempty : T₂.Nonempty := card_pos.1 (by omega)
  have short {i} (hi : i ∈ S) : #(T₁.image (z · (v i))) ≤ m :=
    let ⟨h, hh, short⟩ := lists i hi
    (fewest i h hh).trans ((card_le_card (image_subset_image sub₁)).trans short)
  refine ⟨T₂, nonempty, kept', fun i hi => ?_⟩
  have hvi := hv i
  have r_pos : 0 < r := (round_lt (h := v i) (by rwa [hv])).pos
  obtain ⟨n, hn⟩ : ∃ n, #(T₁.image (z · (v i))) = n := ⟨_, rfl⟩
  have n_le : n ≤ m := hn ▸ short hi
  -- The list is long enough to sample, because two short lists would make the set small.
  have long : K ≤ n := by
    obtain ⟨j, hj, ne⟩ := exists_mem_ne two i
    have := few.card_le (round_lt (h := v i) (by rwa [hv])) (round_lt (h := v j) (by rwa [hv])) (by have := hv j; omega) T₁
    by_contra! lt
    exact (big.trans_le ((card_le_card sub₂).trans this)).not_ge
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hn.trans_le lt.le) (short hj)))
  have spread {h} (hh : h / 4 = i) (ne : h ≠ v i) (y) : (unifOn T₂ nonempty).pr (z · h = y) ≤ 1 / (Q * (8 * r * n / K)) := by
    have hr := round_lt (h := h) (by rwa [hh])
    rw [pr_unifOn]
    exact share_after_sampling_le r_pos hQ (K_pos.trans_le long) K_pos hKQ
      (n_le.trans ((Nat.le_mul_of_pos_left _ K_pos).trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_neZero Ξ)).trans big.le)))
      ((Nat.mul_le_mul_left _ (hn.ge.trans (fewest i h hh))).trans ((regular h hr y).trans (Nat.mul_le_mul_left 2 kept)))
      (thinned h hr (fun mem => by obtain ⟨j, -, rfl⟩ := mem_image.1 mem; exact ne (by rw [← hh, hv])) y)
  have K_pos' : (0 : ℝ) < K := Nat.cast_pos.2 K_pos
  refine ⟨8 * r * n / K, ?_, ⟨v i, T₂.image (z · (v i)), hvi, (shortened _ (mem_image_of_mem v hi)).trans ?_, fun x hx => ?_⟩, ?_⟩
  · rw [div_le_iff₀' K_pos']
    exact_mod_cast Nat.mul_le_mul hK n_le
  · rw [hn, mul_div_assoc]
    linarith only [le_mul_of_one_le_right r.cast_nonneg ((one_le_div K_pos').2 (Nat.cast_le.2 long))]
  · exact mem_image_of_mem _ (by simpa using hx)
  · obtain ⟨w, hw, hw', ne, ne'⟩ : ∃ w, w / 4 = i ∧ (w + 1) / 4 = i ∧ w ≠ v i ∧ w + 1 ≠ v i :=
      ⟨if v i < 4 * i + 2 then 4 * i + 2 else 4 * i, by split_ifs <;> omega⟩
    exact ⟨w, hw, hw', spread hw ne, spread hw' ne'⟩

/-- How much more spread out the set must be at a cut than the lists are long. -/
def gap (r Ξ : ℕ) : ℕ := (2 * r) ^ 2 * (36 * Ξ) ^ r

/-- The number of colours with which sampling makes that gap. -/
def colours (r Ξ : ℕ) : ℕ := 32 * r ^ 2 * (4 * Ξ ^ r + r * Ξ) * gap r Ξ + gap r Ξ + 8 * r + 1

/-- The factor lost in list recovery. All that matters is that it is polynomial in `Ξ`. -/
def loss (r Ξ : ℕ) : ℕ := 2 * (Ξ * colours r Ξ) ^ r * max (Ξ * colours r Ξ) (2 * 2 ^ r)

/-- If a set has lists of `m ≤ e⁶ B` entries in `n` blocks, then up to the loss it has at most `m` members or density at most `eⁿ⁺³`. -/
theorem Typical.card_le [Nonempty V] (key : Typical z r Ξ) [NeZero Ξ] (hV : Fintype.card V < 2 ^ Ξ) {e : ℝ} (he : 0 ≤ e)
    (he1 : e ≤ 1) (hm : m / Fintype.card G ≤ e ^ 6) (two : 1 < #S) (inside : S ⊆ range (r / 4))
    (lists : ∀ i ∈ S, ∃ h, h / 4 = i ∧ #(T.image (z · h)) ≤ m) :
    #T ≤ loss r Ξ * max (m : ℝ) (Fintype.card V * e ^ (#S + 3)) := by
  have Ξ_pos := Nat.pos_of_neZero Ξ
  have S_le : #S ≤ r := (card_le_card inside).trans (by rw [card_range]; omega)
  have r_pos : 0 < r := by omega
  have gap_pos : 0 < gap r Ξ := by unfold gap; positivity
  have : NeZero (colours r Ξ) := ⟨Nat.succ_ne_zero _⟩
  rw [loss, Nat.cast_mul, mul_assoc]
  obtain small | large := le_or_gt #T (2 * (Ξ * colours r Ξ) ^ r * (Ξ * (colours r Ξ * m)))
  · refine (Nat.cast_le.2 small).trans ?_
    rw [Nat.cast_mul, ← mul_assoc Ξ, Nat.cast_mul _ m]
    gcongr _ * (?_ * ?_)
    exacts [Nat.cast_le.2 (le_max_left _ _), le_max_left _ _]
  have m_pos : 0 < m := by
    obtain ⟨i, hi⟩ := card_pos.1 two.pos
    obtain ⟨h, -, short⟩ := lists i hi
    exact ((card_pos.1 large.pos).image _).card_pos.trans_le short
  obtain ⟨T', nonempty, kept, blocks⟩ := exists_blocks key.fewShareTwo hV gap_pos (by unfold colours; omega)
    (by unfold colours; omega) two inside lists large
  choose! weight light blocks using blocks
  have T'_pos : (0 : ℝ) < #T' := Nat.cast_pos.2 nonempty.card_pos
  have big : Ξ * (gap r Ξ * m) ≤ #T' :=
    le_trans (by gcongr; unfold colours; omega) (Nat.lt_of_mul_lt_mul_left (large.trans_le kept)).le
  have r_ge : (1 : ℝ) ≤ r := Nat.one_le_cast.2 r_pos
  have setting : Setting z (unifOn T' nonempty) r Ξ m e (1 / (2 * r)) (gap r Ξ) :=
    { toTypical := key, Ξ_pos, e_nonneg := he, e_le_one := he1, sparse := hm, Q_pos := Nat.cast_pos.2 gap_pos
      θ_nonneg := by positivity
      θ_le_one := div_le_one_of_le₀ (by linarith) (by positivity)
      gap := le_of_eq (by unfold gap; push_cast; field_simp)
      jointly := fun h hr h' hr' ne y y' => by
        rw [pr_unifOn, div_le_div_iff₀ T'_pos (by positivity), one_mul]
        exact_mod_cast (Nat.mul_le_mul_right _ (key.fewShareTwo.card_filter_le hr hr' ne T' y y')).trans big }
  obtain ⟨F, -, sparse, holds⟩ := setting.gains S two.pos inside blocks light le_rfl
  -- The container holds at least half of the subset.
  have half : (#T' : ℝ) ≤ 2 * 2 ^ #S * (Fintype.card V * e ^ (#S + 3)) := by
    classical
    replace holds := holds.trans (show _ ≤ (1 / 2 : ℝ) by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [(Nat.cast_le (α := ℝ)).2 S_le])
    rw [Law.pr_not, pr_unifOn, sub_le_comm, le_div_iff₀ T'_pos] at holds
    rw [pr_unif, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at sparse
    linarith [(Nat.cast_le (α := ℝ)).2 (card_le_card (filter_subset_filter (fun x => F (z x)) (subset_univ T')))]
  refine (Nat.cast_le.2 kept).trans ?_
  rw [Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left (half.trans (mul_le_mul ?_ (le_max_right _ _) (by positivity) (by positivity))) (by positivity)
  exact_mod_cast le_max_of_le_right (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos S_le))

end FeistelBeyondBirthday.ListRecovery
