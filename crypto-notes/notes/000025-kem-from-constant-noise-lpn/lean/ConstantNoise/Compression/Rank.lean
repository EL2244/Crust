import ConstantNoise.Compression.Exact

/-! # The forced rows of a band matrix are rarely dependent

If some rows add to zero, then so do some whose windows form an interval, and the sum of such rows is uniform on this
interval. It remains to count these sets by their first and last row. -/

noncomputable section
namespace ConstantNoise.Compression
open Finset Classical
variable {l μ K : ℕ} {rows : Finset (Fin l)} {first last : Fin l}

/-! ## Connected sets of rows -/

theorem windowStart_le (μ : ℕ) {i j : ℕ} (h : i ≤ j) : windowStart μ i ≤ windowStart μ j := by
  unfold windowStart
  gcongr

/-- The rows lie between `first` and `last`, and their windows leave no gap. -/
structure Connected (μ : ℕ) (rows : Finset (Fin l)) (first last : Fin l) : Prop where
  first_mem : first ∈ rows
  last_mem : last ∈ rows
  between : ∀ j ∈ rows, first ≤ j ∧ j ≤ last
  covers : ∀ c, windowStart μ first ≤ c → c < windowStart μ last + 192 →
    ∃ j ∈ rows, windowStart μ j ≤ c ∧ c < windowStart μ j + 192

/-- Entry `c` of the sum of these rows. -/
def columnSum (β : Tape) (μ : ℕ) (rows : Finset (Fin l)) (c : ℕ) : F2 :=
  ∑ j ∈ rows, if windowStart μ j ≤ c ∧ c < windowStart μ j + 192 then β (j + c) else 0

def AddToZero (β : Tape) (μ : ℕ) (rows : Finset (Fin l)) : Prop := ∀ c < bandColumns μ l, columnSum β μ rows c = 0

theorem addToZero_of_syndrome {β : Tape} (zero : syndrome rows (bandMatrix β μ l) = 0) : AddToZero β μ rows := by
  intro c lt
  have entry := congrFun zero ⟨c, lt⟩
  rwa [syndrome, Finset.sum_apply] at entry

/-- The rows before a gap add to zero by themselves. -/
theorem AddToZero.before {β : Tape} {gap : ℕ} (zero : AddToZero β μ rows)
    (empty : ∀ j ∈ rows, ¬ (windowStart μ j ≤ gap ∧ gap < windowStart μ j + 192)) :
    AddToZero β μ (rows.filter fun j : Fin l => windowStart μ j ≤ gap) := by
  intro c lt
  rw [columnSum, sum_filter]
  rcases le_or_gt c gap with le | gt
  · exact (sum_congr rfl fun j _ => by split_ifs <;> first | rfl | omega).trans (zero c lt)
  · exact sum_eq_zero fun j mem => by have := empty j mem; split_ifs <;> first | rfl | omega

theorem exists_connected {β : Tape} (some : rows.Nonempty) (zero : AddToZero β μ rows) :
    ∃ part ⊆ rows, ∃ first last, Connected μ part first last ∧ AddToZero β μ part := by
  induction rows using Finset.strongInduction with | H rows ih =>
  by_cases connected : Connected μ rows (rows.min' some) (rows.max' some)
  · exact ⟨rows, Subset.rfl, _, _, connected, zero⟩
  obtain ⟨gap, lo, hi, empty⟩ : ∃ c, windowStart μ (rows.min' some) ≤ c ∧ c < windowStart μ (rows.max' some) + 192 ∧
      ∀ j ∈ rows, ¬ (windowStart μ j ≤ c ∧ c < windowStart μ j + 192) := by
    by_contra none
    exact connected ⟨min'_mem .., max'_mem .., fun j h => ⟨min'_le _ j h, le_max' _ j h⟩,
      fun c lo hi => by_contra fun no => none ⟨c, lo, hi, fun j mem h => no ⟨j, mem, h⟩⟩⟩
  have fewer : (rows.filter fun j : Fin l => windowStart μ j ≤ gap) ⊂ rows :=
    filter_ssubset.2 ⟨_, max'_mem _ some, fun h => empty _ (max'_mem ..) ⟨h, hi⟩⟩
  obtain ⟨part, sub, h⟩ := ih _ fewer ⟨_, mem_filter.2 ⟨min'_mem .., lo⟩⟩ (zero.before empty)
  exact ⟨part, sub.trans (filter_subset _ _), h⟩

/-! ## The sum of a connected set is uniform -/

/-- If each of `m` bits can be flipped without changing the earlier ones, they are all zero with probability 2^-m. -/
theorem pr_all_zero (f : ℕ → Str K → F2) (m : ℕ)
    (h : ∀ c < m, ∃ flip : Str K, ∀ β, ∀ c' ≤ c, f c' (β + flip) = f c' β + if c' = c then 1 else 0) :
    ((unif (Str K)).pr fun β => ∀ c < m, f c β = 0) = 1 / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨flip, effect⟩ := h m m.lt_succ_self
    have same : ((unif (Str K)).pr fun β => (∀ c < m, f c β = 0) ∧ ¬ f m β = 0) =
        (unif (Str K)).pr fun β => (∀ c < m, f c β = 0) ∧ f m β = 0 := by
      rw [← pr_unif_comp (law_add_right flip)]
      refine Law.pr_congr _ fun β => and_congr (forall₂_congr fun c lt => ?_) ?_
      · rw [effect β c lt.le, ite_eq_right lt.ne, add_zero]
      · rw [effect β m le_rfl, ite_eq_left rfl]
        exact (by decide : ∀ x : F2, ¬ x + 1 = 0 ↔ x = 0) _
    have halves := (unif (Str K)).pr_and_add_pr_and_not (fun β => ∀ c < m, f c β = 0) fun β => f m β = 0
    rw [same, ih fun c lt => h c (by omega)] at halves
    simp only [Nat.forall_lt_succ_right, pow_succ, ← div_div]
    linarith

/-- A column in the window of some row has a bit of β that no earlier column has. It belongs to the last such row. -/
theorem exists_flip {j : Fin l} {c : ℕ} (mem : j ∈ rows) (window : windowStart μ j ≤ c ∧ c < windowStart μ j + 192)
    (long : l + c ≤ K) : ∃ flip : Str K, ∀ β, ∀ c' ≤ c,
      columnSum (tape (β + flip)) μ rows c' = columnSum (tape β) μ rows c' + if c' = c then 1 else 0 := by
  obtain ⟨top, started, latest⟩ := exists_max_image (rows.filter fun j : Fin l => windowStart μ j ≤ c) Fin.val
    ⟨j, mem_filter.2 ⟨mem, window.1⟩⟩
  simp only [mem_filter, and_imp] at started latest
  have later := windowStart_le μ (latest j mem window.1)
  let flip : Str K := fun i => if i.val = top + c then 1 else 0
  have flipped (β : Str K) (i) : tape (β + flip) i = tape β i + if i = top + c then 1 else 0 := by
    simp only [tape_str, Pi.add_apply, flip]
    split_ifs <;> first | rfl | omega
  refine ⟨flip, fun β c' le => ?_⟩
  rw [← ite_eq_left started.1 (t := if c' = c then (1 : F2) else 0) (e := 0), ← sum_ite_eq' rows top fun _ => _, columnSum,
    columnSum, ← sum_add_distrib]
  refine sum_congr rfl fun i mem => ?_
  have earlier := latest i mem
  simp only [flipped, Fin.ext_iff]
  rcases eq_or_ne i top with rfl | ne
  · split_ifs <;> first | rfl | omega
  · have ne := Fin.val_ne_of_ne ne
    split_ifs <;> first | rfl | omega

/-- The number κ of columns from the window of `first` to that of `last`. -/
def span (μ first last : ℕ) : ℕ := windowStart μ last + 192 - windowStart μ first

theorem Connected.pr_zero (h : Connected μ rows first last) (long : l + bandColumns μ l ≤ K) :
    ((unif (Str K)).pr fun β => AddToZero (tape β) μ rows) ≤ 1 / 2 ^ span μ first last := by
  have inside : windowStart μ last + 192 ≤ bandColumns μ l :=
    Nat.add_le_add_right (windowStart_le μ (Nat.le_sub_one_of_lt last.2)) _
  rw [← pr_all_zero (fun c (β : Str K) => columnSum (tape β) μ rows (windowStart μ first + c))] <;> unfold span
  · exact Law.pr_mono _ fun β zero c lt => zero _ (by omega)
  intro c lt
  obtain ⟨j, mem, window⟩ := h.covers (windowStart μ first + c) (by omega) (by omega)
  obtain ⟨flip, effect⟩ := exists_flip (K := K) mem window (by omega)
  exact ⟨flip, fun β c' le => by simp only [effect β _ (Nat.add_le_add_left le _), Nat.add_left_cancel_iff]⟩

/-! ## Counting by the first and the last row -/

/-- Some connected set of forced rows with these ends adds to zero. -/
def ZeroSum (β : Tape) (μ : ℕ) (forced : Fin l → Bool) (first last : Fin l) : Prop :=
  ∃ rows, (∀ j ∈ rows, forced j) ∧ Connected μ rows first last ∧ AddToZero β μ rows

theorem Connected.insert_ends (h : Connected μ rows first last) : insert first (insert last (rows ∩ Ioo first last)) = rows := by
  obtain ⟨_, _, between, -⟩ := h
  ext j
  have := between j
  simp only [mem_insert, mem_inter, mem_Ioo]
  grind

/-- With r forced rows in between, there are 2^r sets. -/
theorem pr_zeroSum (long : l + bandColumns μ l ≤ K) (forced : Fin l → Bool) (first last : Fin l) :
    ((unif (Str K)).pr fun β => ZeroSum (tape β) μ forced first last) ≤
      2 ^ ((Ioo first last).filter (forced ·)).card / 2 ^ span μ first last := by
  let event (inner : Finset (Fin l)) (β : Str K) :=
    Connected μ (insert first (insert last inner)) first last ∧ AddToZero (tape β) μ (insert first (insert last inner))
  calc _ ≤ (unif (Str K)).pr fun β => ∃ inner ∈ ((Ioo first last).filter (forced ·)).powerset, event inner β := by
        refine Law.pr_mono _ fun β ⟨rows, sub, h, zero⟩ => ⟨rows ∩ Ioo first last, mem_powerset.2 fun j mem => ?_, ?_⟩
        · exact mem_filter.2 ⟨(mem_inter.1 mem).2, sub j (mem_inter.1 mem).1⟩
        · simp only [event, h.insert_ends, h, zero, and_self]
    _ ≤ ((Ioo first last).filter (forced ·)).powerset.card * (1 / 2 ^ span μ first last) := by
        refine Law.pr_exists_mem_le_card_mul _ _ fun inner _ => ?_
        by_cases h : Connected μ (insert first (insert last inner)) first last
        · simpa only [event, h, true_and] using h.pr_zero long
        · simp [event, h]
    _ = _ := by rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]

/-- min(1, 2^(r - κ)) is at most x^(r - κ). -/
theorem le_pow_div_pow {p x : ℝ} {r κ : ℕ} (lo : 1 ≤ x) (hi : x ≤ 2) (one : p ≤ 1) (two : p ≤ 2 ^ r / 2 ^ κ) :
    p ≤ x ^ r / x ^ κ := by
  rcases le_total κ r with many | few
  · exact one.trans ((one_le_div (by positivity)).2 (pow_le_pow_right₀ lo many))
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le few
  rw [pow_add] at two ⊢
  calc _ ≤ _ := two
    _ = 1 / 2 ^ e := by field_simp
    _ ≤ 1 / x ^ e := by gcongr
    _ = _ := by field_simp

/-- The probability of `ZeroSum` if each row is forced according to `force`, and β is a uniform string of `K` bits. -/
def zeroSumChance (K μ : ℕ) (force : Law Bool) (first last : Fin l) : ℝ :=
  (force.iid (Fin l)).ex fun forced => (unif (Str K)).pr fun β => ZeroSum (tape β) μ forced first last

/-- Over F₂, some of a family of dependent rows add to zero. -/
theorem exists_zero_sum {g : ℕ} {G : Fin l → Str g} {forced : Finset (Fin l)} (h : Dependent G forced) :
    ∃ rows ⊆ forced, rows.Nonempty ∧ syndrome rows G = 0 := by
  obtain ⟨a, zero, i, mem, ne⟩ := not_linearIndepOn_finset_iff.1 h
  rw [Complexity.F2.sum_smul_eq] at zero
  exact ⟨_, filter_subset (a · = 1) forced, ⟨i, mem_filter.2 ⟨mem, Complexity.F2.eq_one_of_ne_zero ne⟩⟩, zero⟩

variable {force : Law Bool}

theorem dependent_le_sum : ((unif (Str K)).ex fun β => (chosenRows fun _ => force).pr (Dependent (bandMatrix (tape β) μ l))) ≤
    ∑ last : Fin l, ∑ first ∈ Iic last, zeroSumChance K μ force first last := by
  simp only [zeroSumChance, ← Law.ex_sum, chosenRows, Law.pr_map]
  refine (Law.ex_comm ..).trans_le (Law.ex_mono _ fun forced => le_trans (Law.pr_mono (unif (Str K)) ?_)
    ((Law.pr_exists_le _ _).trans (sum_le_sum fun _ _ => Law.pr_exists_mem_le ..)))
  intro β dependent
  obtain ⟨rows, sub, some, zero⟩ := exists_zero_sum dependent
  obtain ⟨part, sub', first, last, h, zero⟩ := exists_connected some (addToZero_of_syndrome zero)
  exact ⟨last, first, mem_Iic.2 (h.between _ h.first_mem).2, part, fun j mem => (mem_filter.1 (sub (sub' mem))).2, h, zero⟩

/-- Each end must be forced, and each row in between contributes the factor x if it is forced. -/
theorem zeroSumChance_le (long : l + bandColumns μ l ≤ K) {x a : ℝ} (lo : 1 ≤ x) (hi : x ≤ 2) (rare : force.pr (· = true) ≤ a)
    (first last : Fin l) : zeroSumChance K μ force first last ≤
      a ^ ({first, last} : Finset _).card * (1 + a * (x - 1)) ^ (last.val - first - 1) / x ^ span μ first last := by
  let weight (j : Fin l) (b : Bool) : ℝ := if j ∈ Ioo first last then if b then x else 1 else if b then 1 else 0
  have apart : Disjoint {first, last} (Ioo first last) := by simp
  have product (f : Fin l → (Bool → ℝ) → ℝ) : ∏ j ∈ {first, last} ∪ Ioo first last, f j (weight j) =
      (∏ j ∈ {first, last}, f j fun b => if b then 1 else 0) * ∏ j ∈ Ioo first last, f j fun b => if b then x else 1 := by
    rw [prod_union apart]
    congr 1
    · exact prod_congr rfl fun j mem => by simp only [weight, ite_eq_right (disjoint_left.1 apart mem)]
    · exact prod_congr rfl fun j mem => by simp only [weight, ite_eq_left mem]
  calc _ ≤ (force.iid (Fin l)).ex fun forced =>
        (∏ j ∈ {first, last} ∪ Ioo first last, weight j (forced j)) / x ^ span μ first last := by
        refine Law.ex_mono _ fun forced => ?_
        rw [product fun j w => w (forced j), ← prod_filter (s := Ioo first last), prod_const]
        by_cases ends : forced first ∧ forced last
        · rw [prod_eq_one (by simp [ends]), one_mul]
          exact le_pow_div_pow lo hi (Law.pr_le_one _ _) (pr_zeroSum long ..)
        · rw [Law.pr_eq_zero _ fun _ ⟨_, sub, h, _⟩ => ends ⟨sub _ h.first_mem, sub _ h.last_mem⟩]
          exact div_nonneg (mul_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
        rw [Law.ex_div_const, Law.ex_pi_prod_finset, product fun _ w => force.ex w]
        simp only [Law.ex_ite, prod_const, Fin.card_Ioo, mul_one, mul_zero, add_zero]
        have nonneg := force.pr_nonneg (· = true)
        generalize force.pr (· = true) = p at nonneg rare
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ nonneg rare _) (pow_le_pow_left₀ (by nlinarith) (by nlinarith) _)
          (pow_nonneg (by nlinarith) _) (pow_nonneg (nonneg.trans rare) _)

/-! ## Adding up -/

/-- The paper's W, times 2^20. -/
def margin (μ : ℕ) : ℕ := if μ = 0 then 192 * 2 ^ 20 else 184 * 2 ^ 20 - 15 * μ

theorem margin_le (small : μ ≤ 2 ^ 20) (i j : ℕ) : margin μ + μ * j ≤ 2 ^ 20 * span μ i (i + j) := by
  have below : 16 * (μ * (i / 16)) ≤ μ * i := by rw [Nat.mul_left_comm]; gcongr; omega
  have above : μ * i + μ * j ≤ 16 * (μ * ((i + j) / 16)) + 15 * μ := by
    nlinarith [Nat.mul_le_mul_left μ (show i + j ≤ 16 * ((i + j) / 16) + 15 by omega)]
  unfold margin span windowStart
  split
  exacts [by simp [*], by omega]

/-- The sum of q^j over all pairs among `l` rows, where j rows lie between the two. -/
def pairSeries (q : ℝ) (l : ℕ) : ℝ := ∑ last ∈ range l, ∑ first ∈ range last, q ^ (last - first - 1)

theorem pairSeries_eq (q : ℝ) (l : ℕ) : (q - 1) ^ 2 * pairSeries q l = q ^ l - 1 - l * (q - 1) := by
  unfold pairSeries
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [Nat.sub_right_comm l _ 1, sum_range_reflect (q ^ ·)]
    push_cast
    linear_combination (q - 1) * geom_sum_mul q l

/-- **Dependent rows.** The paper's parameter x is 1 / σ^(2^20), so that all exponents are integers. -/
theorem dependent_rows (long : l + bandColumns μ l ≤ K) (small : μ ≤ 2 ^ 20) {σ x a q : ℝ} (pos : 0 < σ) (le_one : σ ≤ 1)
    (hx : x = 1 / σ ^ 2 ^ 20) (le_two : x ≤ 2) (rare : force.pr (· = true) ≤ a) (hq : (1 + a * (x - 1)) * σ ^ μ ≤ q) :
    ((unif (Str K)).ex fun β => (chosenRows fun _ => force).pr (Dependent (bandMatrix (tape β) μ l))) ≤
      l * (a / 2 ^ 192) + a ^ 2 * σ ^ (margin μ + μ) * pairSeries q l := by
  have margins := margin_le small
  generalize 2 ^ 20 = unit at hx margins
  have lo : 1 ≤ x := hx ▸ one_le_one_div (by positivity) (pow_le_one₀ pos.le le_one)
  have nonneg := (force.pr_nonneg _).trans rare
  have growth : 0 ≤ 1 + a * (x - 1) := by nlinarith
  have single (row : Fin l) : zeroSumChance K μ force row row ≤ a / 2 ^ 192 :=
    (zeroSumChance_le long one_le_two le_rfl rare ..).trans (by simp [span])
  have pair {first last : Fin l} (lt : first < last) :
      zeroSumChance K μ force first last ≤ a ^ 2 * σ ^ (margin μ + μ) * q ^ (last.val - first - 1) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (show first.val < last from lt)
    refine (zeroSumChance_le long lo le_two rare ..).trans ?_
    rw [card_pair lt.ne, show last.val - first - 1 = j by omega]
    calc _ = a ^ 2 * (1 + a * (x - 1)) ^ j * σ ^ (unit * span μ first last) := by
          nth_rw 2 [hx]
          rw [pow_mul, one_div_pow, div_div_eq_mul_div, div_one]
      _ ≤ a ^ 2 * (1 + a * (x - 1)) ^ j * σ ^ (margin μ + μ * (j + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le le_one (hj ▸ margins first (j + 1))) (by positivity)
      _ = a ^ 2 * σ ^ (margin μ + μ) * ((1 + a * (x - 1)) * σ ^ μ) ^ j := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ last : Fin l, (a / 2 ^ 192 + ∑ first ∈ range last, a ^ 2 * σ ^ (margin μ + μ) * q ^ (last.val - first - 1)) := by
        refine dependent_le_sum.trans (sum_le_sum fun last _ => ?_)
        rw [Iic_eq_cons_Iio, sum_cons, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, sum_map]
        exact add_le_add (single last) (sum_le_sum fun first mem => pair (mem_Iio.1 mem))
    _ = _ := by
        rw [pairSeries, sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
        simp [mul_sum]

end ConstantNoise.Compression
