import LovaszSchrijver.Cells.Reweighting

/-!
# Removing a few rows or columns (Lemma 4.8)

A failure of a linear line is the corner of a rectangle of failures, whose sides are prefixes in the order of some
function `b`. After a few elements have been removed, the prefix of each survivor is dense in its cell and meets every
cell of a large subcube.

This follows from reweighting one function `f`, which falls off so steeply with `b` that only the prefix of `y` has
values comparable to `f y`. We remove the elements whose weight is not 1.
-/

noncomputable section

namespace LSLowerBound
open Finset

/-- What removal achieves in the cell `σ`, where `S i` is the set of elements that survive the first `i` of the functions
`b 0, …, b (m - 1)`. The prefix of `y` consists of the `y'` in `S i` with `b i y' ≤ b i y`. -/
structure Pruned {ι Y : Type} (cell : (ι → Bool) → Law Y) (k : ℕ) (θ : ℝ) (m : ℕ) (b : ℕ → Y → ℝ) (S : ℕ → Set Y)
    (σ : ι → Bool) : Prop where
  /-- Some element survives to the end. -/
  start : ∃ y ∈ (cell σ).support, y ∈ S m
  /-- The prefix of a survivor is dense in its cell. -/
  dense : ∀ i < m, ∀ y ∈ (cell σ).support, y ∈ S (i + 1) → θ ≤ (cell σ).pr fun y' => y' ∈ S i ∧ b i y' ≤ b i y
  /-- The prefix of a survivor meets every cell of a subcube around `σ` that fixes at most `k` coordinates. -/
  subcube : ∀ i < m, ∀ y ∈ (cell σ).support, y ∈ S (i + 1) → ∃ U : Finset ι, #U ≤ k ∧
    ∀ τ, (∀ e ∈ U, τ e = σ e) → ∃ y' ∈ (cell τ).support, y' ∈ S i ∧ b i y' ≤ b i y

variable {ι Ω Y : Type} {k : ℕ}

/-- A function on `S` that drops by more than a factor `Λ` whenever `b` increases. -/
theorem exists_steep [Finite Y] (S : Set Y) (b : Y → ℝ) (Λ : ℝ) :
    ∃ f : Y → ℝ, (∀ y, 0 ≤ f y) ∧ ∀ y ∈ S, ∀ y', f y ≤ Λ * f y' → y' ∈ S ∧ b y' ≤ b y := by
  classical
  have := Fintype.ofFinite Y
  have base : 1 ≤ |Λ| + 1 := by linarith [abs_nonneg Λ]
  let rank (y : Y) := #{z | b y < b z}
  refine ⟨fun y => if y ∈ S then (|Λ| + 1) ^ rank y else 0, fun y => ?_, fun y hy y' le => ?_⟩
  · exact ite_nonneg (by positivity) le_rfl
  by_cases hy' : y' ∈ S <;> simp only [hy, hy', ite_true, ite_false, mul_zero] at le
  · refine ⟨hy', not_lt.1 fun lt => le.not_gt ?_⟩
    have drop : rank y' < rank y := card_lt_card
      ⟨fun z hz => by simpa using lt.trans (mem_filter.1 hz).2, fun sub => by simpa [lt] using @sub y'⟩
    calc _ < (|Λ| + 1) * (|Λ| + 1) ^ rank y' := mul_lt_mul_of_pos_right (by linarith [le_abs_self Λ]) (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ base drop
  · exact absurd le (not_le.2 (by positivity))

/-- A flat function is comparable to its mean on a sizeable part of the cell. -/
theorem Flat.often_large {M : ℝ} {C : Law Y} {v : Y → ℝ} (flat : Flat M C v) (hM : 4 ≤ M) (hv : ∀ y, 0 ≤ v y) :
    1 / M ^ 50 ≤ C.pr fun y => C.ex v ≤ 4 * v y := by
  have pos : 0 < M := by linarith
  rcases (C.ex_nonneg v hv).eq_or_lt with zero | mean
  · rw [C.pr_eq_one fun y => by linarith [hv y]]
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by linarith))
  have split : C.ex v ≤ C.ex v / 4 + M ^ 45 * C.ex v * (C.pr fun y => C.ex v ≤ 4 * v y) + spikes C v (M ^ 45) := by
    rw [C.pr_eq, ← C.ex_const_mul _ fun y => ite _ _ _, ← C.ex_const (C.ex v / 4), spikes, ← C.ex_add, ← C.ex_add]
    have : 0 < M ^ 45 * C.ex v := by positivity
    exact C.ex_mono fun y => by split_ifs <;> linarith
  have few : spikes C v (M ^ 45) ≤ C.ex v / 4 := le_trans flat (by gcongr)
  have half : 1 / 2 ≤ M ^ 45 * C.pr fun y => C.ex v ≤ 4 * v y := le_of_mul_le_mul_left (by linarith) mean
  have large : 2 ≤ M ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul large half (by norm_num) (by positivity)]

variable [Fintype ι]

/-- A conical junta stays large on the subcube of its heaviest piece. -/
theorem ConicalJunta.exists_heavy_subcube {J : (ι → Bool) → ℝ} (h : ConicalJunta k J) (σ : ι → Bool) :
    ∃ U : Finset ι, #U ≤ k ∧ ∀ τ, (∀ e ∈ U, τ e = σ e) → J σ ≤ #(narrow ι k) * J τ := by
  obtain ⟨p, depends, nonneg, total⟩ := h.exists_pieces
  obtain ⟨U, hU, heaviest⟩ := exists_max_image (narrow ι k) (p · σ) ⟨∅, by simp⟩
  refine ⟨U, mem_narrow.1 hU, fun τ agree => ?_⟩
  rw [total σ, total τ, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun U' hU' => (heaviest U' hU').trans <|
    (depends U agree).ge.trans (single_le_sum (fun U _ => nonneg U τ) hU)

variable [Finite Ω] [Nonempty Ω] [Finite Y] [Nonempty Y] {cell : Ω → (ι → Bool) → Law Y} {ε : ℝ}

/-- The set `P` has density at least `θ` in the cell `σ`, and meets every cell of a large subcube around `σ`. -/
def Thick (cell : (ι → Bool) → Law Y) (k : ℕ) (θ : ℝ) (σ : ι → Bool) (P : Y → Prop) : Prop :=
  θ ≤ (cell σ).pr P ∧ ∃ U : Finset ι, #U ≤ k ∧ ∀ τ, (∀ e ∈ U, τ e = σ e) → ∃ y ∈ (cell τ).support, P y

/-- Removal for one function `b`: in almost every cell, the prefixes of all the elements that are kept are thick. -/
theorem IsCellSystem.remove_once (h : IsCellSystem cell k ε) {M : ℝ} (hM : 100 ≤ M) (hε : ε ≤ 1 / M ^ 100) (S : Set Y)
    (b : Y → ℝ) : ∃ kept : Set Y, (unif Y).pr (· ∉ kept) ≤ 1 / M ∧ ∀ σ, ((unif Ω).pr fun ω =>
      ¬∀ y ∈ (cell ω σ).support, y ∈ S ∩ kept → Thick (cell ω) k (1 / M ^ 50) σ fun y' => y' ∈ S ∧ b y' ≤ b y) ≤ 2 / M := by
  obtain ⟨size, hsize⟩ := Finite.exists_le fun c : Ω × (ι → Bool) × Y => ((cell c.1 c.2.1).mass c.2.2)⁻¹
  have N0 : (0 : ℝ) ≤ #(narrow ι k) := Nat.cast_nonneg _
  obtain ⟨f, f0, steep⟩ := exists_steep S b (size * (4 + 2 * #(narrow ι k)))
  obtain ⟨π, J, π0, π1, few, junta, below, likely⟩ :=
    h.reweighting (fun _ : Unit => f) (fun _ => M) (fun _ => f0) (fun _ => hM) fun _ => hε
  have v0 (y : Y) : 0 ≤ f y * π y := mul_nonneg (f0 y) (π0 y)
  refine ⟨{y | π y = 1}, by simpa using few, fun σ => le_trans (Law.pr_mono _ fun ω => mt ?_) (likely () σ)⟩
  rintro ⟨flat, near⟩ y mem ⟨hy, kept : π y = 1⟩
  -- The mean is comparable to `f y`, so only the prefix of `y` has values comparable to the mean.
  have prefix_of (y' : Y) (large : ((cell ω σ).ex fun y => f y * π y) ≤ (4 + 2 * #(narrow ι k)) * (f y' * π y')) :
      y' ∈ S ∧ b y' ≤ b y := by
    have mass := Law.mass_pos mem
    refine steep y hy y' ?_
    calc f y ≤ ((cell ω σ).mass y)⁻¹ * (cell ω σ).ex fun y => f y * π y :=
          (le_inv_mul_iff₀ mass).2 (by simpa [kept] using (cell ω σ).mass_mul_le_ex v0 y)
      _ ≤ size * ((4 + 2 * #(narrow ι k)) * f y') :=
          mul_le_mul (hsize (ω, σ, y))
            (large.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (f0 y') (π1 y')) (by positivity)))
            (Law.ex_nonneg _ _ v0) ((inv_pos.2 mass).le.trans (hsize (ω, σ, y)))
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨(flat.often_large (by linarith) v0).trans (Law.pr_mono _ fun y' large => prefix_of y' ?_), ?_⟩
  · linarith [mul_nonneg N0 (v0 y')]
  obtain ⟨U, hU, heavy⟩ := (junta () ω).exists_heavy_subcube σ
  refine ⟨U, hU, fun τ agree => ?_⟩
  obtain ⟨y', mem', above⟩ := (cell ω τ).exists_mem_ex_le fun y => f y * π y
  have slack := mul_le_of_le_one_left ((junta () ω).nonneg σ) ((div_le_one (by linarith)).2 (by linarith) : 4 / M ≤ 1)
  exact ⟨y', mem', prefix_of y' (by
    linarith [heavy τ agree, mul_le_mul_of_nonneg_left ((below () ω τ).trans above) N0, v0 y'])⟩

/-- The elements that survive `i` rounds, if round `i` keeps `kept i S` out of the set `S` that it starts from. -/
def survivors (kept : ℕ → Set Y → Set Y) : ℕ → Set Y
  | 0 => Set.univ
  | i + 1 => survivors kept i ∩ kept i (survivors kept i)

/-- **Removal** (Lemma 4.8), applied to each of the functions in turn. -/
theorem IsCellSystem.removal (h : IsCellSystem cell k ε) {M : ℝ} (hM : 100 ≤ M) (hε : ε ≤ 1 / (M ^ 3) ^ 100) {m : ℕ}
    (hm : m ≤ M) (b : ℕ → Y → ℝ) : ∃ S : ℕ → Set Y, Antitone S ∧
      ∀ σ, ((unif Ω).pr fun ω => ¬Pruned (cell ω) k (1 / M ^ 150) m b S σ) ≤ 1 / M := by
  have pos : 0 < M := by linarith
  choose kept few thick using fun i S => h.remove_once (hM.trans (le_self_pow₀ (by linarith) three_ne_zero)) hε S (b i)
  rw [show (M ^ 3) ^ 50 = M ^ 150 by ring] at thick
  refine ⟨survivors kept, antitone_nat_of_succ_le fun _ => Set.inter_subset_left, fun σ => ?_⟩
  have removed (i : ℕ) : (unif Y).pr (· ∉ survivors kept i) ≤ i * (1 / M ^ 3) := by
    induction i with
    | zero => simp [survivors]
    | succ i ih =>
      exact (Law.pr_le_add _ fun y => not_and_or.1).trans ((add_le_add ih (few i _)).trans_eq (by push_cast; ring))
  have wiped : ((unif Ω).pr fun ω => ¬∃ y ∈ (cell ω σ).support, y ∈ survivors kept m) ≤ m * (1 / M ^ 3) :=
    (Law.pr_le_ex _ (fun ω => (cell ω σ).pr_nonneg (· ∉ survivors kept m)) fun ω none =>
      (Law.pr_eq_one_iff.2 fun y mem hy => none ⟨y, mem, hy⟩).ge).trans ((h.unbiased σ _).trans_le (removed m))
  have thin := (unif Ω).pr_exists_mem_le_card_mul (range m) fun i _ => thick i (survivors kept i) σ
  refine (Law.pr_le_add _ fun ω bad => ?_).trans ((add_le_add wiped thin).trans ?_)
  · by_contra! good
    exact bad ⟨good.1, fun i hi y mem hy => (good.2 i (mem_range.2 hi) y mem hy).1,
      fun i hi y mem hy => (good.2 i (mem_range.2 hi) y mem hy).2⟩
  · calc _ = 3 * m / M ^ 3 := by rw [card_range]; ring
      _ ≤ M * M / M ^ 3 := by gcongr; linarith
      _ = 1 / M := by field_simp

end LSLowerBound
