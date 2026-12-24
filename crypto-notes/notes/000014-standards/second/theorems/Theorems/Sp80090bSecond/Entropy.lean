import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Standards.Sp80090a.Lemmas
import Standards.Sp80090bSecond
import Theorems.Basic

/-! # SP 800-90B, second text: entropy and conditioning -/
namespace Standards.Sp80090bSecond
open Finset Real
variable {A : Type} [Fintype A] [Nonempty A] {p : A → ℝ} {n r c : ℕ}

/-! ## 2.1 Min-entropy -/

def IsDistribution (p : A → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def p_max (p : A → ℝ) : ℝ := univ.sup' univ_nonempty p

noncomputable def minEntropy (p : A → ℝ) : ℝ := -logb 2 (p_max p)

theorem inv_card_le (hp : IsDistribution p) : (Fintype.card A : ℝ)⁻¹ ≤ p_max p := by
  have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀' this, ← hp.2, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ => le_sup' p (mem_univ x)

theorem p_max_pos (hp : IsDistribution p) : 0 < p_max p :=
  lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast Fintype.card_pos)) (inv_card_le hp)

theorem two_rpow_neg (hp : IsDistribution p) : (2 : ℝ) ^ (-minEntropy p) = p_max p := by
  rw [minEntropy, neg_neg, rpow_logb (by norm_num) (by norm_num) (p_max_pos hp)]

/-- The first form, where a symbol of probability 0 stands for `∞`. -/
theorem minEntropy_isLeast (hp : IsDistribution p) :
    IsLeast {h | ∃ x, p x ≠ 0 ∧ h = -logb 2 (p x)} (minEntropy p) := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup' univ_nonempty p
  refine ⟨⟨x, hx ▸ (p_max_pos hp).ne', by rw [minEntropy, p_max, hx]⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact neg_le_neg (logb_le_logb_of_le (by norm_num) ((hp.1 y).lt_of_ne' hy) (le_sup' p (mem_univ y)))

theorem le_two_rpow (hp : IsDistribution p) (x : A) : p x ≤ 2 ^ (-minEntropy p) :=
  two_rpow_neg hp ▸ le_sup' p (mem_univ x)

theorem minEntropy_le (hp : IsDistribution p) : minEntropy p ≤ logb 2 (Fintype.card A) := by
  rw [minEntropy, neg_le, ← logb_inv]
  exact logb_le_logb_of_le (by norm_num) (inv_pos.2 (by exact_mod_cast Fintype.card_pos)) (inv_card_le hp)

theorem minEntropy_uniform : minEntropy (fun _ : A => (1 / Fintype.card A : ℝ)) = logb 2 (Fintype.card A) := by
  simp [minEntropy, p_max]

/-! ## 3.1.4.1 The datasets -/

omit [Fintype A] [Nonempty A] in
theorem rowDataset_eq (M : Matrix A r c) : rowDataset M = M.flatten := by
  ext k h; simp [rowDataset]

omit [Fintype A] [Nonempty A] in
theorem columnDataset_eq (M : Matrix A r c) :
    columnDataset M = rowDataset (.ofFn fun j => .ofFn fun i => M[i][j] : Matrix A c r) := by
  ext k h; simp [rowDataset, columnDataset]

/-! ## 3.1.5 Entropy after conditioning -/

/-- 3.1.5.1.2. The exponent `n_in - n` is an integer, which can be negative. -/
noncomputable def Output_Entropy (n_in n_out nw : ℕ) (h_in : ℝ) : ℝ :=
  -- 1.
  let P_high := (2 : ℝ) ^ (-h_in)
  let P_low := (1 - P_high) / (2 ^ n_in - 1)
  -- 2.
  let n := min n_out nw
  -- 3.
  let ψ := 2 ^ (n_in - n : ℤ) * P_low + P_high
  -- 4.
  let U := 2 ^ (n_in - n : ℤ) + √(2 * n * 2 ^ (n_in - n : ℤ) * log 2)
  -- 5.
  let ω := U * P_low;
  -- 6.
  -logb 2 (max ψ ω)

/-- Footnote 4. -/
noncomputable def k_α (m n α : ℝ) : ℝ := m / n + α * √(2 * (m / n) * log n)

theorem U_eq (n_in n : ℕ) :
    2 ^ (n_in - n : ℤ) + √(2 * n * 2 ^ (n_in - n : ℤ) * log 2) = k_α (2 ^ n_in) (2 ^ n) 1 := by
  simp only [k_α, zpow_sub₀ (two_ne_zero' ℝ), zpow_natCast, log_pow, one_mul]; congr 2; ring

/-- 3.1.5: the entropy of the output is at most `h_in`. -/
theorem Output_Entropy_le {n_in : ℕ} (n_out nw : ℕ) {h : ℝ} (hn : 0 < n_in) (hh : 0 ≤ h) :
    Output_Entropy n_in n_out nw h ≤ h := by
  have h1 : (2 : ℝ) ^ (-h) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h2 : (1 : ℝ) < 2 ^ n_in := one_lt_pow₀ (by norm_num) hn.ne'
  have h3 : 0 ≤ (1 - (2 : ℝ) ^ (-h)) / (2 ^ n_in - 1) := div_nonneg (by linarith) (by linarith)
  rw [Output_Entropy, neg_le]
  refine (logb_rpow (b := 2) (x := -h) (by norm_num) (by norm_num)).ge.trans ?_
  exact logb_le_logb_of_le (by norm_num) (by positivity) (le_max_of_le_left (le_add_of_nonneg_left (by positivity)))

/-- The value for an input with full entropy. -/
theorem Output_Entropy_full {n_in : ℕ} (n : ℕ) (hn : 0 < n_in) : Output_Entropy n_in n n n_in =
    n_in - logb 2 (2 ^ (n_in - n : ℤ) + max 1 √(2 * n * 2 ^ (n_in - n : ℤ) * log 2)) := by
  have h2 : (1 : ℝ) < 2 ^ n_in := one_lt_pow₀ (by norm_num) hn.ne'
  have e : (2 : ℝ) ^ (-(n_in : ℝ)) = (2 ^ n_in)⁻¹ := by rw [rpow_neg (by norm_num), rpow_natCast]
  have low : (1 - ((2 : ℝ) ^ n_in)⁻¹) / (2 ^ n_in - 1) = (2 ^ n_in)⁻¹ := by
    have : (2 : ℝ) ^ n_in - 1 ≠ 0 := by linarith
    field_simp
  simp only [Output_Entropy, e, low, min_self]
  rw [← add_one_mul, ← max_mul_of_nonneg _ _ (by positivity), max_add_add_left, logb_mul (by positivity) (by positivity)]
  simp [logb_pow]; ring

theorem Vetted.nw_eq (f : Vetted) : f.nw = f.n_out := by cases f <;> rfl

/-- Figure 3: the conditioning component as the assessment sees it. It takes `w` samples of `n` bits. -/
inductive Conditioning
  | absent
  | vetted (f : Vetted) (w kept : ℕ)
  | other (w n_out nw : ℕ) (h' : ℝ)

/-- 3.1.5: the entropy of an output, for samples of `n` bits with entropy `h`. -/
noncomputable def Conditioning.h_out (n : ℕ) (h : ℝ) : Conditioning → ℝ
  | absent => h
  | vetted f w kept => truncatedEntropy (Output_Entropy (n_in w n) f.n_out f.nw (h_in w h)) f.n_out kept
  | other w n_out nw h' => nonVettedEntropy (Output_Entropy (n_in w n) n_out nw (h_in w h)) n_out h'

theorem other_lt (n w : ℕ) {n_out : ℕ} (nw : ℕ) (h h' : ℝ) (hn : 0 < n_out) :
    (Conditioning.other w n_out nw h').h_out n h < n_out := by
  have : (0 : ℝ) < n_out := by exact_mod_cast hn
  exact lt_of_le_of_lt ((min_le_right ..).trans (min_le_left ..)) (by push_cast; linarith)

open Classical in
/-- Figure 2. `estimate` is the method of Section 6.1 or 6.2 on the track taken. `none`: validation fails. -/
noncomputable def assessment [DecidableEq A] (estimate : List A → ℝ) (H_I : ℝ) (M : Matrix A 1000 1000) (n : ℕ)
    (C : Conditioning) : Option ℝ :=
  if SanityCheck.Fails ((2 : ℝ) ^ (-H_I)) M then none
  else (restartEstimate (estimate (rowDataset M)) (estimate (columnDataset M)) H_I).map (C.h_out n)

omit [Fintype A] [Nonempty A] in
/-- Without conditioning, the assessment lies between `H_I / 2` and `H_I`. -/
theorem assessment_absent [DecidableEq A] {estimate : List A → ℝ} {H_I H : ℝ} {M n} (h0 : 0 ≤ H_I)
    (e : assessment estimate H_I M n .absent = some H) : H_I / 2 ≤ H ∧ H ≤ H_I := by
  unfold assessment restartEstimate at e
  split_ifs at e with _ h <;> cases e
  simp only [Nat.cast_ofNat, not_lt, le_min_iff] at h
  simp [Conditioning.h_out, h, h0]

/-! ## D The cost of guessing. `p j` is the text's `p_(j+1)`. -/

noncomputable def W (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ range (k - 1), (j + 1) * p j + k * (1 - ∑ j ∈ range (k - 1), p j)) / ∑ j ∈ range k, p j

theorem W_one (p : ℕ → ℝ) : W p 1 = 1 / p 0 := by simp [W]

theorem W_eq (p : ℕ → ℝ) (k : ℕ) :
    W p (k + 1) = (∑ i ∈ range (k + 1), (1 - ∑ j ∈ range i, p j)) / ∑ j ∈ range (k + 1), p j := by
  rw [W, Nat.add_sub_cancel]; congr 1
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ _ (k + 1), ← ih]; simp only [sum_range_succ]; push_cast; ring

/-- With `S` the sum of the first `k` probabilities, the numerator is at least `S (1 / p₁ + 1) / 2`. -/
theorem le_W {p : ℕ → ℝ} {k : ℕ} (h0 : 0 < p 0) (nonneg : ∀ j, 0 ≤ p j) (le : ∀ j, p j ≤ p 0)
    (sum : ∑ j ∈ range (k + 1), p j ≤ 1) : 1 / (2 * p 0) + 1 / 2 ≤ W p (k + 1) := by
  have key (m : ℕ) (hm : ∑ j ∈ range m, p j ≤ 1) :
      (∑ j ∈ range m, p j) * (2 - ∑ j ∈ range m, p j + p 0) ≤ 2 * p 0 * ∑ i ∈ range m, (1 - ∑ j ∈ range i, p j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ] at hm
      have := ih (by linarith [nonneg m])
      simp only [sum_range_succ]
      nlinarith [mul_nonneg (sub_nonneg.2 (le m)) (sub_nonneg.2 hm), mul_nonneg (sub_nonneg.2 (le m)) (nonneg m)]
  have pos : 0 < ∑ j ∈ range (k + 1), p j := by
    rw [sum_range_succ']; exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => nonneg _) h0
  rw [W_eq, le_div_iff₀ pos, ← mul_le_mul_iff_right₀ (show 0 < 2 * p 0 by positivity)]
  refine le_trans ?_ (key _ sum)
  field_simp
  nlinarith

/-! ## E The narrowest internal width -/

/-- The output depends on the input through `nw` bits. -/
def Narrows {X Y : Type} (nw : ℕ) (f : X → Y) : Prop := ∃ (g : X → Vector Bool nw) (h : Vector Bool nw → Y), f = h ∘ g

theorem Narrows.card {X Y : Type} {nw : ℕ} {f : X → Y} (h : Narrows nw f) : (Set.range f).encard ≤ (2 ^ nw : ℕ) := by
  obtain ⟨g, h, rfl⟩ := h
  let k (x : Fin nw → Bool) : Y := h (.ofFn x)
  have : Set.range (h ∘ g) ⊆ k '' Set.univ := by
    rintro _ ⟨x, rfl⟩; exact ⟨fun i => (g x)[i], trivial, by simp [k]⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_image_le ..).trans ?_)
  simp

theorem Example.narrows_F : Narrows 64 fun X : {X : Bits // len(X) < 2 ^ 64} => Example.F X.1 X.2 :=
  ⟨fun X => h₁ X.1 X.2, fun h => MSB 128 (Fips180.SHA256 (h ++ h) (by simp)), rfl⟩

theorem Example.narrows_f : Narrows 160 Example.f :=
  ⟨fun x => Fips180.SHA1 x, (· ++ (#v[0, 1] : Vector Bool 2)), rfl⟩

/-! ## F CBC-MAC in the words of the steps -/

theorem CBC_MAC_eq (E : Vector Bool n → Vector Bool n) (w : ℕ) (X : Vector Bool (n * w)) :
    CBC_MAC E w X = (List.finRange w).foldl (fun V (i : Fin w) => E (V ^^^ first n (X.toList.drop (n * i)) (by
      have := Nat.mul_le_mul_left n i.isLt; simp [Nat.mul_succ] at *; omega))) (zeros n) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [CBC_MAC, ih, List.finRange_succ_last, List.foldl_append, List.foldl_map]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 2
    · congr 1; funext V i; congr 2; ext j hj
      simp
    · ext j hj; simp [Nat.mul_succ]

/-! ## 6.4 A ranking is a permutation -/

theorem IsRanking.bijective {contribution : Vector ℝ n} {place} (h : IsRanking contribution place) :
    Function.Bijective fun i : Fin n => place[i] :=
  Finite.surjective_iff_bijective.1 fun a => let ⟨i, hi, e⟩ := Vector.mem_iff_getElem.1 (h.1 a); ⟨⟨i, hi⟩, e⟩

/-- Step 2a: no bit that is left in `M` contributes more than the one chosen. -/
theorem isRanking_iff (contribution : Vector ℝ n) (place : Vector (Fin n) n) : IsRanking contribution place ↔
    ∀ i : Fin n, let M := {a | ∀ j < i, place[j] ≠ a}
      place[i] ∈ M ∧ ∀ a ∈ M, contribution[a] ≤ contribution[place[i]] := by
  constructor
  · intro h i
    refine ⟨fun j hj e => hj.ne (h.bijective.1 e), fun a ha => ?_⟩
    obtain ⟨j, rfl⟩ := h.bijective.2 a
    exact h.2 i j (not_lt.1 fun hj => ha j hj rfl)
  · intro h
    have inj : Function.Injective fun i : Fin n => place[i] := fun i j e =>
      (lt_trichotomy i j).elim (fun l => absurd e ((h j).1 i l)) (·.elim id fun l => absurd e.symm ((h i).1 j l))
    refine ⟨fun a => ?_, fun i j l => (h i).2 _ fun k hk e => (hk.trans_le l).ne (inj e)⟩
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 inj) a
    exact Vector.getElem_mem _

end Standards.Sp80090bSecond
