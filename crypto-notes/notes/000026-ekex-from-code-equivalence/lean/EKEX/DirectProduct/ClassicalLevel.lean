import EKEX.DirectProduct.QuantumLevel
import EKEX.DirectProduct.TableNumbers

/-! # Lists of guesses against a batch of eKEX -/

noncomputable section
namespace EKEX.RunModel.OfEKEX
open Finset Tails Table
variable {P : Protocol} {R : RunModel P} {O : Observers} {U V scale : ℝ} {guesses : P.Messages → Law (List P.String)} (N : R.OfEKEX O)
include N

theorem nearness_eq (c : ℕ) : R.nearness c = ((1 - below 302 500000 (181 - c)) / 2 : ℚ) := by
  rw [Rat.cast_div, ← pr_ge (by decide) (by omega), Layout.nearness, N.size, N.degree]
  norm_num

theorem sqrt_nearness_le (c : ℕ) : √(R.nearness c) ≤ near c := by
  have upTo (d : ℕ) (x : ℚ) (le : c ≤ d) (computed : 0 ≤ x ∧ (1 - below 302 500000 (181 - d)) / 2 ≤ x ^ 2) : √(R.nearness c) ≤ x := by
    refine (Real.sqrt_le_sqrt ((R.nearness_mono le).trans ?_)).trans_eq (Real.sqrt_sq (Rat.cast_nonneg.mpr computed.1))
    rw [N.nearness_eq, ← Rat.cast_pow, Rat.cast_le]
    exact computed.2
  unfold near
  split_ifs with h h h
  iterate 3 exact upTo _ _ h (by decide +kernel)
  refine (Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right (Law.pr_le_one _ _) zero_le_two).trans ?_)).trans_eq (Real.sqrt_sq ?_) <;> norm_num

/-- The potential deals with the usual patterns, and replacement with the others. -/
theorem guesses_le_of_table (A : O.AmplifiesCounts guesses 280 U V) (hU : 2 ^ 80 ≤ U) (hV : 2 ^ 135 ≤ V)
    (short : ∀ m, ∀ l ∈ (guesses m).support, l.length ≤ scale * 2 ^ 133) (nonneg : 0 ≤ scale) (one : scale ≤ 1)
    {τ k : ℚ} {range finest : ℕ} {gaps : List ℕ} (table : Suffices (rates τ k range finest) gaps) (inRange : 1 ≤ scale * range)
    (leaks : leak 0.00101 (0.00059 / 2 ^ 154) U V ≤ τ) (size : 2.14 * (0.00059 / 2 ^ 154 * U) ≤ k * √scale)
    (hτ : (τ : ℝ) ≤ 0.0038) (hk : (k : ℝ) ≤ 1.4 / 2 ^ 20) :
    (P.batch.ex fun B => if P.Accepts B then (guesses B.messages).pr (B.bobString ∈ ·) else 0) ≤ 0.98 * scale / 2 ^ 32 := by
  classical
  have hides := N.hides hU hV
  refine N.le_of_balanced_mul_le (by positivity) ((R.ex_accepted_le (p := fun y => (guesses y.1).pr (y.2 ∈ ·))
    (bound := fun S => scale * (2 ^ 133 * (1 / 2 + 0.003) ^ #S + 200 / 2 ^ 32 * (unif P.String).pr (R.Unusual S) +
      (0.413 + 0.487 * if #S < 280 then 1 else 0) / 2 ^ 32)) N.impartial N.exists_balanced fun π views => ?_).trans ?_)
  swap
  · refine (Law.ex_mono _ fun v => (ite_le_sup _ _ _).trans (sup_le le_rfl ?_)).trans ?_
    · have := (unif P.String).pr_nonneg (R.Unusual {i | v i = .hidden})
      split_ifs <;> positivity
    simp only [Law.ex_const_mul, Law.ex_add, Law.ex_div_const, Law.ex_const]
    rw [← Law.pr_eq]
    rw [show 0.449 * (0.98 * scale / 2 ^ 32) = scale * (0.449 * 0.98 / 2 ^ 32) by ring]
    refine mul_le_mul_of_nonneg_left ?_ nonneg
    linarith [N.guessing_roughly (r := 1 / 2 + 0.003) (by norm_num) (by norm_num), N.unusual, N.few_hidden]
  have unusual := hides.guesses_le (ε := 0.001) (τ' := 0.003) (n := 22) (j := 200) (by norm_num) (by linarith) (by simp [N.firstDegree])
    (by simp [N.balance, N.degree]) A short (by positivity) (by linarith) (by decide) (by simp [N.runs]) π views (R.Unusual π.hidden)
    fun a b same => or_congr_right (exists₂_congr fun g x => by
      rw [filter_congr (q := fun j => R.half j = g ∧ j ∉ π.hidden ∧ b j = x) fun j _ =>
        and_congr_right fun _ => and_congr_right fun out => by rw [same j out]])
  have replacement : Pattern.guessBound (scale * 2 ^ 133) (scale * 2 ^ 133) (2 * 0.003) 0.003
      (0.29 * (0.00059 / 2 ^ 154 * U) ^ 2 / 0.001) 22 200 ≤ scale * (200 / 2 ^ 32) := by
    have square := pow_le_pow_left₀ (by linarith) (size.trans (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))) 2
    rw [mul_pow _ √scale, Real.sq_sqrt nonneg] at square
    unfold Pattern.guessBound
    ring_nf
    linarith only [square, nonneg]
  have usual : ((unif P.String).ex fun a =>
      if R.Unusual π.hidden a then 0 else π.value ∅ ∅ views (fun y => (guesses y.1).pr (y.2 ∈ ·)) a) ≤
        scale * ((0.413 + 0.487 * if #π.hidden < 280 then 1 else 0) / 2 ^ 32) := by
    clear unusual replacement
    by_cases rare : #π.hidden < 250 ∨ ∃ g, 191 ≤ #{j ∈ π.hidden | R.half j = g}
    · exact Law.ex_le_const _ fun a => (ite_eq_left (Or.inl rare)).trans_le (by split_ifs <;> positivity)
    have even (a) : R.Unusual π.hidden a ↔ ¬R.Even π.hidden 114 a := by
      rw [Unusual, or_iff_right rare]
      simp only [Layout.Even, not_forall, not_le]
      rfl
    simp only [even, ite_not]
    rw [not_or, not_exists] at rare
    obtain ⟨depth, coarse, fewer, more⟩ := table
    have most : (((rates τ k range finest).q : ℚ) : ℝ) = 2 ^ 133 := by simp [rates]
    obtain ⟨Z, bounded, above⟩ := hides.potential_le (scale := scale) (rates τ k range finest) A (by rwa [most])
      (by rw [most]; linarith) inRange leaks size
      (by rw [N.nearness_eq]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left
        (Rat.cast_le.mpr (show (1 / 2 ^ 20 : ℚ) ≤ _ by decide +kernel)) (by positivity)))
      N.sqrt_nearness_le N.degree.symm π (fun g => Nat.le_of_lt_succ (not_le.mp (rare.2 g))) gaps 0 (by omega)
      (by rw [N.firstDegree, N.size, N.degree, show (rates τ k range finest).M = 114 from rfl]; omega)
    generalize (rates τ k range finest).finest + gaps.sum = e at coarse fewer more bounded
    generalize (rates τ k range finest).potentials gaps 0 = entries at fewer more above
    have positions (i : ℕ) (b : ℝ) (enough : i ≤ #π.hidden) (few : i ≤ 280) (lt : e < i)
        (entry : (entries.getD i 0 : ℝ) ≤ 0.99 * b * (i - e : ℕ) * 2 ^ 28) : ((unif P.String).ex fun a =>
          if R.Even π.hidden 114 a then π.value ∅ ∅ views (fun y => (guesses y.1).pr (y.2 ∈ ·)) a else 0) ≤ scale * (b / 2 ^ 32) := by
      obtain ⟨J, hidden, rfl⟩ := exists_subset_card_eq enough
      refine le_of_mul_le_mul_left ((Pattern.ex_value_le_potential (d := #J - e) (by simp [N.balance, N.degree]) hidden (by omega)).trans
        ((bounded ∅ views J hidden le_rfl few).trans ((above.2 _ few).trans ?_))) (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
      linarith only [mul_le_mul_of_nonneg_left entry nonneg]
    rw [← Nat.cast_le (α := ℝ)] at fewer more
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at fewer more
    split_ifs with small
    · exact positions 250 _ (by omega) (by decide) coarse (by linarith only [fewer])
    · exact positions 280 _ (by omega) le_rfl (by omega) (by linarith only [more])
  refine le_trans ?_ ((add_le_add unusual usual).trans ?_)
  · rw [← Law.ex_add]
    exact Law.ex_mono _ fun a => by split_ifs <;> simp
  · linarith only [mul_le_mul_of_nonneg_left replacement ((unif P.String).pr_nonneg (R.Unusual π.hidden))]

/-- **Classical guesses.** With λ 2¹³³ guesses and about 2¹⁴⁴ λ gates, a guess is right with probability below λ / 2³². -/
theorem guesses_le (A : O.AmplifiesCounts guesses 280 U V) (inRange : 1 / 2 ^ 100 ≤ scale ∧ scale ≤ 1)
    (short : ∀ m, ∀ l ∈ (guesses m).support, l.length ≤ scale * 2 ^ 133)
    (hU : 2 ^ 80 ≤ U ∧ U ≤ 2.15 * 2 ^ 143 * scale + 2 ^ 92) (hV : 2 ^ 135 ≤ V ∧ V ≤ 2400 * 2 ^ 143 * scale + 2 ^ 140) :
    (P.batch.ex fun B => if P.Accepts B then (guesses B.messages).pr (B.bobString ∈ ·) else 0) ≤ 0.98 * scale / 2 ^ 32 := by
  obtain ⟨least, one⟩ := inRange
  obtain ⟨hU, _⟩ := hU
  obtain ⟨hV, _⟩ := hV
  have nonneg : 0 ≤ scale := by linarith
  have above {x : ℝ} (h : x ^ 2 ≤ scale) : x ≤ √scale := Real.le_sqrt_of_sq_le h
  have under {x : ℝ} (hx : 0 ≤ x) (h : scale ≤ x ^ 2) : scale ≤ x * √scale :=
    (Real.mul_self_sqrt nonneg).ge.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hx)) (Real.sqrt_nonneg _))
  rcases le_total (1 / 2 ^ 8) scale with large | small
  · have := above (x := 1 / 16) (by linarith)
    have := under zero_le_one (by linarith)
    apply N.guesses_le_of_table A hU hV short nonneg one large_suffices <;> push_cast [leak] <;> linarith
  · have := above (x := 1 / 2 ^ 50) (by linarith)
    have high := (Real.sqrt_le_sqrt (show scale ≤ (1 / 16) ^ 2 by linarith)).trans_eq (Real.sqrt_sq (by norm_num))
    have chord := mul_nonneg (sub_nonneg.mpr this) (sub_nonneg.mpr high)
    have := Real.mul_self_sqrt nonneg
    apply N.guesses_le_of_table A hU hV short nonneg one small_suffices <;> push_cast [leak] <;> linarith

end EKEX.RunModel.OfEKEX
