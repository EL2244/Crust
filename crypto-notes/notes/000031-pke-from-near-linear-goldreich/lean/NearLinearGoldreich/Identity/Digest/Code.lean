import Mathlib
import Foundations.Bits.Degree
import Foundations.Bits.Strings
import Foundations.Prob.Hoeffding
import Foundations.Prob.Independent

/-! # A code that is balanced on every set, with few exceptions (Lemma 16.1)

The paper takes a random linear code. Linearity is not used later, so we take a random code, for which the union bound is
simpler. The exceptional values of a block are then dealt with by interpolation. -/
noncomputable section
namespace NearLinearGoldreich.Digest
open Classical Finset Pke

variable {Pos : Type} [Fintype Pos] {t f : ℕ}

/-- Either bit fills at most a fraction 1/2 + 1/t of the positions S of the word w, up to r positions. -/
def Balanced (t r : ℕ) (S : Finset Pos) (w : Pos → F2) : Prop :=
  ∀ d, ∑ ι ∈ S, (if w ι = d then 0 else 1 : ℝ) ≤ (1 / 2 + 1 / t) * #S + r

theorem rare_not_balanced (ht : 2 ≤ t) (hf : 0 < f) (S : Finset Pos) :
    Rare (#S / t ^ 2 + 1 + f) fun w => ¬Balanced t (t * f) S w := by
  let sign (a : F2) : ℝ := if a = 1 then 1 else -1
  have t2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have f1 : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have floor : ((#S / t ^ 2 : ℕ) : ℝ) * t ^ 2 ≤ #S := by exact_mod_cast Nat.div_mul_le_self #S (t ^ 2)
  generalize #S / t ^ 2 = q at floor ⊢
  obtain ⟨σ, σ0, eσ, hσ⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ 1 / (t : ℝ) * #S = σ ∧ #S = t * σ :=
    ⟨_, by positivity, rfl, by rw [← mul_assoc, mul_one_div, div_self (by linarith), one_mul]⟩
  refine (rare_lt_abs_sum (y := sign) (w := fun ι => if ι ∈ S then 1 else 0) (a := #S + 1) (t := 2 * (σ + t * f))
    (fun a => by simp only [sign]; split_ifs <;> simp) (by simp [sign, F2.sum_univ]) (Nat.cast_add_one_pos _) (by positivity) ?_
    (by simp)).mono fun w bad => ?_
  · have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have qt : (q : ℝ) * t ≤ σ := le_of_mul_le_mul_left (a := (t : ℝ)) (by linarith) (by linarith)
    have tf : (2 : ℝ) * f ≤ t * f := mul_le_mul_of_nonneg_right t2 (by linarith)
    rw [hσ]
    push_cast
    linarith [mul_le_mul_of_nonneg_left qt σ0, mul_le_mul_of_nonneg_left t2 q0, mul_le_mul_of_nonneg_left t2 σ0,
      mul_le_mul_of_nonneg_left f1 (show 0 ≤ t * σ by positivity), mul_nonneg σ0 σ0,
      mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ t * f by linarith) (show (0 : ℝ) ≤ t * f by positivity)]
  · refine not_le.1 fun small => bad fun d => ?_
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at small
    have count : 2 * ∑ ι ∈ S, (if w ι = d then 0 else 1 : ℝ) = #S - sign d * ∑ ι ∈ S, sign (w ι) := by
      rw [mul_sum, mul_sum, show (#S : ℝ) = ∑ _ι ∈ S, 1 by simp, ← sum_sub_distrib]
      refine sum_congr rfl fun ι _ => ?_
      rcases F2.eq_zero_or_one d with rfl | rfl <;> rcases F2.eq_zero_or_one (w ι) with h | h <;> simp [sign, h] <;> norm_num
    have := abs_le.1 small
    push_cast
    rcases show sign d = 1 ∨ sign d = -1 by simp only [sign]; split_ifs <;> simp with h | h <;> rw [h] at count <;>
      linarith [this.1, this.2]

/-- **Lemma 16.1.** On every set of positions, all but a few codewords are balanced. -/
theorem exists_code {q : ℕ} (ht : 2 ≤ t) (hf : 0 < f) (hq : Fintype.card Pos ≤ 2 ^ q) :
    ∃ c : V f → Pos → F2, ∀ S, #{γ | ¬Balanced t (t * f) S (c γ)} ≤ (q + 2) * (t ^ 2 + 1) := by
  have one (S : Finset Pos) : Rare (1 + (q + 1) + q * #S) fun c : V f → Pos → F2 =>
      (q + 2) * (t ^ 2 + 1) < #{γ | ¬Balanced t (t * f) S (c γ)} := by
    have rare := rare_not_balanced ht hf S
    have size : #S ≤ t ^ 2 * (#S / t ^ 2 + 1) := (Nat.lt_mul_div_succ _ (by positivity)).le
    generalize #S / t ^ 2 = T at rare size
    have mean : ∑ _γ : V f, ((unif (Pos → F2)).pr fun w => ¬Balanced t (t * f) S w) ≤ 1 / 2 ^ (T + 1) := by
      refine (sum_le_sum fun _ _ => rare).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul, show (Fintype.card (V f) : ℝ) = 2 ^ f by simp, pow_add _ (T + 1), mul_one_div,
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    refine Rare.of_le (T := (T + 1) * ((q + 2) * (t ^ 2 + 1) + 1)) ?_ ?_
    · refine (pr_lt_card_le (Ω := fun _ : V f => Pos → F2) (E := fun _ w => ¬Balanced t (t * f) S w) univ _).trans ?_
      rw [pow_mul, ← one_div_pow]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Law.pr_nonneg _ _) mean _
    · have a := Nat.mul_le_mul_left q size
      have b : (T + 1) * ((q + 2) * (t ^ 2 + 1) + 1) = q * (t ^ 2 * (T + 1)) + q + 3 + (2 * t ^ 2 * (T + 1) + (q + 3) * T) := by ring
      omega
  obtain ⟨c, good⟩ := exists_not_of_rare (Rare.exists_mem (k := q + 1) (range (Fintype.card Pos + 1))
    (by have := Nat.two_pow_pos q; rw [card_range, pow_succ]; omega) fun s _ => Rare.exists_mem (k := q * s) (powersetCard s univ)
      (by rw [card_powersetCard, pow_mul]; exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hq s))
      fun S hS => (one S).of_le (by rw [(mem_powersetCard.1 hS).2]))
  exact ⟨c, fun S => not_lt.1 fun bad =>
    good ⟨#S, mem_range.2 (Nat.lt_succ_of_le (card_le_univ S)), S, mem_powersetCard.2 ⟨subset_univ S, rfl⟩, bad⟩⟩

/-- On 2^κ points every function agrees with a polynomial of degree κ. Split the points along a coordinate, interpolate
on the larger side, and correct on the smaller side with one degree less. -/
theorem exists_interpolant (Γ : Finset (V f)) : ∀ κ, #Γ ≤ 2 ^ κ → ∀ g : V f → F2, ∃ h : V f → F2, DegLE h κ ∧ ∀ γ ∈ Γ, h γ = g γ := by
  induction hn : #Γ using Nat.strong_induction_on generalizing Γ with | _ n ih => ?_
  subst hn
  intro κ few g
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨fun _ => 0, .const _, by simp⟩
  by_cases single : ∀ γ ∈ Γ, γ = a
  · exact ⟨fun _ => g a, .const _, fun γ hγ => by rw [single γ hγ]⟩
  obtain ⟨b, hb, ne⟩ : ∃ b ∈ Γ, b ≠ a := by simpa using single
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have total : #{γ ∈ Γ | γ i = 0} + #{γ ∈ Γ | γ i = 1} = #Γ := by
    simpa only [F2.ne_one_iff, add_comm] using card_filter_add_card_filter_not (s := Γ) fun γ => γ i = 1
  have both (d : F2) : 0 < #{γ ∈ Γ | γ i = d} :=
    ((by decide : ∀ u v d : F2, u ≠ v → u = d ∨ v = d) _ _ d hi).elim (fun e => card_pos.2 ⟨b, mem_filter.2 ⟨hb, e⟩⟩)
      fun e => card_pos.2 ⟨a, mem_filter.2 ⟨ha, e⟩⟩
  obtain ⟨d, d', other, smaller, total⟩ : ∃ d d' : F2, d ≠ d' ∧ #{γ ∈ Γ | γ i = d} ≤ #{γ ∈ Γ | γ i = d'} ∧
      #{γ ∈ Γ | γ i = d} + #{γ ∈ Γ | γ i = d'} = #Γ :=
    (le_total _ _).elim (fun le => ⟨0, 1, by decide, le, total⟩) fun le => ⟨1, 0, by decide, le, by omega⟩
  have := both d
  rcases κ with _ | κ
  · omega
  rw [pow_succ] at few
  obtain ⟨h₁, deg₁, eq₁⟩ := ih _ (by omega) {γ ∈ Γ | γ i = d'} rfl (κ + 1) (by rw [pow_succ]; omega) g
  obtain ⟨h₂, deg₂, eq₂⟩ := ih _ (by omega) {γ ∈ Γ | γ i = d} rfl κ (by omega) fun γ => h₁ γ + g γ
  refine ⟨fun γ => h₁ γ + h₂ γ * (γ i + d'), deg₁.add (deg₂.mul ((DegLE.apply i).add (.const d'))), fun γ hγ => ?_⟩
  beta_reduce
  rcases (by decide : ∀ u v d : F2, u ≠ v → d = u ∨ d = v) _ _ (γ i) other with e | e
  · rw [eq₂ γ (mem_filter.2 ⟨hγ, e⟩), e, F2.add_eq_one_iff.2 other, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [eq₁ γ (mem_filter.2 ⟨hγ, e⟩), e, CharTwo.add_self_eq_zero, mul_zero, add_zero]

end NearLinearGoldreich.Digest
