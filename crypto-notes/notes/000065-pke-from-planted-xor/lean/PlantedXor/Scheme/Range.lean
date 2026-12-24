import PlantedXor.Attackers.Transfer
import PlantedXor.Scheme.Digits
import PlantedXor.Statements

/-!
# The range of sizes (Section 10.1)

The proof measures sizes in digits, and the statements in real powers of `n`. This file translates: the sizes of the
statements are among those of the proof, and so the three forms of indistinguishability hold for all of them.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Topology

variable {δ γ : ℝ}

/-- The sizes to which Theorem 10.1 applies when matrices have `l` digits. Nothing is asked for `u = 1`, so that the
finitely many exceptions in a sequence of sizes can be put there. -/
def Covered (D l : ℕ) (x : Sizes) : Prop :=
  2 ≤ x.u → x.n ≤ (2 ^ x.u) ^ l ∧ x.J + 1 ≤ (2 ^ x.u) ^ (l / (16 * D)) ∧ (2 ^ x.u) ^ (l / (68 * D)) ≤ x.J ∧
    2 * x.t ≤ x.J ∧ (2 ^ x.u) ^ (l - 3) ≤ x.r ∧ x.J ≤ x.K

/-- The number of digits of the longest strings that the proof uses. -/
def topFor (δ : ℝ) (l : ℕ) : ℕ := l / (3 * ratio δ) + 1

theorem lt_topFor (δ : ℝ) (l : ℕ) : l < 3 * (ratio δ * topFor δ l) :=
  (Nat.lt_mul_div_succ l (by have := two_le_ratio δ; omega)).trans_eq (Nat.mul_assoc _ _ _)

/-- The laws are connected by a sequence of hybrids at all the sizes that are covered with `l` digits. -/
abbrev ConnectedAt (δ : ℝ) (l : ℕ) {Y : Sizes → Type} [∀ x, Coded (Y x)] (μ ν : ∀ x, Law (Y x)) : Prop :=
  Connected δ (topFor δ l) (Covered (ratio δ) l) μ ν

theorem InRange.side_le {n J t r : ℕ} (h : InRange δ γ n J t r) (lt : δ < 1) (pos : 0 < n) : J ≤ n :=
  mod_cast h.side.2.trans (Real.rpow_le_self_of_one_le (mod_cast pos) (by linarith))

theorem InRange.side_le_sq {n J t r : ℕ} (h : InRange δ γ n J t r) (lt : δ < 1) (pos : 0 < n) : J ≤ n ^ 2 :=
  (h.side_le lt pos).trans (Nat.le_self_pow two_ne_zero n)

/-- With `l` digits, the range for `δ` and `γ` is covered. -/
structure Fits (δ γ : ℝ) (l : ℕ) : Prop where
  pos : 0 < γ
  small : γ < δ / 34
  lt_one : δ < 1
  digit : ∀ n : ℕ, (n : ℝ) ^ (γ / 2) ≤ (2 ^ digitFor l n : ℕ)
  short : ∀ᶠ n : ℕ in atTop, ((2 ^ digitFor l n) ^ topFor δ l : ℕ) ≤ (n : ℝ) ^ (δ / 2)
  covered : ∀ᶠ n in atTop, ∀ J t r K, InRange δ γ n J t r → J ≤ K → K ≤ n ^ 2 →
    Covered (ratio δ) l ⟨digitFor l n, n, J, t, r, K⟩ ∧ Sizes.total ⟨digitFor l n, n, J, t, r, K⟩ ≤ n ^ 3

theorem ratio_mul_le_two (pos : 0 < δ) (lt : δ < 1) : ratio δ * δ ≤ 2 := by
  rcases max_choice 2 ⌈1 / δ⌉₊ with h | h <;> rw [ratio, h]
  · push_cast
    linarith
  · grw [Nat.ceil_lt_add_one (one_div_pos.2 pos).le, add_mul, one_div_mul_cancel pos.ne']
    linarith

/-- There are arbitrarily large numbers `l` of digits that fit, with `γ = 2 / l`. -/
theorem frequently_fits (pos : 0 < δ) (lt : δ < 1) : ∃ᶠ l in atTop, ∃ γ, Fits δ γ l := by
  refine frequently_atTop.2 fun k => ?_
  have two := two_le_ratio δ
  have large := Nat.mul_le_mul_right (k + 2) two
  -- A multiple of `16 * 17 * D` avoids all rounding.
  obtain ⟨l, eq⟩ : ∃ l, l + 3 = 272 * (ratio δ * (k + 2)) := ⟨272 * (ratio δ * (k + 2)) - 3, by omega⟩
  have real : (l : ℝ) + 3 = 272 * (ratio δ * (k + 2)) := mod_cast eq
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have lower : 272 * (k + 2) ≤ (l + 3) * δ := by rw [real]; nlinarith [(div_le_iff₀ pos).1 (inv_le_ratio δ)]
  have upper : (l + 3) * δ ≤ 544 * (k + 2) := by rw [real]; nlinarith [ratio_mul_le_two pos lt]
  obtain ⟨γ, hγ, product⟩ : ∃ γ : ℝ, 0 < γ ∧ (l + 3) * γ = 2 := ⟨2 / (l + 3), by positivity, by field_simp⟩
  have small : γ < δ / 34 := lt_of_mul_lt_mul_left (a := (l : ℝ) + 3) (by linarith) (by positivity)
  have digit (n : ℕ) : (n : ℝ) ^ (γ / 2) ≤ (2 ^ digitFor (l + 3) n : ℕ) := by
    simpa using rpow_le_digits (j := 1) (Nat.two_pow_pos _) (le_pow_digitFor (l := l + 3) (by omega) n) (half_pos hγ).le
      (by push_cast; linarith)
  have top : (topFor δ (l + 3) : ℝ) ≤ 91 * (k + 2) + 1 := by
    norm_cast
    exact Nat.succ_le_succ (Nat.div_le_of_le_mul (by linarith))
  refine ⟨l + 3, by omega, γ, hγ, small, lt, digit, (eventually_pow_digitFor_le (l + 2)).mono fun n below =>
    digits_le_rpow (Nat.two_pow_pos _) below (by positivity) (by push_cast; linarith), ?_⟩
  filter_upwards [eventually_pow_digitFor_le (l + 2), eventually_ge_atTop 3] with n below three J t r K range hJ hK
  have above := le_pow_digitFor (l := l + 3) (by omega) n
  have weight : t ≤ 2 ^ digitFor (l + 3) n := Nat.cast_le.1 (range.weight.trans (digit n))
  have hq : 2 ≤ 2 ^ digitFor (l + 3) n := Nat.pow_le_pow_right two_pos (Nat.succ_pos _)
  have members : (l + 3) / (16 * ratio δ) = 17 * k + 34 := Nat.div_eq_of_eq_mul_right (by omega) (by rw [eq]; ring)
  have rows : (l + 3) / (68 * ratio δ) = 4 * k + 8 := Nat.div_eq_of_eq_mul_right (by omega) (by rw [eq]; ring)
  simp only [Covered, Sizes.total, members, rows, Nat.add_sub_cancel]
  change (2 ^ digitFor (l + 3) n) ^ (l + 2) ≤ n at below
  generalize 2 ^ digitFor (l + 3) n = q at below above weight hq
  have qpos : 0 < q := by omega
  have few : J ≤ q ^ (17 * k + 33) :=
    Nat.cast_le.1 (range.side.2.trans (rpow_le_digits qpos above (by positivity) (by push_cast; linarith)))
  have many : q ^ (4 * k + 8) ≤ J :=
    Nat.cast_le.1 ((digits_le_rpow qpos below (by positivity) (by push_cast; linarith)).trans range.side.1)
  have rank : q ^ l ≤ r :=
    Nat.cast_le.1 ((digits_le_rpow qpos below (by linarith) (by push_cast; linarith)).trans range.rank.1)
  have twice : 2 * q ≤ J := by nlinarith only [hq, many, Nat.pow_le_pow_right qpos (show 2 ≤ 4 * k + 8 by omega)]
  refine ⟨fun _ => ⟨above, few.trans_lt (Nat.pow_lt_pow_right hq (by omega)), many, by omega, rank, hJ⟩, ?_⟩
  have side := range.side_le lt (by omega)
  have square : 3 * n ≤ n ^ 2 := by nlinarith only [three]
  have cube : n ^ 2 * 3 ≤ n ^ 3 := Nat.mul_le_mul_left _ three
  have := range.rank.2
  omega

namespace Fits
variable {l : ℕ} {Y : Sizes → Type} [∀ x, Coded (Y x)] {μ ν : ∀ x, Law (Y x)}

theorem delta_pos (h : Fits δ γ l) : 0 < δ := by linarith [h.pos, h.small]

theorem exists_near (h : Fits δ γ l) : ∃ c, ∀ᶠ n : ℕ in atTop, ∀ J t r K : ℕ, InRange δ γ n J t r →
    (n : ℝ) ^ (γ / 4) ≤ t → J ≤ K → K ≤ n ^ 2 →
    Covered (ratio δ) l ⟨digitFor l n, n, J, t, r, K⟩ ∧ Sizes.Near ⟨digitFor l n, n, J, t, r, K⟩ c n := by
  obtain ⟨c, large⟩ := exists_nat_ge (4 / γ)
  rw [div_le_iff₀ h.pos] at large
  refine ⟨c + 3, ?_⟩
  filter_upwards [h.covered, eventually_gt_atTop 0] with n covered pos J t r K range heavy hJ hK
  obtain ⟨covered, total⟩ := covered J t r K range hJ hK
  exact ⟨covered, le_pow_of_rpow_le pos heavy (by push_cast; linarith [h.pos]),
    Nat.cast_le.1 (range.weight.trans (h.digit n)), total.trans (Nat.pow_le_pow_right pos (by omega))⟩

/-- Connected laws are indistinguishable in the whole range, under the hypothesis of Theorem 10.1. -/
theorem concrete [∀ x, Bits (Y x)] [∀ x, Coded (Idx (Y x))] (h : Fits δ γ l) (alike : ConnectedAt δ l μ ν)
    (hY : PSpace code fun a : Tabled δ (topFor δ l) (Covered (ratio δ) l) => Y a.sizes := by fast [PSpace.matrix]) :
    ∀ᶠ C in atTop, ∀ᶠ n : ℕ in atTop, ∀ J t r K S : ℕ, InRange δ γ n J t r → J ≤ K → K ≤ n ^ 2 → n ^ C < S →
      S ≤ (2 : ℝ) ^ (n : ℝ) ^ (γ / 2) →
      (∀ w : ℕ, (n : ℝ) ^ (γ / 2) ≤ 2 ^ w → 2 ^ w ≤ (n : ℝ) ^ (δ / 2) →
        ∃ t' ≤ t, DecisionHard (2 ^ w) (tableSize δ w) t' S (1 / S)) →
      μ ⟨digitFor l n, n, J, t, r, K⟩ ≈[S - n ^ C, n ^ C / S] ν ⟨digitFor l n, n, J, t, r, K⟩ := by
  obtain ⟨C₀, indist⟩ := Connected.concrete alike h.delta_pos h.lt_one hY
  filter_upwards [eventually_ge_atTop (3 * C₀)] with C large
  filter_upwards [h.covered, h.short, eventually_gt_atTop 0] with n covered short pos J t r K S range hJ hK lower upper hard
  obtain ⟨covered, total⟩ := covered J t r K range hJ hK
  have loss : (n ^ 3) ^ C₀ ≤ n ^ C := pow_mul n 3 C₀ ▸ Nat.pow_le_pow_right pos large
  have hS : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
  have floor : (1 : ℝ) / 2 ^ 2 ^ digitFor l n ≤ 1 / S := by
    gcongr
    grw [upper, h.digit n, Real.rpow_natCast]
    exact one_le_two
  refine (indist _ (n ^ 3) (S - n ^ C) (1 / S) covered (Nat.succ_pos _) (Nat.cast_le.1 (range.weight.trans (h.digit n)))
    total floor fun w hw le => ?_).mono le_rfl ?_
  · have length : 2 ^ (digitFor l n * w) ≤ (2 ^ digitFor l n) ^ topFor δ l :=
      (pow_mul 2 _ w).trans_le (Nat.pow_le_pow_right (Nat.two_pow_pos _) le)
    obtain ⟨t', few, hard⟩ := hard (digitFor l n * w)
      ((h.digit n).trans (by exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ hw)))
      (le_trans (by exact_mod_cast length) short)
    exact ⟨t', few, Indist.mono hard (by omega) le_rfl⟩
  · rw [mul_one_div]
    gcongr ?_ / _
    exact_mod_cast loss

/-- The same for circuits of polynomial size. -/
theorem polynomially [∀ x, Bits (Y x)] [∀ x, Coded (Idx (Y x))] (h : Fits δ γ l)
    (alike : ConnectedAt δ l μ ν)
    (hY : PSpace code fun a : Tabled δ (topFor δ l) (Covered (ratio δ) l) => Y a.sizes := by fast [PSpace.matrix]) :
    ∀ᶠ α in 𝓝[>] 0, Assumption δ α → Polynomially fun n S ε => ∀ J t r K : ℕ, InRange δ γ n J t r →
      (n : ℝ) ^ (γ / 4) ≤ t → J ≤ K → K ≤ n ^ 2 →
      μ ⟨digitFor l n, n, J, t, r, K⟩ ≈[S, ε] ν ⟨digitFor l n, n, J, t, r, K⟩ := by
  obtain ⟨c, near⟩ := h.exists_near
  filter_upwards [Connected.polynomially alike h.delta_pos h.lt_one hY c] with α indist hard
  exact (indist hard).imp (near.mono fun n near S ε indist J t r K range heavy hJ hK =>
    (near J t r K range heavy hJ hK).elim (indist _))

/-- The same for algorithms. -/
theorem uniformly (h : Fits δ γ l) (alike : ConnectedAt δ l μ ν) :
    ∀ᶠ α in 𝓝[>] 0, UniformAssumption δ α → ∀ J t r K : ℕ → ℕ,
      (∀ᶠ n in atTop, InRange δ γ n (J n) (t n) (r n) ∧ (n : ℝ) ^ (γ / 4) ≤ t n) →
      (∀ᶠ n in atTop, J n ≤ K n ∧ K n ≤ n ^ 2) → ∃ u : ℕ → ℕ,
      UniformlyIndistinguishable (fun n => μ ⟨u n, n, J n, t n, r n, K n⟩) fun n => ν ⟨u n, n, J n, t n, r n, K n⟩ := by
  classical
  obtain ⟨c, near⟩ := h.exists_near
  filter_upwards [Connected.uniformly alike h.delta_pos h.lt_one c] with α indist hard J t r K range hK
  let x (n u : ℕ) : Sizes := ⟨u, n, J n, t n, r n, K n⟩
  let u (n : ℕ) := if Covered (ratio δ) l (x n (digitFor l n)) then digitFor l n else 1
  refine ⟨u, (indist hard (fun n => x n (u n)) (fun n => ?_) (fun n => ?_) ?_).uniformly⟩
  · simp only [u]
    split_ifs with covered
    exacts [covered, fun two => absurd two (by decide : ¬2 ≤ 1)]
  · simp only [x, u]
    split_ifs <;> exact Nat.succ_pos _
  · filter_upwards [near, range, hK] with n near range hK
    obtain ⟨covered, near⟩ := near _ _ _ _ range.1 range.2 hK.1 hK.2
    rwa [show u n = digitFor l n from ite_eq_left covered]

end Fits
end PlantedXor
