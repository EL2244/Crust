import LowDegreeSharing.Definitions
import Shared.Probability.Basic
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.GrowthTactic

/-!
# There are many access structures

The coalitions of `n / 2` parties can be authorized freely. So a family of access structures with short descriptions is
a tiny fraction of all of them.
-/

namespace LowDegreeSharing

open Filter Finset Real Topology

variable {n : ℕ}

/-- `W`: the number of coalitions of `n / 2` parties. -/
abbrev width (n : ℕ) : ℕ := n.choose (n / 2)

theorem two_pow_width_le_card (hn : 2 ≤ n) : 2 ^ width n ≤ Nat.card (AccessStructure n) := by
  let middle := powersetCard (n / 2) (univ : Finset (Fin n))
  have size {F : middle.powerset} {A} (h : A ∈ F.1) : #A = n / 2 := (mem_powersetCard.1 (mem_powerset.1 F.2 h)).2
  let slice (F : middle.powerset) : AccessStructure n :=
    { Authorizes A := n / 2 < #A ∨ A ∈ F.1
      not_empty := by
        rintro (h | h)
        · simp at h
        · have := size h; rw [card_empty] at this; omega
      mono := by
        rintro A B sub (h | h)
        · exact .inl (h.trans_le (card_le_card sub))
        · exact sub.eq_or_lt.symm.imp (fun lt => size h ▸ card_lt_card lt) fun same : A = B => same ▸ h }
  have recover (F : middle.powerset) (A) : A ∈ F.1 ↔ #A = n / 2 ∧ (slice F).Authorizes A :=
    ⟨fun h => ⟨size h, .inr h⟩, fun h => h.2.resolve_left h.1.not_gt⟩
  refine le_of_eq_of_le ?_ (Nat.card_le_card_of_injective slice fun F F' same => ?_)
  · rw [Nat.card_eq_finsetCard, card_powerset, card_powersetCard, card_univ, Fintype.card_fin]
  · ext A
    rw [recover, recover, same]

theorem linear_le_width (hn : 13 ≤ n) : 8 * (2 * n + 2) ≤ width n := by
  refine le_trans ?_ (Nat.choose_le_middle 3 n)
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have : 16 ≤ n.choose 2 := le_trans (by decide) (Nat.choose_le_choose 2 hn)
    rw [Nat.choose_succ_succ']
    linarith

theorem exponential_le_width (hn : 13 ≤ n) : 2 ^ n / (12 * √n) ≤ (width n / 8 : ℝ) := by
  have hn' : (13 : ℝ) ≤ n := mod_cast hn
  have root : √(2 * (n + 1)) ≤ 3 / 2 * √n :=
    sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, sq_sqrt n.cast_nonneg]; linarith⟩
  calc 2 ^ n / (12 * √n) = 2 ^ n / (3 / 2 * √n) / 8 := by ring
    _ ≤ 2 ^ n / √(2 * (n + 1)) / 8 := by gcongr
    _ ≤ _ := by gcongr; exact Nat.two_pow_div_sqrt_le_choose_half n

/-- Descriptions of `W / 2` bits cover a tiny fraction of the access structures. -/
theorem fraction_le_of_card_le {p : AccessStructure n → Prop} {k : ℕ} (hn : 2 ≤ n) (few : Nat.card {Γ // p Γ} ≤ 2 ^ k)
    (short : 2 * k ≤ width n) : fraction n p ≤ 2 ^ (-(width n : ℝ) / 2) :=
  calc fraction n p ≤ 2 ^ k / 2 ^ width n := by
        rw [fraction, pr_unif']
        gcongr
        exacts [mod_cast few, mod_cast two_pow_width_le_card hn]
    _ ≤ _ := by
      have : (2 * k : ℝ) ≤ width n := mod_cast short
      rw [← rpow_natCast, ← rpow_natCast, ← rpow_sub two_pos]
      exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- If the exceptions are rare, then what holds for all the others is common. -/
theorem le_fraction_of_rare {exceptional p : AccessStructure n → Prop} {x : ℝ} (rare : fraction n exceptional ≤ x)
    (h : ∀ Γ, ¬exceptional Γ → p Γ) : 1 - x ≤ fraction n p :=
  ((sub_le_sub_left rare 1).trans_eq (Law.pr_not _ _).symm).trans (Law.pr_mono _ h)

namespace AlmostAll

variable {p q : ∀ n, AccessStructure n → Prop}

theorem of_le {f : ℕ → ℝ} (limit : Tendsto f atTop (𝓝 1)) (h : ∀ᶠ n in atTop, f n ≤ fraction n (p n)) : AlmostAll p :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' limit tendsto_const_nhds h (.of_forall fun _ => Law.pr_le_one _ _)

theorem mono (hp : AlmostAll p) (h : ∀ᶠ n in atTop, ∀ Γ, p n Γ → q n Γ) : AlmostAll q :=
  of_le hp (h.mono fun _ => Law.pr_mono _)

theorem and (hp : AlmostAll p) (hq : AlmostAll q) : AlmostAll fun n Γ => p n Γ ∧ q n Γ :=
  of_le (f := fun n => fraction n (p n) + fraction n (q n) - 1) (by simpa using (hp.add hq).sub_const 1)
    (.of_forall fun _ => Law.le_pr_and _ _ _)

/-- The exceptional fraction of Theorem 4.4 tends to 0. -/
theorem of_explicit (h : ∀ᶠ n : ℕ in atTop, 1 - n * 2 ^ (-(width n : ℝ) / 2) ≤ fraction n (p n)) : AlmostAll p := by
  refine of_le (f := fun n => 1 - n * 2 ^ (-n : ℝ)) (by growth) ?_
  filter_upwards [h, eventually_ge_atTop 13] with n h hn
  have : (2 * n : ℝ) ≤ width n := mod_cast (by linarith [linear_le_width hn] : 2 * n ≤ width n)
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg) 1) h
  exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end AlmostAll

end LowDegreeSharing
