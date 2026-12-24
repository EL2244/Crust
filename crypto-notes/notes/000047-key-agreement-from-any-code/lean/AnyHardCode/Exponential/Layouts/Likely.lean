import AnyHardCode.Exponential.Layouts.Lucky
import Shared.Cryptography.OneWay.Losses
import Shared.Probability.Birthday

/-! # A random layout is good with probability 1 / polylog (Lemma 16.2)

Only the anchors need luck. Everything else fails with probability `O(1 / n)`. -/

noncomputable section
namespace AnyHardCode.Layout
open Complexity Finset Real Labels Tag

/-- The conditions on the parameters. They hold for large `n` if `A` is about `log² n` and there are about `√n` cells. -/
structure Parameters (F : Type) [Field F] (n y ℓ d A : ℕ) : Prop where
  large : 172 + 4 * (ℓ * Nat.card Fˣ) ≤ A
  log_le : n ≤ 2 ^ A
  room : (y + 1) * A ^ (13 * ℓ + 27) ≤ n
  window : 7 * n ≤ d * A
  few : ℓ * d ≤ n

variable {F : Type} [Field F] {n y ℓ d S A B : ℕ} (h : Parameters F n y ℓ d A)
include h

namespace Parameters

theorem large_real : (172 : ℝ) ≤ A := mod_cast le_of_add_le_left h.large

theorem two_lt : 2 < A := by linarith [le_of_add_le_left h.large]

theorem mul_pow_le (k : ℕ) (le : k ≤ 13 * ℓ + 27 := by omega) : (y + 1) * A ^ k ≤ n := by
  grw [Nat.pow_le_pow_right h.two_lt.pos le, h.room]

theorem pow_le (k : ℕ) (le : k ≤ 13 * ℓ + 27 := by omega) : A ^ k ≤ n :=
  (Nat.le_mul_of_pos_left _ y.succ_pos).trans (h.mul_pow_le k le)

theorem exp_le [NeZero n] {t : ℝ} (le : 2 * A ≤ t) : exp (-t) ≤ 1 / (n : ℝ) ^ 2 := by
  have := NeZero.pos n
  grw [Cryptography.exp_neg_le_one_div_two_pow (k := 2 * A) (mod_cast le), pow_mul']
  gcongr
  exact mod_cast h.log_le

/-- There is room for the anchors, the cells, the free columns and three more domains. -/
theorem fits [Finite F] {z : ℕ} (free : z < 6 * (n / A : ℝ)) : 13 + y * A ^ (ℓ + 3) + z + 3 * ℓ < d := by
  have := h.large_real
  have free : z * A < 6 * n := by field_simp at free; exact mod_cast free
  have small : 13 + 3 * ℓ ≤ A ^ (ℓ + 3) := by
    linarith [h.large, Nat.le_mul_of_pos_right ℓ (Nat.card_pos (α := Fˣ)), Nat.le_self_pow (n := ℓ + 3) (by omega) A]
  refine Nat.lt_of_mul_lt_mul_right (a := A) ?_
  linear_combination A * small + h.mul_pow_le (ℓ + 4) + free + h.window

end Parameters

variable [Fintype F] [NeZero n] [NeZero A] [NeZero B] {j : ℕ}

/-! ## Three things that seldom go wrong -/

/-- Too many columns are free. -/
theorem pr_many_free :
    ((labels F n A B).pr fun ω => 6 * (n / A : ℝ) ≤ #{i | (ω i).2.HasKind 0}) ≤ 1 / (n : ℝ) ^ 2 := by
  have := h.large_real
  refine (pr_many_le _ (fun l : Label F A B => l.2.HasKind 0) ?_).trans (h.exp_le ?_)
  · rw [pr_unif_snd (HasKind 0), pr_hasKind (NeZero.pos A), Fintype.card_fin, mul_one_div]
    linarith [show (0 : ℝ) ≤ n / A by positivity]
  · grw [← h.pow_le 3]
    push_cast
    field_simp
    linarith

/-- A cell is too large. -/
theorem pr_large_cell (hj : j < B) (lower : n ≤ A ^ (ℓ + 3) * B) :
    ((labels F n A B).pr fun ω => (A : ℝ) ^ (ℓ + 3) ≤ #{i | (ω i).2.InCell j}) ≤ 1 / (n : ℝ) ^ 2 := by
  have := h.large_real
  have := NeZero.pos B
  refine (pr_many_le _ (fun l : Label F A B => l.2.InCell j) ?_).trans (h.exp_le ?_)
  · grw [pr_unif_snd (InCell j), pr_inCell h.two_lt.le hj, Fintype.card_fin, lower]
    push_cast
    field_simp
    linarith
  · grw [← pow_le_pow_right₀ (m := 2) (by linarith) (by omega)]
    nlinarith

variable [Coded F] {x : Code F n} {γ : ℝ} (𝒟 : FalseSymmetry x ℓ d S γ)

omit [NeZero n] [NeZero A] in
theorem Parameters.many : 4 * Nat.card Fˣ * n ≤ A * #𝒟.points := by
  grw [𝒟.many.le, ← le_of_add_le_right h.large]
  exact le_of_eq (by ring)

/-- A cell catches no domain. -/
theorem pr_useless_cell (hj : j < B) (upper : A ^ (ℓ + 3) * B ≤ 2 * n) :
    ((labels F n A B).pr fun ω => ∀ u ∈ 𝒟.points, ¬Caught 𝒟 (InCell j) u ω) ≤ 1 / (n : ℝ) ^ 2 := by
  obtain ⟨_, _, _⟩ : 0 < A ∧ 0 < B ∧ 0 < Nat.card Fˣ := ⟨NeZero.pos A, NeZero.pos B, Nat.card_pos⟩
  have many : 2 * Nat.card Fˣ * A ^ (ℓ + 2) * B ≤ #𝒟.points :=
    Nat.le_of_mul_le_mul_left (by linear_combination 2 * Nat.card Fˣ * upper + h.many 𝒟) (NeZero.pos A)
  refine (pr_none_caught 𝒟).trans (h.exp_le ?_)
  grw [catchRate, pr_inCell h.two_lt.le hj, one_div_pow, ← many]
  exact le_of_eq (by push_cast; field)

/-- One of these three things happens. -/
def Unlucky (y : ℕ) (ω : Fin n → Label F A B) : Prop :=
  6 * (n / A : ℝ) ≤ #{i | (ω i).2.HasKind 0} ∨
    ∃ j : Fin y, (A : ℝ) ^ (ℓ + 3) ≤ #{i | (ω i).2.InCell j} ∨ ∀ u ∈ 𝒟.points, ¬Caught 𝒟 (InCell j) u ω

theorem pr_unlucky : (labels F n A (n / A ^ (ℓ + 3) + 1)).pr (Unlucky 𝒟 y) ≤ 2 / n := by
  have := NeZero.pos n
  have cap : 0 < A ^ (ℓ + 3) := NeZero.pos _
  have number (j : Fin y) : j < n / A ^ (ℓ + 3) + 1 := by
    linarith [j.2, (Nat.le_div_iff_mul_le cap).2 (h.mul_pow_le (ℓ + 3))]
  have cell (j : Fin y) := (Law.pr_or_le _ _ _).trans <| add_le_add (pr_large_cell h (number j) (Nat.lt_mul_div_succ n cap).le)
    (pr_useless_cell h 𝒟 (number j) (by linarith [Nat.mul_div_le n (A ^ (ℓ + 3)), h.pow_le (ℓ + 3)]))
  have cells : (y + 1 : ℝ) ≤ n := mod_cast (mul_one _).ge.trans (h.mul_pow_le 0)
  unfold Unlucky
  grw [Law.pr_or_le, pr_many_free h, Law.pr_exists_le_card_mul_const _ cell, Fintype.card_fin]
  field_simp
  linarith

/-! ## The anchors -/

theorem pr_anchors_right : A * (1 / (A : ℝ) ^ (13 * ℓ + 27)) ≤ ((unif (Fin 13 → Fin n)).prod (labels F n A B)).pr fun r =>
    ∀ k, ∃ u ∈ 𝒟.points, u.1 = r.1 k ∧ Caught 𝒟 (HasKind 2) u r.2 := by
  obtain ⟨_, _, _⟩ : 0 < A ∧ 0 < n ∧ 0 < Nat.card Fˣ := ⟨NeZero.pos A, NeZero.pos n, Nat.card_pos⟩
  have many : (Nat.card Fˣ / A : ℝ) ≤ #𝒟.points / n := by
    field_simp
    exact mod_cast (by linarith [h.many 𝒟, (Nat.card Fˣ * n).zero_le])
  grw [← le_pr_anchors 𝒟 (β := (Nat.card Fˣ * A ^ (ℓ + 1) : ℕ)⁻¹) (by positivity) (Nat.cast_inv_le_one _)
    (le_of_eq (by rw [catchRate, pr_hasKind h.two_lt]; push_cast; ring)), ← many]
  exact le_of_eq (by push_cast; field)

/-- **Lemma 16.2.** -/
theorem good_likely : 1 / (A : ℝ) ^ (13 * ℓ + 27) ≤ (random F n y ℓ A).pr fun L => L.Valid (A ^ (ℓ + 3)) ∧ L.Good 𝒟 := by
  let μ := (unif (Fin 13 → Fin n)).prod (labels F n A (n / A ^ (ℓ + 3) + 1))
  have failure : (μ.pr fun r => ¬Function.Injective r.1 ∨ Unlucky 𝒟 y r.2) ≤ 171 * (1 / (A : ℝ) ^ (13 * ℓ + 27)) := by
    have := NeZero.pos A
    grw [Law.pr_or_le, Law.pr_prod', Law.pr_prod]
    simp only [Law.ex_const]
    grw [pr_not_injective, pr_unlucky h, Fintype.card_fin, Fintype.card_fin, ← h.pow_le (13 * ℓ + 27)]
    exact le_of_eq (by push_cast; ring)
  -- If the anchors are right, then the layout is good unless one of these failures happens.
  have cases := (pr_anchors_right h 𝒟).trans <| μ.pr_le_add (G := fun r => ¬Function.Injective r.1 ∨ Unlucky 𝒟 y r.2)
    (F := fun r => (ofLabels y r.1 r.2).Valid (A ^ (ℓ + 3)) ∧ (ofLabels y r.1 r.2).Good 𝒟) fun r caught =>
      or_iff_not_imp_right.2 fun lucky => by
        unfold Unlucky at lucky
        push Not at lucky
        obtain ⟨injective, free, cells⟩ := lucky
        exact good_ofLabels injective caught (fun j => (cells j).2) (fun j => mod_cast (cells j).1.le) (h.fits free)
          ((Nat.le_mul_of_pos_left d (Nat.pos_of_mul_pos_right 𝒟.many.pos)).trans h.few)
  rw [random, Law.pr_map]
  linear_combination cases + failure + 1 / (A : ℝ) ^ (13 * ℓ + 27) * h.large_real

end AnyHardCode.Layout
