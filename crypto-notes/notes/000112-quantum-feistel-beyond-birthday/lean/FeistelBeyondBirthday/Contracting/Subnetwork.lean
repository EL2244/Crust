import FeistelBeyondBirthday.Contracting.Cancellation
import FeistelBeyondBirthday.Contracting.Coincidences

/-! # Good keys have small bias (Lemma 9.5)

A bias needs every plaintext to collide, and under a good key that takes many separate coincidences. So each plaintext contributes
its own power of `t / B`. The power is at least `1 / (n + 2)`. For `t ≤ B / q ^ g` it is also at least `g / (2 g + n)`, where the two bounds
of `pr_allCollide_le` cross. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function Real

/-- The share of the plaintexts that must have a coincidence of their own. -/
def share (n : ℕ) (g : ℝ) : ℝ := g / (2 * g + n)

/-- The bias of a subnetwork of `r` rounds on `t` plaintexts. A single plaintext has none. -/
def subnetworkBias (q : ℝ) (n r : ℕ) (g : ℝ) (t : ℕ) : ℝ :=
  if t = 1 then 0 else 4 * ((n + 1) * exp 1 * (t * r / q ^ n) ^ share n g) ^ t

theorem subnetworkBias_nonneg {q : ℝ} (hq : 0 ≤ q) (n r : ℕ) (g : ℝ) (t : ℕ) : 0 ≤ subnetworkBias q n r g t := by
  unfold subnetworkBias
  split_ifs <;> positivity

/-- Step 5: the choice of the threshold. -/
theorem exists_threshold {q g : ℝ} {n r t : ℕ} (hq : 1 ≤ q) (hg : 0 < g) (hr : 0 < r) (ht : 0 < t) (rounds : r ≤ q ^ g)
    (size : t ≤ q ^ (n - g)) :
    ∃ s : ℕ, (t * r / q ^ n) ^ (s + 1) + t ^ (t - s) / (q ^ n) ^ (t - 2 * s) ≤ 2 * ((t * r / q ^ n) ^ share n g) ^ t := by
  have pos : 0 < share n g := by unfold share; positivity
  have cross : share n g * (2 * g + n) = g := div_mul_cancel₀ _ (by positivity)
  generalize share n g = σ at *
  have half : 2 * σ ≤ 1 := by nlinarith [mul_nonneg pos.le n.cast_nonneg]
  have t0 : (0 : ℝ) < t := Nat.cast_pos.2 ht
  obtain ⟨s, lo, hi⟩ : ∃ s : ℕ, s ≤ σ * t ∧ σ * t < s + 1 := ⟨⌊σ * t⌋₊, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hs : 2 * s ≤ t := by exact_mod_cast (by nlinarith : 2 * (s : ℝ) ≤ t)
  have logq := log_nonneg hq
  have logr := log_nonneg (Nat.one_le_cast.2 hr)
  replace rounds := (log_le_log (by positivity) rounds).trans_eq (log_rpow (by positivity) _)
  replace size := (log_le_log t0 size).trans_eq (log_rpow (by positivity) _)
  have logx : log (t * r / q ^ n) = log t + log r - n * log q := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
  refine ⟨s, (add_le_add ?_ ?_).trans_eq (two_mul _).symm⟩
  all_goals rw [← log_le_log_iff (by positivity) (by positivity)]
  · rw [log_pow, log_pow, log_rpow (by positivity), logx, ← mul_assoc]
    exact mul_le_mul_of_nonpos_right (by push_cast; linarith) (by linarith)
  · rw [log_div (by positivity) (by positivity)]
    simp only [log_pow]
    rw [log_rpow (by positivity), logx, Nat.cast_sub hs, Nat.cast_sub (by omega)]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_right lo (by nlinarith [mul_nonneg n.cast_nonneg logq] : 0 ≤ 2 * n * log q - log t)
    have h₂ := mul_le_mul_of_nonneg_left size (mul_nonneg t0.le (sub_nonneg.2 half))
    linarith [mul_nonneg (mul_pos t0 pos).le logr, congrArg (t * log q * ·) cross]

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {n ℓ D t : ℕ} {g : ℝ}

local notation "q" => (Fintype.card G : ℝ)

variable {tables : Fin (ℓ + (n + 1)) → Law (Table G n)}

/-- A subnetwork has `ℓ` rounds with the peeling property, and `n + 1` more. Up to a constant for each plaintext, its bias is at most the
probability that everybody collides in those last rounds. -/
theorem biasAtMost_of_pr_allCollide_le (indep : ∀ j, (tables j).KWiseUniform D) (likely : 1 / 2 ≤ (Law.pi tables).pr (Peels ℓ D))
    (ht : t ∈ Icc 1 D) {P : ℝ} (hP : 0 ≤ P)
    (rare : ∀ (T : Finset (Block G n)) (last : Block G n → ℕ), #T = t → (∀ x, ℓ ≤ last x ∧ last x ≤ ℓ + n) →
      ((Law.pi tables).pr fun key => Peels ℓ D key ∧ AllCollide key T last) ≤ P) :
    BiasAtMost (((Law.pi tables).cond (Peels ℓ D)).map (network contractingRound)) t ((n + 1) ^ t * (2 * P)) := by
  obtain ⟨t1, hD⟩ := mem_Icc.1 ht
  have pos : 0 < (Law.pi tables).pr (Peels ℓ D) := by linarith
  refine biasAtMost_of_pr_colliding_le indep hD (dependsOn_peels ℓ D) pos (by positivity) fun X hX i => ?_
  have : Nonempty (Fin t) := ⟨⟨0, t1⟩⟩
  replace rare := rare (univ.image X) (fun x => ℓ + i (invFun X x)) (by simp [card_image_of_injective _ hX]) fun x => by omega
  rw [Law.pr_cond pos, div_le_iff₀ pos]
  refine (Law.pr_mono _ fun key h => ?_).trans (rare.trans (by nlinarith))
  refine ⟨h.1, forall_mem_image.2 fun a _ => ?_⟩
  obtain ⟨a', ne, collide⟩ := h.2 a
  exact ⟨X a', by simp, hX.ne ne, by simpa only [leftInverse_invFun hX a] using collide⟩

/-- **Each plaintext contributes its own power of `t / B`.** This is the first bound of Lemma 9.5. For a balanced network `n = 1`, and it
is the bound of about `(t / B) ^ (t / 3)` in (2.2). -/
theorem subnetwork_bias_simple (indep : ∀ j, (tables j).KWiseUniform D) (likely : 1 / 2 ≤ (Law.pi tables).pr (Peels ℓ D))
    (ht : t ∈ Icc 1 D) (size : t * (ℓ + (n + 1) : ℕ) ≤ q ^ n) :
    BiasAtMost (((Law.pi tables).cond (Peels ℓ D)).map (network contractingRound)) t
      ((n + 1) ^ t * (2 * (exp t * (t * (ℓ + (n + 1) : ℕ) / q ^ n) ^ (t / (n + 2) : ℝ)))) := by
  refine biasAtMost_of_pr_allCollide_le indep likely ht (by positivity) ?_
  rintro T last rfl range
  exact (pr_allCollide_le_pow indep (mem_Icc.1 ht).2 (by omega) range).trans <| mul_le_mul_of_nonneg_left
    ((rpow_natCast ..).symm.trans_le (rpow_le_rpow_of_exponent_ge' (by positivity) (div_le_one_of_le₀ size (by positivity))
      (by positivity) (Nat.le_ceil _))) (exp_pos _).le

/-- A single plaintext has no bias at all. This is the last claim of Lemma 9.5. -/
theorem subnetwork_bias_one (indep : ∀ j, (tables j).KWiseUniform D) (likely : 1 / 2 ≤ (Law.pi tables).pr (Peels ℓ D)) (hD : 1 ≤ D) :
    BiasAtMost (((Law.pi tables).cond (Peels ℓ D)).map (network contractingRound)) 1 0 := by
  refine (biasAtMost_of_pr_allCollide_le indep likely (mem_Icc.2 ⟨le_rfl, hD⟩) le_rfl fun T last card _ => ?_).mono (by simp)
  obtain ⟨x, rfl⟩ := card_eq_one.1 card
  simp [AllCollide]

/-- **One subnetwork.** This is the second bound of Lemma 9.5, which is the better one for many words. The paper's `γ` is the largest
`g` with `t ≤ q ^ (n - g)`. -/
theorem subnetwork_bias (indep : ∀ j, (tables j).KWiseUniform D) (hg : 0 < g)
    (hℓ : n ≤ ℓ) (rounds : (ℓ + (n + 1) : ℕ) ≤ q ^ g) (size : t ≤ q ^ (n - g)) (likely : 1 / 2 ≤ (Law.pi tables).pr (Peels ℓ D))
    (ht : t ∈ Icc 1 D) :
    BiasAtMost (((Law.pi tables).cond (Peels ℓ D)).map (network contractingRound)) t (subnetworkBias q n (ℓ + (n + 1)) g t) := by
  obtain ⟨t1, hD⟩ := mem_Icc.1 ht
  unfold subnetworkBias
  split_ifs with one
  · exact one ▸ subnetwork_bias_one indep likely (t1.trans hD)
  obtain ⟨s, threshold⟩ := exists_threshold (Nat.one_le_cast.2 (Fintype.card_pos (α := G))) hg (by omega) t1 rounds size
  generalize (t * (ℓ + (n + 1) : ℕ) / q ^ n) ^ share n g = x at *
  have nonneg : 0 ≤ 2 * x ^ t := le_trans (by positivity) threshold
  refine (biasAtMost_of_pr_allCollide_le indep likely ht (mul_nonneg (exp_pos t).le nonneg) ?_).mono (le_of_eq ?_)
  · rintro T last rfl range
    exact (pr_allCollide_le indep hD hℓ (by omega) range s).trans (mul_le_mul_of_nonneg_left threshold (exp_pos _).le)
  · rw [mul_pow, mul_pow, ← exp_nat_mul, mul_one]
    ring

end FeistelBeyondBirthday.Contracting
