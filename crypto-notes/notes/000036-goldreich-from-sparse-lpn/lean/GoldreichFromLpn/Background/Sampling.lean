import GoldreichFromLpn.Background.Samples
import Shared.Complexity.PolyTime
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Noise.Sampling
import Shared.Probability.Sampling

/-! # Drawing from fair coins

`PApprox e μ` says that a polynomial-time machine can draw from `μ` to within `2 ^ (-k)`, for any `k` given in unary.
This file proves it for conditional distributions, biased coins and distributions with rational probabilities. -/

namespace GoldreichFromLpn
open Complexity Cryptography Finset Function

variable {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {μ : ∀ a, Law (X a)}

theorem papprox_of_close {ν : ∀ p : Σ _ : α, ℕ, Law (X p.1)} (h : PApprox (ext e fun _ => ℕ) ν)
    (close : ∀ p, Close (1 / 2 ^ p.2) (ν p) (μ p.1)) : PApprox e μ := by
  have next : PTime (ext e fun _ => ℕ) fun p => p.2 + 1 := by ptime
  obtain ⟨ρ, samples, precise⟩ :=
    (h.pull (fun p : Σ _ : α, ℕ => ⟨p.1, p.2 + 1⟩) (ptree_ext.node next)).exists_sample next
  refine ⟨ρ, samples, fun p => ((precise p).trans (close ⟨p.1, p.2 + 1⟩)).mono ?_⟩
  rw [pow_succ, ← div_div, add_halves]

/-- Rejection sampling, for an event of probability at least `1 / q`. -/
theorem papprox_cond {E : ∀ a, X a → Prop} {q : α → ℕ} (h : PApprox e μ) (test : PDec (ext e X) fun p => E p.1 p.2)
    (hq : PTime e q) (likely : ∀ a, 1 ≤ q a * (μ a).pr (E a)) : PApprox e fun a => (μ a).cond (E a) := by
  classical
  refine papprox_of_close (ν := fun p => (μ p.1).bind fun default =>
    ((μ p.1).iid (Fin (q p.1 * p.2))).map fun x => ((List.ofFn x).find? (E p.1 ·)).getD default) (by ptime)
      fun ⟨a, k⟩ => ?_
  have half : (1 - (μ a).pr (E a)) ^ q a ≤ 1 / 2 :=
    calc _ ≤ Real.exp (-(μ a).pr (E a)) ^ q a :=
          pow_le_pow_left₀ (sub_nonneg.2 (Law.pr_le_one ..)) (Real.one_sub_le_exp_neg _) _
      _ = 1 / Real.exp (q a * (μ a).pr (E a)) := by rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (q a * (μ a).pr (E a)), likely a])
  rw [← (μ a).bind_const ((μ a).cond (E a))]
  refine .bind _ fun default => ((μ a).close_iid_find? (E a) (q a * k) default).mono ?_
  rw [pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (Law.pr_le_one ..)) _) half k

/-- Rounding down to a multiple of `2 ^ (-k)`. -/
theorem floor_div_spec {η : ℝ} (nonneg : 0 ≤ η) (k : ℕ) :
    (0 : ℝ) ≤ ⌊η * 2 ^ k⌋₊ / 2 ^ k ∧ ⌊η * 2 ^ k⌋₊ / 2 ^ k ≤ η ∧ η - ⌊η * 2 ^ k⌋₊ / 2 ^ k ≤ 1 / 2 ^ k := by
  have pos : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) pos.le, (div_le_iff₀ pos).2 (Nat.floor_le (mul_nonneg nonneg pos.le)), ?_⟩
  rw [sub_le_iff_le_add', ← add_div, le_div_iff₀ pos]
  exact (Nat.lt_floor_add_one _).le

theorem papprox_bernoulliBit {q : α → ℚ} (hq : BTime e q) (nonneg : ∀ a, (0 : ℝ) ≤ q a) :
    PApprox e fun a => bernoulliBit (q a) := by
  refine ⟨_, psample_dyadic (n := fun p : Σ _ : α, ℕ => ⌊q p.1 * 2 ^ p.2⌋.toNat) (by polytime) .var, fun ⟨a, k⟩ => ?_⟩
  obtain ⟨-, below, near⟩ := floor_div_spec (nonneg a) k
  have floor : ⌊q a * 2 ^ k⌋.toNat = ⌊(q a : ℝ) * 2 ^ k⌋₊ := by
    rw [← Int.floor_toNat, ← Rat.floor_cast (α := ℝ)]
    simp
  simpa only [floor] using (Noise.close_bernoulliBit _ _).symm.mono ((abs_of_nonneg (sub_nonneg.2 below)).trans_le near)

/-- A distribution on strings of a fixed length can be drawn if its probabilities can be computed. Draw a uniform
string, and keep it with its probability. -/
theorem papprox_of_mass {t : ℕ} {μ : α → Law (Str t)} {w : α → Str t → ℚ} (mass : ∀ a c, (μ a).mass c = w a c)
    (hw : BTime (ext e fun _ => Str t) fun p => w p.1 p.2) : PApprox e μ := by
  have keep : PApprox (ext e fun _ => Str t) fun p => bernoulliBit ((μ p.1).mass p.2) := by
    simpa only [mass] using papprox_bernoulliBit hw fun _ => mass .. ▸ Law.mass_nonneg ..
  let ν (a : α) : Law (Str t × F2) := (unif (Str t)).bind fun c => (bernoulliBit ((μ a).mass c)).map fun b => (c, b)
  have kept (a : α) (E : Str t → Prop) : ((ν a).pr fun p => p.2 = 1 ∧ E p.1) = (μ a).pr E / 2 ^ t := by
    classical
    simp only [ν, Law.pr_eq, Law.ex_bind, Law.ex_map, ex_bernoulliBit (Law.mass_nonneg ..) (Law.mass_le_one ..)]
    simp [ex_unif, (μ a).ex_eq_sum_mass]
  have often (a : α) : (ν a).pr (·.2 = 1) = 1 / 2 ^ t := by simpa using kept a fun _ => True
  have draws : PApprox e ν := .bind (by ptime) (keep.map (by ptime))
  refine ((papprox_cond (E := fun _ p => p.2 = 1) draws (by ptime) (.const (2 ^ t)) fun a => by simp [often]).map
    (f := fun _ p => p.1) (by ptime)).congr fun a => Law.ext_pr fun c => ?_
  rw [Law.pr_map, Law.pr_cond (by rw [often]; positivity), often, kept a (· = c)]
  field_simp

/-- Tuples of distinct positions, in a key that is long enough for most tuples to be of this kind. -/
theorem papprox_distinct {k : ℕ} {n : α → ℕ} (hn : PTime e n) (long : ∀ a, 2 * k ^ 2 ≤ n a + 1) :
    PApprox e fun a => distinct (Fin k) (n a + 1) := by
  refine papprox_cond (E := fun _ I => Injective I) (by ptime) (by unfold Injective; polytime) (.const 2) fun a => ?_
  have birthday := pr_not_injective (ι := Fin k) (α := Fin (n a + 1))
  rw [Law.pr_not, Fintype.card_fin, Fintype.card_fin] at birthday
  have rare : (k : ℝ) ^ 2 / (n a + 1 : ℕ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.succ_pos _)) two_pos, one_mul, mul_comm]
    exact_mod_cast long a
  rw [Nat.cast_ofNat]
  linarith

end GoldreichFromLpn
