import PlantedClique.Machines.Reals
import CliqueToHypergraph.Signs.Basic
import Shared.Cryptography.Approximate

/-!
# Tossing a coin whose probability is a computable real

The machine compares a long uniform number with an approximation of the probability. The shared library's `PApprox e μ`
says that a polynomial-time machine can sample `μ` to within any given distance 2⁻ᵏ.
-/

noncomputable section

namespace PlantedClique

open Complexity Cryptography CliqueToHypergraph Finset

universe u

variable {α : Type u} {e : α → Tree} {ι Y : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (Y a)] {x : α → ℝ}

/-- It is enough to find close laws that can themselves be sampled to any precision. -/
theorem papprox_of_limit {μ : ∀ a, Law (Y a)} {ν : ∀ a, ℕ → Law (Y a)}
    (h : PApprox (ext e fun _ => ℕ) fun p => ν p.1 p.2) (close : ∀ a k, Close (1 / 2 ^ k) (ν a k) (μ a)) :
    PApprox e μ := by
  have next : PApprox (ext e fun _ => ℕ) fun p => ν p.1 (p.2 + 1) := by polytime
  obtain ⟨ρ, sample, close'⟩ := next.exists_sample (k := fun p => p.2 + 1) (by polytime)
  exact ⟨ρ, sample, fun p => ((close' p).trans (close _ _)).mono (by rw [pow_succ, ← div_div, add_halves])⟩

/-- Two coins are as close as their probabilities. -/
theorem close_coin (p q : ℝ) : Close |p - q| (coin p) (coin q) := by
  have close := close_randomSign (2 * p - 1) (2 * q - 1)
  simpa [randomSign, ← mul_sub, abs_mul] using close

/-- The chance that a uniform number of `k` digits is below an integer. -/
private theorem pr_num_lt {k j : ℕ} (fits : j ≤ 2 ^ k) : (unif (Str k)).pr (num · < j) = j / 2 ^ k := by
  have count : #{u : Str k | num u < j} = #{i : Fin (2 ^ k) | i < j} :=
    card_equiv (binEquiv k).symm (by simp [binEquiv])
  simp [pr_unif, count, Fin.card_filter_val_lt, fits]

/-- A uniform number of `k` digits is below `2 ^ k * p` with nearly the probability `p`. -/
theorem close_num_lt (k : ℕ) (p : ℝ) :
    Close (1 / 2 ^ k) (law fun u : Str k => decide ((num u : ℝ) < 2 ^ k * p)) (coin p) := by
  have pos : (0 : ℝ) < 2 ^ k := by positivity
  -- Neither side changes if `p` is replaced by the nearest point `q` of [0, 1].
  obtain ⟨q, clamp⟩ : ∃ q, q = max 0 (min 1 p) := ⟨_, rfl⟩
  obtain ⟨nonneg, le_one⟩ : 0 ≤ q ∧ q ≤ 1 := by grind
  have below (u : Str k) : (num u : ℝ) < 2 ^ k * p ↔ num u < ⌈2 ^ k * q⌉₊ := by
    have low : (0 : ℝ) ≤ num u / 2 ^ k := by positivity
    have high : (num u : ℝ) / 2 ^ k < 1 := (div_lt_one pos).2 (by exact_mod_cast num_lt u)
    rw [Nat.lt_ceil, ← div_lt_iff₀' pos, ← div_lt_iff₀' pos]
    grind
  rw [law, Law.map_eq_coin, coin_eq_clamp p, ← clamp]
  simp only [decide_eq_true_eq, below]
  -- The probability on the left is `q`, rounded up to `k` digits.
  rw [pr_num_lt (Nat.ceil_le.2 (by simpa using le_one))]
  refine (close_coin _ _).mono ?_
  grw [div_sub' pos.ne', abs_div, abs_of_pos pos, Nat.abs_ceil_sub_le (by positivity)]

/-- A machine can toss a coin whose probability is a fraction. -/
private theorem papprox_coin_ratCast {q : α → ℚ} (h : BTime e q) : PApprox e fun a => coin (q a) := by
  refine papprox_of_limit (ν := fun a k => law fun u : Str k => decide ((num u : ℚ) < 2 ^ k * q a)) (by polytime)
    fun a k => ?_
  simpa only [← Rat.cast_lt (K := ℝ), Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    using close_num_lt k (q a)

/-- So it can toss any coin whose probability it can compute. -/
@[ptime] theorem papprox_coin (h : RealTime e x) : PApprox e fun a => coin (x a) :=
  let ⟨q, hq, near⟩ := h.exists_digits
  papprox_of_limit (ν := fun a k => coin (q a k)) (papprox_coin_ratCast hq) fun a k => (close_coin _ _).mono (near a k)

@[ptime] theorem papprox_randomSign (h : RealTime e x) : PApprox e fun a => randomSign (x a) :=
  papprox_coin (by polytime)

@[ptime] theorem papprox_signs [∀ a, Fintype (ι a)] {m : ∀ a, ι a → ℝ} (hι : Listed e ι)
    (h : RealTime (ext e ι) fun p => m p.1 p.2) : PApprox e fun a => signs (m a) :=
  .pi (f := fun a i => randomSign (m a i)) hι (papprox_randomSign h)

@[ptime] theorem puniform_bool : PUniform e fun _ => Bool :=
  ⟨inferInstance, inferInstance, (papprox_randomSign .zero).congr fun _ => randomSign_zero.symm⟩

end PlantedClique
