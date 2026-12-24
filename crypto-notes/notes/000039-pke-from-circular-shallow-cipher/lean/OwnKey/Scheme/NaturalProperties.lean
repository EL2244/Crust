import OwnKey.Background.Depth
import OwnKey.Background.Lengths
import OwnKey.Scheme.Requirements
import Shared.Complexity.Bits.Strings
import Shared.Complexity.Math.Log2
import Shared.Cryptography.Pseudorandom.Basic

/-! # A secure shallow function excludes natural properties

This is the argument of Razborov and Rudich. For tables on μ variables, take a block length n that is a large power of
μ. A depth of O(log n) is then O(log μ), and a test of size 2^μ is too small to break the function. -/

namespace OwnKey
open Complexity Cryptography Filter

variable {μ n d : ℕ}

theorem NaturalProperty.mono {d' : ℕ} (h : NaturalProperty μ d) (le : d' ≤ d) : NaturalProperty μ d' :=
  let ⟨D, size, accepts, rejects⟩ := h
  ⟨D, size, accepts, fun f shallow => rejects f (shallow.mono le)⟩

/-- It is enough to exclude, at each large block length n, the properties against depth O(log n) on at most n^s
variables. -/
theorem no_natural_properties_of_block_lengths (N : BlockLengths) {c : ℕ} {s : ℝ} (pos : 0 < s)
    (excluded : ∀ᶠ n : ℕ in N.large, ∀ μ : ℕ, (μ : ℝ) ≤ (n : ℝ) ^ s → ¬NaturalProperty μ (c * n.log2)) :
    ¬NaturalPropertiesExist := by
  obtain ⟨k, large⟩ := exists_nat_gt (1 / s)
  have k_pos : 0 < k := Nat.cast_pos.1 ((one_div_pos.2 pos).trans large)
  refine fun natural => natural (c * (2 * (k + 1))) ?_
  filter_upwards [(tendsto_pow_atTop k_pos.ne').eventually (N.exists_near excluded), eventually_ge_atTop 2]
    with μ ⟨n, lower, upper, excluded⟩ two_le property
  have few_variables : (μ : ℝ) ≤ (n : ℝ) ^ s := calc
    (μ : ℝ) ≤ (μ : ℝ) ^ (k * s) :=
      Real.self_le_rpow_of_one_le (Nat.one_le_cast.2 (by omega)) ((div_lt_iff₀ pos).1 large).le
    _ = ((μ : ℝ) ^ k) ^ s := Real.rpow_natCast_mul μ.cast_nonneg k s
    _ ≤ (n : ℝ) ^ s := Real.rpow_le_rpow (by positivity) (by exact_mod_cast lower) pos.le
  have log_pos : 1 ≤ μ.log2 := (Nat.le_log2 (by omega)).2 two_le
  have log_le : n.log2 ≤ (μ.log2 + 1) * (k + 1) :=
    log2_le_of_le_pow (upper.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ two_le))
  refine excluded μ few_variables (property.mono ?_)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left c (by linarith [Nat.mul_le_mul_left (k + 1) log_pos])

/-- A natural property breaks every function of its depth, when it is applied to the table on the first μ input bits. -/
theorem NaturalProperty.not_pseudorandom (h : NaturalProperty μ d) (le : μ ≤ n) {F : Law (Str n → F2)}
    (shallow : ∀ f ∈ F.support, HasDepth f d) : ¬Pseudorandom F (2 ^ μ) (1 / 3) := fun secure => by
  obtain ⟨D, size, accepts, rejects⟩ := h
  let restrict (f : Str n → F2) (x : Str μ) := f (resize μ n x)
  have looks_random : Pseudorandom (F.map restrict) (2 ^ μ) (1 / 3) :=
    secure.map_proj (.pi fun x => .apply (resize μ n x)) (law_restrict (resize_injective le))
  have never : (F.map restrict).pr (D · = 1) = 0 := (Law.pr_eq_zero_iff (μ := F)).2 fun f possible =>
    F2.ne_one_iff.2 (rejects (restrict f) ((shallow f possible).comp_proj isProj_resize))
  linarith [(abs_le.1 (looks_random D size)).1]

/-- **Fact 7.5.** If a shallow keyed function is pseudorandom at some exponent s > 0, then natural properties against
NC¹ do not exist. -/
theorem ShallowPseudorandomFunctionExists.no_natural_properties (h : ShallowPseudorandomFunctionExists) :
    ¬NaturalPropertiesExist := by
  obtain ⟨N, c, s, pos, secure⟩ := h
  refine no_natural_properties_of_block_lengths N (c := c) (lt_min pos one_pos) ?_
  filter_upwards [secure, N.eventually (eventually_gt_atTop 0)] with n ⟨F, shallow, secure⟩ n_pos μ few property
  have fits : μ ≤ n :=
    Nat.cast_le.1 (few.trans (Real.rpow_le_self_of_one_le (Nat.one_le_cast.2 n_pos) (min_le_right s 1)))
  have affordable : 2 ^ μ ≤ subexponential (min s 1) n := Nat.le_floor <| by
    simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using Real.rpow_le_rpow_of_exponent_le one_le_two few
  exact property.not_pseudorandom fits shallow
    (secure.mono (affordable.trans (subexponential_mono n_pos (min_le_left s 1))) le_rfl)

end OwnKey
