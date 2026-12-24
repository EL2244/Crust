import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Basic

/-!
# Sizes at a scale

The decoding problems that the reduction builds have size `2 ^ Θ(s)` for an integer `s`, the *scale* (Section 10.1).
Every object in the reduction is a sequence indexed by `s`. The tactics `small` and `feasible` classify sums and
products.
-/

namespace CipherToDecoding
open Filter Shared

/-- `f s ≤ 2 ^ O(s)`. -/
def Feasible (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ᶠ s in atTop, f s ≤ 2 ^ (c * s)

/-- `f s ≤ 2 ^ s ^ a` for a constant `a < 1`. -/
def Small (f : ℕ → ℕ) : Prop := ∃ a : ℝ, a < 1 ∧ ∀ᶠ s : ℕ in atTop, (f s : ℝ) ≤ 2 ^ (s : ℝ) ^ a

/-- `ε` is negligible at the scale: `ε s ≤ 2 ^ (-ω(s))`. -/
def Negl (ε : ℕ → ℝ) : Prop := ∀ S, Feasible S → ∀ᶠ s in atTop, S s * ε s ≤ 1

variable {f g : ℕ → ℕ} {ε δ : ℕ → ℝ}

/-! ## Small quantities -/

namespace Small

theorem of_le (hg : Small g) (h : ∀ᶠ s in atTop, f s ≤ g s) : Small f := by
  obtain ⟨a, ha, hg⟩ := hg
  exact ⟨a, ha, by filter_upwards [h, hg] with s h hg using (Nat.cast_le.2 h).trans hg⟩

theorem mono (hg : Small g) (h : ∀ s, f s ≤ g s) : Small f := hg.of_le (.of_forall h)

/-- The exponent can be raised above any `b < 1`. -/
theorem exists_ge (hf : Small f) {b : ℝ} (hb : b < 1) :
    ∃ a : ℝ, b ≤ a ∧ a < 1 ∧ ∀ᶠ s : ℕ in atTop, (f s : ℝ) ≤ 2 ^ (s : ℝ) ^ a := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨max a b, le_max_right _ _, max_lt ha hb, ?_⟩
  filter_upwards [hf, eventually_ge_atTop 1] with s hf hs
  exact hf.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs) (le_max_left _ _)))

theorem of_poly (h : PolyBounded f) : Small f := by
  obtain ⟨c, hc⟩ := polyBounded_iff_eventually.1 h
  exact of_le (g := fun s => s ^ c) ⟨1 / 2, by norm_num, by growth⟩ hc

theorem const (c : ℕ) : Small fun _ => c := of_poly (.const c)

theorem id : Small fun s => s := of_poly .id

theorem mul (hf : Small f) (hg : Small g) : Small fun s => f s * g s := by
  obtain ⟨a, a0, a1, hf⟩ := hf.exists_ge (b := 1 / 2) (by norm_num)
  obtain ⟨b, ab, b1, hg⟩ := hg.exists_ge a1
  obtain ⟨c, bc, c1⟩ := exists_between b1
  have large : ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ a + (s : ℝ) ^ b ≤ (s : ℝ) ^ c := by growth
  refine ⟨c, c1, ?_⟩
  filter_upwards [hf, hg, large] with s hf hg large
  calc ((f s * g s : ℕ) : ℝ) ≤ 2 ^ (s : ℝ) ^ a * 2 ^ (s : ℝ) ^ b := by push_cast; gcongr
    _ ≤ 2 ^ (s : ℝ) ^ c := by rw [← Real.rpow_add two_pos]; exact Real.rpow_le_rpow_of_exponent_le one_le_two large

theorem succ (hf : Small f) : Small fun s => f s + 1 := by
  have : Small fun s => max (f s) 1 := by
    obtain ⟨a, ha, hf⟩ := hf
    refine ⟨a, ha, hf.mono fun s hf => ?_⟩
    push_cast
    exact max_le hf (Real.one_le_rpow one_le_two (by positivity))
  exact ((const 2).mul this).mono fun s => by omega

theorem add (hf : Small f) (hg : Small g) : Small fun s => f s + g s :=
  (hf.succ.mul hg.succ).mono fun s => by nlinarith

theorem pow (hf : Small f) (k : ℕ) : Small fun s => f s ^ k := by
  induction k with
  | zero => exact const 1
  | succ k ih => exact ih.mul hf

/-- A small quantity is eventually below `2 ^ s`. -/
theorem le_two_pow (hf : Small f) : ∀ᶠ s in atTop, f s ≤ 2 ^ s := by
  obtain ⟨a, ha, hf⟩ := hf
  filter_upwards [hf, eventually_ge_atTop 1] with s hf hs
  exact_mod_cast hf.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
    (Real.rpow_le_self_of_one_le (Nat.one_le_cast.2 hs) ha.le))

theorem feasible (hf : Small f) : Feasible f := ⟨1, by simpa only [one_mul] using hf.le_two_pow⟩

/-- A small quantity stays small when it is raised to a polylogarithmic power. -/
theorem pow_polylog (hf : Small f) (hg : PolylogBounded g) : Small fun s => f s ^ g s := by
  obtain ⟨a, a0, a1, hf⟩ := hf.exists_ge (b := 1 / 2) (by norm_num)
  obtain ⟨b, ab, b1⟩ := exists_between a1
  obtain ⟨c, hg⟩ := polylogBounded_iff_le_pow.1 hg
  have large : ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ a * ((Nat.log 2 s + 2) ^ c : ℕ) ≤ (s : ℝ) ^ b := by growth
  refine ⟨b, b1, ?_⟩
  filter_upwards [hf, large] with s hf large
  calc ((f s ^ g s : ℕ) : ℝ) ≤ (2 ^ (s : ℝ) ^ a) ^ g s := by push_cast; gcongr
    _ = 2 ^ ((s : ℝ) ^ a * g s) := by rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
    _ ≤ 2 ^ (s : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le one_le_two (le_trans (by gcongr; exact hg s) large)

theorem of_quasiPoly (h : QuasiPolyBounded f) : Small f :=
  let ⟨_, he, h⟩ := quasiPolyBounded_iff.1 h
  ((const 2).pow_polylog he).mono h

/-- A polynomial stays small when it is raised to a power `O(s ^ a)` with `a < 1`. -/
theorem poly_pow (hf : PolyBounded f) {C a : ℝ} (ha : a < 1)
    (hg : ∀ᶠ s : ℕ in atTop, g s ≤ C * (s : ℝ) ^ a) : Small fun s => f s ^ g s := by
  obtain ⟨e, polylog, he⟩ := quasiPolyBounded_iff.1 hf.quasiPolyBounded
  obtain ⟨b, ab, hb⟩ := exists_between ha
  have large : ∀ᶠ s : ℕ in atTop, C * (s : ℝ) ^ a ≤ (s : ℝ) ^ b := by growth
  have two_pow : Small fun s => 2 ^ g s := ⟨b, hb, by
    filter_upwards [hg, large] with s hg large
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (hg.trans large)⟩
  exact (two_pow.pow_polylog polylog).mono fun s => (Nat.pow_le_pow_left (he s) _).trans_eq (pow_right_comm _ _ _)

end Small

/-! ## Feasible quantities -/

namespace Feasible

theorem of_le (hg : Feasible g) (h : ∀ᶠ s in atTop, f s ≤ g s) : Feasible f :=
  hg.imp fun _ hg => by filter_upwards [h, hg] with s h hg using h.trans hg

theorem mono (hg : Feasible g) (h : ∀ s, f s ≤ g s) : Feasible f := hg.of_le (.of_forall h)

theorem const (c : ℕ) : Feasible fun _ => c := (Small.const c).feasible

theorem two_pow_mul (c : ℕ) : Feasible fun s => 2 ^ (c * s) := ⟨c, .of_forall fun _ => le_rfl⟩

theorem two_pow : Feasible fun s => 2 ^ s := by simpa only [one_mul] using two_pow_mul 1

theorem mul (hf : Feasible f) (hg : Feasible g) : Feasible fun s => f s * g s := by
  obtain ⟨a, hf⟩ := hf
  obtain ⟨b, hg⟩ := hg
  refine ⟨a + b, ?_⟩
  filter_upwards [hf, hg] with s hf hg
  rw [add_mul, pow_add]
  exact Nat.mul_le_mul hf hg

theorem succ (hf : Feasible f) : Feasible fun s => f s + 1 := by
  have : Feasible fun s => max (f s) 1 := hf.imp fun _ hf => hf.mono fun _ hf => max_le hf Nat.one_le_two_pow
  exact ((const 2).mul this).mono fun s => by omega

theorem add (hf : Feasible f) (hg : Feasible g) : Feasible fun s => f s + g s :=
  (hf.succ.mul hg.succ).mono fun s => by nlinarith

theorem pow (hf : Feasible f) (k : ℕ) : Feasible fun s => f s ^ k := by
  induction k with
  | zero => exact const 1
  | succ k ih => exact ih.mul hf

end Feasible

/-- Proves that a polynomial in `s` and in quantities that are known to be small is small. -/
syntax "small" : tactic
macro_rules
  | `(tactic| small) => `(tactic| with_reducible first
    | assumption
    | exact Small.const _
    | exact Small.id
    | (refine Small.add ?_ ?_ <;> small)
    | (refine Small.mul ?_ ?_ <;> small)
    | (refine Small.pow ?_ _; small)
    | (refine Small.of_poly ?_; assumption))

/-- Proves that a polynomial in `2 ^ s` and in quantities that are known to be feasible or small is feasible. -/
syntax "feasible" : tactic
macro_rules
  | `(tactic| feasible) => `(tactic| with_reducible first
    | assumption
    | exact Feasible.two_pow
    | exact Feasible.two_pow_mul _
    | (refine Feasible.add ?_ ?_ <;> feasible)
    | (refine Feasible.mul ?_ ?_ <;> feasible)
    | (refine Feasible.pow ?_ _; feasible)
    | (refine Small.feasible ?_; small))

/-! ## Uniformity in a parameter -/

/-- What holds at large scales for every choice of a parameter as a function of `s` holds at large scales for all values
of the parameter at once: choose a worst value at each scale. -/
theorem eventually_forall_of_choices' {A : ℕ → Type*} [∀ s, Nonempty (A s)] {P : ∀ s, A s → Prop}
    (h : ∀ a : ∀ s, A s, ∀ᶠ s in atTop, P s (a s)) : ∀ᶠ s in atTop, ∀ a, P s a := by
  have worst (s : ℕ) : ∃ a, P s a → ∀ b, P s b := forall_imp_iff_exists_imp.1 id
  choose a worst using worst
  exact (h a).mono worst

/-- The same for a parameter with a constraint `Q`. -/
theorem eventually_forall_of_choices {A : ℕ → Type*} {Q P : ∀ s, A s → Prop} (nonempty : ∀ s, ∃ a, Q s a)
    (h : ∀ a : ∀ s, A s, (∀ s, Q s (a s)) → ∀ᶠ s in atTop, P s (a s)) : ∀ᶠ s in atTop, ∀ a, Q s a → P s a :=
  have (s : ℕ) : Nonempty {a // Q s a} := nonempty_subtype.2 (nonempty s)
  (eventually_forall_of_choices' (P := fun s (a : {a // Q s a}) => P s a.1) fun a => h _ fun s => (a s).2).mono
    fun _ h a ha => h ⟨a, ha⟩

/-! ## Negligible quantities -/

namespace Negl

theorem of_le (hδ : Negl δ) (h : ∀ᶠ s in atTop, ε s ≤ δ s) : Negl ε := fun S hS => by
  filter_upwards [h, hδ S hS] with s h hδ using (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans hδ

theorem mono (hδ : Negl δ) (h : ∀ s, ε s ≤ δ s) : Negl ε := hδ.of_le (.of_forall h)

theorem zero : Negl fun _ => 0 := fun _ _ => .of_forall fun _ => by simp

theorem feasible_mul (hε : Negl ε) (hf : Feasible f) : Negl fun s => f s * ε s := fun _ hS =>
  (hε _ (hS.mul hf)).mono fun s h => by simpa only [Nat.cast_mul, mul_assoc] using h

theorem add (hε : Negl ε) (hδ : Negl δ) : Negl fun s => ε s + δ s := fun S hS => by
  filter_upwards [hε _ (hS.add hS), hδ _ (hS.add hS)] with s hε hδ
  push_cast at hε hδ
  linarith

/-- A negligible quantity is eventually below the inverse of any feasible one. -/
theorem le_inv (hε : Negl ε) (hf : Feasible f) : ∀ᶠ s in atTop, ε s ≤ 1 / (f s + 1) :=
  (hε _ hf.succ).mono fun s h => by rw [le_div_iff₀' (by positivity)]; exact_mod_cast h

theorem le_const (hε : Negl ε) {c : ℝ} (hc : 0 < c) : ∀ᶠ s in atTop, ε s ≤ c := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  exact (hε.le_inv (.const n)).mono fun s h => h.trans hn.le

theorem of_le_inv_two_pow (h : ∀ c : ℕ, ∀ᶠ s in atTop, ε s ≤ 1 / 2 ^ (c * s)) : Negl ε := by
  rintro S ⟨c, hS⟩
  filter_upwards [h c, hS] with s h hS
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [mul_one_div, div_le_one (by positivity)]
  exact_mod_cast hS

/-- `2 ^ f / 2 ^ g` is negligible if `g - f = ω(s)`. -/
theorem two_pow_div (h : ∀ c : ℕ, ∀ᶠ s in atTop, f s + c * s ≤ g s) : Negl fun s => 2 ^ f s / 2 ^ g s :=
  of_le_inv_two_pow fun c => (h c).mono fun s h => by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two h

theorem of_sq (h : Negl fun s => ε s ^ 2) : Negl ε := fun S hS =>
  (h _ (hS.pow 2)).mono fun s h => by push_cast at h; nlinarith [sq_nonneg (S s * ε s - 1)]

/-- A mean is negligible if its term is negligible for every choice of outcomes. -/
theorem ex {A : ℕ → Type*} (μ : ∀ s, Law (A s)) {ε : ∀ s, A s → ℝ}
    (h : ∀ a : ∀ s, A s, (∀ s, a s ∈ (μ s).support) → Negl fun s => ε s (a s)) : Negl fun s => (μ s).ex (ε s) :=
  fun S hS => (eventually_forall_of_choices (P := fun s a => S s * ε s a ≤ 1) (fun s => (μ s).support_nonempty)
    fun a ha => h a ha S hS).mono fun s h => by rw [← Law.ex_const_mul]; exact (μ s).ex_le_const_support h

end Negl

end CipherToDecoding
