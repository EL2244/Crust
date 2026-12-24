import Mathlib

/-!
# Feasible and negligible quantities

The size parameter is `2 ^ s`. The lemmas of the proof are inequalities at one size, and these rules show that their errors are
negligible. The tactics `feasible` and `negligible` apply the rules along a formula.
-/

noncomputable section
namespace OneHardCode
open Asymptotics Filter

/-- `O(s)`. -/
def AtMostLinear (f : ℕ → ℕ) : Prop := (fun s => (f s : ℝ)) =O[atTop] fun s => (s : ℝ)

/-- `2 ^ O(s)`. -/
def Feasible (f : ℕ → ℝ) : Prop := ∃ c : ℕ, f =O[atTop] fun s => (2 ^ s : ℝ) ^ c

/-- `2 ^ (-ω(s))`. -/
def Negl (ε : ℕ → ℝ) : Prop := SuperpolynomialDecay atTop (fun s => 2 ^ s) ε

/-- The claim `P s ε` holds with a negligible `ε`. This is polynomial hardness in `2 ^ s`. -/
def Negligibly (P : ℕ → ℝ → Prop) : Prop := ∃ ε, Negl ε ∧ ∀ᶠ s in atTop, P s (ε s)

namespace AtMostLinear
variable {f g : ℕ → ℕ}

theorem of_le (h : AtMostLinear g) (le : ∀ᶠ s in atTop, f s ≤ g s) : AtMostLinear f :=
  (IsBigO.of_norm_eventuallyLE (le.mono fun s le => by simpa using le)).trans h
protected theorem id : AtMostLinear fun s => s := isBigO_refl _ _
theorem const (c : ℕ) : AtMostLinear fun _ => c := AtMostLinear.id.of_le (eventually_ge_atTop c)
theorem add (hf : AtMostLinear f) (hg : AtMostLinear g) : AtMostLinear fun s => f s + g s :=
  (IsBigO.add hf hg).congr_left (by simp)
theorem const_mul (a : ℕ) (h : AtMostLinear f) : AtMostLinear fun s => a * f s :=
  (IsBigO.const_mul_left h (a : ℝ)).congr_left (by simp)
theorem mul_const (a : ℕ) (h : AtMostLinear f) : AtMostLinear fun s => f s * a := by simpa only [mul_comm] using h.const_mul a
theorem div (h : AtMostLinear f) : AtMostLinear fun s => f s / g s := h.of_le (.of_forall fun _ => Nat.div_le_self _ _)
theorem sub (h : AtMostLinear f) : AtMostLinear fun s => f s - g s := h.of_le (.of_forall fun _ => Nat.sub_le _ _)

end AtMostLinear

namespace Feasible
variable {f g : ℕ → ℝ}

theorem of_le (h : Feasible g) (le : ∀ᶠ s in atTop, |f s| ≤ g s) : Feasible f :=
  h.imp fun _ => (IsBigO.of_norm_eventuallyLE (f := f) le).trans
theorem two_pow {l : ℕ → ℕ} (h : AtMostLinear l) : Feasible fun s => 2 ^ l s := by
  obtain ⟨c, h⟩ := IsBigO.bound h
  refine ⟨⌈c⌉₊, .of_norm_eventuallyLE (h.mono fun s h => ?_)⟩
  simp only [Real.norm_natCast, norm_pow, Real.norm_ofNat, ← pow_mul'] at h ⊢
  exact pow_le_pow_right₀ one_le_two (mod_cast h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) s.cast_nonneg))
theorem natCast {l : ℕ → ℕ} (h : AtMostLinear l) : Feasible fun s => l s :=
  (two_pow h).of_le (.of_forall fun s => by rw [Nat.abs_cast]; exact mod_cast Nat.lt_two_pow_self.le)
theorem const (a : ℝ) : Feasible fun _ => a := ⟨0, by simpa only [pow_zero] using isBigO_const_one ℝ a _⟩
theorem mul (hf : Feasible f) (hg : Feasible g) : Feasible fun s => f s * g s :=
  let ⟨c, hf⟩ := hf
  let ⟨d, hg⟩ := hg
  ⟨c + d, by simpa only [pow_add] using hf.mul hg⟩
theorem pow (n : ℕ) (h : Feasible f) : Feasible fun s => f s ^ n :=
  let ⟨c, h⟩ := h
  ⟨c * n, by simpa only [pow_mul] using h.pow n⟩
theorem add (hf : Feasible f) (hg : Feasible g) : Feasible fun s => f s + g s :=
  let ⟨c, hf⟩ := hf
  let ⟨d, hg⟩ := hg
  have mono {e} (h : e ≤ c + d) : (fun s : ℕ => (2 ^ s : ℝ) ^ e) =O[atTop] fun s => (2 ^ s : ℝ) ^ (c + d) :=
    .of_norm_le fun s => by simpa using pow_le_pow_right₀ (one_le_pow₀ (M₀ := ℝ) one_le_two) h
  ⟨c + d, (hf.trans (mono le_self_add)).add (hg.trans (mono le_add_self))⟩

end Feasible

theorem negl_iff {ε : ℕ → ℝ} : Negl ε ↔ ∀ c : ℕ, ∀ᶠ s in atTop, |ε s| ≤ 1 / 2 ^ (c * s) := by
  have scaled (c s : ℕ) : |ε s| ≤ 1 / 2 ^ (c * s) ↔ |(2 ^ s) ^ c * ε s| ≤ 1 := by
    rw [le_div_iff₀' (by positivity), abs_mul, ← pow_mul', abs_pow, abs_two]
  simp only [scaled]
  exact ⟨fun h c => (h c).abs.eventually_le_const (by simp), fun h =>
    (superpolynomialDecay_iff_abs_isBoundedUnder ε (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).2 fun c => ⟨1, h c⟩⟩

namespace Negl
variable {ε δ f : ℕ → ℝ}

theorem le (h : Negl ε) (c : ℕ) : ∀ᶠ s in atTop, ε s ≤ 1 / 2 ^ (c * s) := (negl_iff.1 h c).mono fun _ => (le_abs_self _).trans
theorem of_le (h : Negl δ) (le : ∀ᶠ s in atTop, |ε s| ≤ δ s) : Negl ε :=
  h.trans_eventually_abs_le (le.mono fun _ le => le.trans (le_abs_self _))
theorem zero : Negl fun _ => 0 := superpolynomialDecay_zero _ _
theorem add (h : Negl ε) (h' : Negl δ) : Negl fun s => ε s + δ s := SuperpolynomialDecay.add h h'
protected theorem abs (h : Negl ε) : Negl fun s => |ε s| := h.trans_abs_le fun _ => (abs_abs _).le
theorem inv_two_pow {l : ℕ → ℕ} (h : ∀ c : ℕ, ∀ᶠ s in atTop, c * s ≤ l s) : Negl fun s => 1 / 2 ^ l s :=
  negl_iff.2 fun c => (h c).mono fun _ h => (abs_of_pos (by positivity)).trans_le (one_div_pow_le_one_div_pow_of_le one_le_two h)
theorem feasible_mul (hf : Feasible f) (h : Negl ε) : Negl fun s => f s * ε s := fun c =>
  let ⟨d, hf⟩ := hf
  ((isBigO_refl _ _).mul (hf.mul (isBigO_refl ε _))).trans_tendsto (h.param_pow_mul d c)
theorem mul_feasible (hf : Feasible f) (h : Negl ε) : Negl fun s => ε s * f s := by
  simpa only [mul_comm] using h.feasible_mul hf
theorem sqrt (h : Negl ε) : Negl fun s => √(ε s) := fun c => by
  simpa [pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] using (h (c * 2)).sqrt
/-- A change of the size parameter to a polynomially related, or larger, one. -/
theorem comp (h : Negl ε) {k : ℕ → ℕ} (C : ℕ) (large : ∀ᶠ s in atTop, s ≤ C * k s) (top : Tendsto k atTop atTop) :
    Negl fun s => ε (k s) := negl_iff.2 fun c => ((top.eventually (negl_iff.1 h (c * C))).and large).mono fun _ h =>
  h.1.trans (one_div_pow_le_one_div_pow_of_le one_le_two ((Nat.mul_le_mul_left c h.2).trans_eq (mul_assoc _ _ _).symm))

end Negl

/-- Proves `AtMostLinear f` by following the formula. -/
scoped syntax "at_most_linear" : tactic
/-- Proves `Feasible f` by following the formula. -/
scoped syntax "feasible" : tactic
/-- Proves `Negl ε` by following the formula. -/
scoped syntax "negligible" : tactic

macro_rules | `(tactic| at_most_linear) => `(tactic| with_reducible first
  | exact AtMostLinear.id | exact AtMostLinear.const _ | assumption | (apply AtMostLinear.add <;> at_most_linear)
  | (apply AtMostLinear.const_mul; at_most_linear) | (apply AtMostLinear.mul_const; at_most_linear)
  | (apply AtMostLinear.div; at_most_linear) | (apply AtMostLinear.sub; at_most_linear))
macro_rules | `(tactic| feasible) => `(tactic| with_reducible first
  | exact Feasible.const _ | assumption | (apply Feasible.add <;> feasible) | (apply Feasible.mul <;> feasible)
  | (apply Feasible.two_pow; at_most_linear) | (apply Feasible.natCast; at_most_linear) | (apply Feasible.pow; feasible))
macro_rules | `(tactic| negligible) => `(tactic| with_reducible first
  | assumption | exact Negl.zero | (apply Negl.add <;> negligible) | (apply Negl.sqrt; negligible)
  | (refine Negl.feasible_mul ?_ ?_; (· feasible); negligible) | (refine Negl.mul_feasible ?_ ?_; (· feasible); negligible))

example (ε : ℕ → ℝ) (h : Negl ε) (a : ℕ) : Negl fun s => 2 * √((2 ^ (a * s + s / 3) + 1) * ε s + ε s * s ^ 2) := by negligible

namespace Negligibly
variable {P Q : ℕ → ℝ → Prop}

theorem of_forall (h : ∀ c : ℕ, ∀ᶠ s in atTop, P s (1 / 2 ^ (c * s))) : Negligibly P := by
  classical
  refine ⟨fun s => 1 / 2 ^ (Nat.findGreatest (fun c => P s (1 / 2 ^ (c * s))) s * s), .inv_two_pow fun c => ?_,
    (h 0).mono fun s => Nat.findGreatest_spec (P := fun c => P s (1 / 2 ^ (c * s))) s.zero_le⟩
  exact ((h c).and (eventually_ge_atTop c)).mono fun s h =>
    Nat.mul_le_mul_right s (Nat.le_findGreatest (P := fun c => P s (1 / 2 ^ (c * s))) h.2 h.1)

theorem eventually (h : Negligibly P) (c : ℕ) : ∀ᶠ s in atTop, ∃ ε ≤ 1 / 2 ^ (c * s), P s ε :=
  let ⟨ε, small, h⟩ := h
  ((small.le c).and h).mono fun s h => ⟨ε s, h⟩

theorem mp (h : Negligibly P) (H : ∀ᶠ s in atTop, ∀ ε, P s ε → Q s ε) : Negligibly Q :=
  h.imp fun _ h => ⟨h.1, (H.and h.2).mono fun _ h => h.1 _ h.2⟩

/-- A change of the size parameter to a polynomially related, or larger, one. -/
theorem comp (h : Negligibly P) (k : ℕ → ℕ) (C : ℕ) (large : ∀ᶠ s in atTop, s ≤ C * k s) : Negligibly fun s => P (k s) := by
  obtain ⟨ε, small, h⟩ := h
  have top : Tendsto k atTop atTop := tendsto_atTop.2 fun b =>
    (large.and (eventually_gt_atTop (C * b))).mono fun s h => (Nat.lt_of_mul_lt_mul_left (h.2.trans_le h.1)).le
  exact ⟨_, small.comp C large top, top.eventually h⟩

end Negligibly
end OneHardCode
