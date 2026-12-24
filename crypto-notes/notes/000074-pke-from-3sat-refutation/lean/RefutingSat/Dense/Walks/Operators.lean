import RefutingSat.Dense.Walks.Absorbing

/-!
# Walks act on functions of the state

The *energy* of a function says how much a random word changes it. Its *defect* at a letter says how far absorbing this
letter is from multiplying the function by a sign. The best signs form an assignment. The main lemma of this file
serves both Lemma 10.8 and Lemma 10.10: if the letters of a word have small defects and the word hardly changes the
function, then the signs of its letters multiply to 1.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity

/-! ## Inner products -/

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω] (f g k : Ω → ℝ) (c : ℝ)

/-- The inner product, as a mean. -/
def dot : ℝ := (unif Ω).ex fun S => f S * g S

theorem dot_comm : dot f g = dot g f := by simp only [dot, mul_comm]

theorem dot_self_nonneg : 0 ≤ dot f f := Law.ex_nonneg _ _ fun _ => mul_self_nonneg _

@[simp] theorem add_dot : dot (f + g) k = dot f k + dot g k := by simp only [dot, Pi.add_apply, add_mul, Law.ex_add]

@[simp] theorem sub_dot : dot (f - g) k = dot f k - dot g k := by simp only [dot, Pi.sub_apply, sub_mul, Law.ex_sub]

@[simp] theorem smul_dot : dot (c • f) g = c * dot f g := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Law.ex_const_mul]

@[simp] theorem dot_add : dot k (f + g) = dot k f + dot k g := by simp only [dot_comm k, add_dot]

@[simp] theorem dot_sub : dot k (f - g) = dot k f - dot k g := by simp only [dot_comm k, sub_dot]

@[simp] theorem dot_smul : dot g (c • f) = c * dot g f := by simp only [dot_comm g, smul_dot]

theorem two_mul_dot_le : 2 * c * dot f g ≤ c ^ 2 * dot f f + dot g g := by
  have := dot_self_nonneg (c • f - g)
  simp only [sub_dot, dot_sub, smul_dot, dot_smul, dot_comm g f] at this
  linarith

end

/-! ## The action of a word -/

variable {V I : Type} (H : System V I) (w w' : List V) (f g : (I → V) → ℝ)

/-- The mean of `f` at the end of a walk with the letters `w`, as a function of the start. -/
def act (S : I → V) : ℝ := (run H w S).ex f

@[simp] theorem act_nil : act H [] f = f := rfl

theorem act_cons (a : V) : act H (a :: w) f = act H [a] (act H w f) := rfl

theorem act_append : act H (w ++ w') f = act H w (act H w' f) := funext fun S => ex_run_append H w w' S f

@[simp] theorem act_add : act H w (f + g) = act H w f + act H w g := funext fun _ => Law.ex_add _ f g

@[simp] theorem act_sub : act H w (f - g) = act H w f - act H w g := funext fun _ => Law.ex_sub _ f g

@[simp] theorem act_smul (c : ℝ) : act H w (c • f) = c • act H w f := funext fun _ => Law.ex_const_mul _ c f

/-- The last state of a walk with random letters. -/
def kernel (μ : Law (Equation V)) (S : I → V) : Law (I → V) := μ.bind fun e => run H e.1 S

/-- The action of a random word. -/
def smooth (μ : Law (Equation V)) (f : (I → V) → ℝ) (S : I → V) : ℝ := (kernel H μ S).ex f

theorem smooth_add (μ ν : Law (Equation V)) : smooth H (add μ ν) f = smooth H μ (smooth H ν f) := by
  funext S
  simp only [smooth, kernel, add, Law.ex_bind, Law.ex_map, ex_run_append]
  exact μ.ex_congr fun e => Law.ex_comm _ _ _

variable [Fintype V] [Nonempty V] [Fintype I]

/-- How much a random word changes `f`. -/
def energy (μ : Law (Equation V)) (f : (I → V) → ℝ) : ℝ := μ.ex fun e => dot f f - dot f (act H e.1 f)

/-- The assignment that belongs to `f`: absorbing `a` is closest to multiplying `f` by the sign of this bit. -/
def signs (f : (I → V) → ℝ) (a : V) : F2 := if dot f (act H [a] f) < 0 then 1 else 0

/-- How far absorbing `a` is from multiplying `f` by a sign. -/
def defect (f : (I → V) → ℝ) (a : V) : ℝ := dot f f - |dot f (act H [a] f)|

theorem defect_eq (a : V) : defect H f a = dot f f - bitSign (signs H f a) * dot f (act H [a] f) := by
  unfold defect signs
  split_ifs with neg
  · rw [bitSign_one, abs_of_neg neg, neg_one_mul]
  · rw [bitSign_zero, abs_of_nonneg (not_lt.1 neg), one_mul]

theorem defect_le (a : V) (b : F2) : defect H f a ≤ dot f f - bitSign b * dot f (act H [a] f) :=
  sub_le_sub_left ((le_abs_self _).trans (by rw [abs_mul, abs_bitSign, one_mul])) _

theorem defect_le_dot (a : V) : defect H f a ≤ dot f f := sub_le_self _ (abs_nonneg _)

theorem dot_smooth (μ : Law (Equation V)) : dot g (smooth H μ f) = μ.ex fun e => dot g (act H e.1 f) := by
  simp only [dot, smooth, kernel, Law.ex_bind, act, ← μ.ex_const_mul]
  exact Law.ex_comm _ _ _

theorem energy_eq (μ : Law (Equation V)) : energy H μ f = dot f f - dot f (smooth H μ f) := by
  rw [energy, Law.ex_sub, Law.ex_const, dot_smooth]

namespace Reversible
variable {H} (h : Reversible H)
include h

theorem dot_act : dot g (act H w f) = dot (act H w.reverse g) f := by
  simpa only [dot, act, Law.ex_const_mul, Law.ex_mul_const] using h.ex_run w fun S T => g S * f T

theorem contracts : dot (act H w f) (act H w f) ≤ dot f f := by
  simp only [dot, ← sq]
  exact (Law.ex_mono _ fun S => Law.ex_sq_le _ f).trans (h.stationary w _).le

theorem abs_dot_act_le : |dot f (act H w f)| ≤ dot f f := by
  have := h.contracts w f
  exact abs_le.2 ⟨by linarith [two_mul_dot_le f (act H w f) (-1)], by linarith [two_mul_dot_le f (act H w f) 1]⟩

theorem dot_act_le : dot f (act H w f) ≤ dot f f := (le_abs_self _).trans (h.abs_dot_act_le w f)

theorem defect_nonneg (a : V) : 0 ≤ defect H f a := sub_nonneg.2 (h.abs_dot_act_le [a] f)

theorem energy_nonneg (μ : Law (Equation V)) : 0 ≤ energy H μ f :=
  μ.ex_nonneg _ fun e => sub_nonneg.2 (h.dot_act_le e.1 f)

theorem ex_kernel (μ : Law (Equation V)) : ((unif _).ex fun S => (kernel H μ S).ex f) = (unif _).ex f := by
  simp only [kernel, Law.ex_bind]
  rw [Law.ex_comm]
  simp only [h.stationary, Law.ex_const]

/-- The energy is half the mean square of the change. -/
theorem ex_sub_sq (μ : Law (Equation V)) :
    ((unif _).ex fun S => (kernel H μ S).ex fun T => (f S - f T) ^ 2) = 2 * energy H μ f := by
  simp only [sub_sq, Law.ex_add, Law.ex_sub, Law.ex_const, mul_assoc, Law.ex_const_mul, h.ex_kernel]
  simp only [energy_eq, dot, smooth, sq]
  ring

/-- A word acts almost as the product of the signs of its letters. -/
theorem act_sub_signs :
    dot (act H w f - bitSign (total (signs H f) w) • f) (act H w f - bitSign (total (signs H f) w) • f) ≤
      2 * w.length * total (defect H f) w := by
  induction w with
  | nil => simp [dot]
  | cons a w ih =>
    generalize hs : bitSign (total (signs H f) w) = s at ih
    generalize hy : act H w f - s • f = y at ih
    obtain ⟨x, hx⟩ : ∃ x, s • (act H [a] f - bitSign (signs H f a) • f) = x := ⟨_, rfl⟩
    have split : act H (a :: w) f - bitSign (total (signs H f) (a :: w)) • f = x + act H [a] y := by
      rw [← hx, ← hy, act_cons, total_cons, bitSign_add, hs, act_sub, act_smul]
      funext S
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have first : dot x x ≤ 2 * defect H f a := by
      rw [← hx, smul_dot, dot_smul, ← mul_assoc, ← hs, bitSign_mul_self, one_mul, defect_eq]
      simp only [sub_dot, dot_sub, smul_dot, dot_smul, dot_comm (act H [a] f) f]
      rcases bitSign_eq_or (signs H f a) with e | e <;> rw [e] <;> linarith [h.contracts [a] f]
    have rest := (h.contracts [a] y).trans ih
    have cross : 2 * dot x (act H [a] y) ≤ w.length * dot x x + 2 * total (defect H f) w := by
      rcases w with _ | ⟨b, w⟩
      · simp only [← hy, ← hs, total_nil, bitSign_zero, act_nil, act_sub, act_smul, dot_sub, dot_smul]
        simp
      · have pos : (0 : ℝ) < (b :: w).length := Nat.cast_pos.2 w.length.succ_pos
        exact le_of_mul_le_mul_left (by linarith [two_mul_dot_le x (act H [a] y) (b :: w).length]) pos
    rw [split, add_dot, dot_add, dot_add, dot_comm (act H [a] y) x, List.length_cons, total_cons, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left first (Nat.cast_nonneg (α := ℝ) w.length)]

/-- If the signs of a word multiply to `-1`, then it changes `f` a lot, or its letters have large defects. -/
theorem odd_word (odd : total (signs H f) w ≠ 0) :
    dot f (act H w f) ≤ w.length / 2 * total (defect H f) w := by
  have := h.act_sub_signs w f
  rw [F2.eq_one_of_ne_zero odd, bitSign_one] at this
  simp only [sub_dot, dot_sub, smul_dot, dot_smul, dot_comm (act H w f) f] at this
  linarith [two_mul_dot_le f (act H w f) 1]

end Reversible

end RefutingSat.Dense.Walks
