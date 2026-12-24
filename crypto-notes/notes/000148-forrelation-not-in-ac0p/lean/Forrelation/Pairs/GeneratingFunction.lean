import Forrelation.Background.Averaging
import Forrelation.Pairs.Operators

/-!
# Sums over the variables are derivatives (Lemma 5.1)

The generating function `⟨h⟩` of a quantity is a weighted sum of its values on the subcubes of monomials. It has three
parameters `(x, y, z)`. They give `q = exp (x + y)`, and `α = exp (z - g y)` for a variable of weight `g`, up to a constant
factor. These coordinates are chosen so that the three partial derivatives are exactly the three operators `u - X`, `u - Y`
and `Z` whose squares we need. This is the counterpart of the Margulis–Russo formula.
-/

noncomputable section
namespace Forrelation
open Finset Function Real
open Complexity (Restriction)

variable {ι : Type}

/-- The part of a generating function that does not vary. Ordinarily the bias is 1/2. A variable with rate 0 is never free,
and if its bias is 0 or 1, then it is always deleted or always contracted. -/
structure Profile (ι : Type) where
  weight : ι → ℕ
  bias : ι → ℝ
  rate : ι → ℝ

/-- The parameter `q` that weighs the degrees. -/
def Params.q (t : Params) : ℝ := exp (t 0 + t 1)

theorem Params.q_pos (t : Params) : 0 < t.q := exp_pos _

@[fun_prop] theorem Params.continuous_q : Continuous Params.q := by
  unfold Params.q
  fun_prop

namespace Profile
variable (p : Profile ι)

/-- The factor of a free variable. -/
def α (t : Params) (i : ι) : ℝ := p.rate i * exp (t 2 - p.weight i * t 1)

/-- The factors of a variable that is free, deleted or contracted. -/
def factor (t : Params) (i : ι) : Option Bool → ℝ
  | none => p.α t i
  | some false => 1 - p.bias i - p.α t i
  | some true => p.bias i / t.q ^ p.weight i - p.α t i

@[fun_prop] theorem continuous_α (i : ι) : Continuous (p.α · i) := by
  unfold α
  fun_prop

@[fun_prop] theorem continuous_factor (i : ι) : ∀ s, Continuous (p.factor · i s)
  | none => p.continuous_α i
  | some false => continuous_const.sub (p.continuous_α i)
  | some true => (continuous_const.div₀ (Params.continuous_q.pow _) fun t => (pow_pos t.q_pos _).ne').sub (p.continuous_α i)

variable [Fintype ι] [DecidableEq ι]

/-- The term of the generating function `⟨h⟩` in which the degrees are at most `u`. -/
def gen (u : ℕ) (h : Quantity ι) (t : Params) : ℝ := t.q ^ u * restrictionSum (p.factor t) fun ρ => h (subcube ρ)

variable {u : ℕ} {h h' : Quantity ι} {t : Params}

@[fun_prop] theorem continuous_gen (u : ℕ) (h : Quantity ι) : Continuous (p.gen u h) :=
  (Params.continuous_q.pow u).mul (continuous_restrictionSum p.continuous_factor fun _ => continuous_const)

theorem gen_add : p.gen u (fun S => h S + h' S) t = p.gen u h t + p.gen u h' t := by
  simp only [gen, restrictionSum_add, mul_add]

theorem gen_const_mul (a : ℝ) : p.gen u (fun S => a * h S) t = a * p.gen u h t := by
  simp only [gen, restrictionSum_const_mul, mul_left_comm a]

theorem gen_sum {A : Type} (s : Finset A) (h : A → Quantity ι) :
    p.gen u (fun S => ∑ a ∈ s, h a S) t = ∑ a ∈ s, p.gen u (h a) t := by
  simp only [gen, restrictionSum_sum, mul_sum]

theorem gen_mono (nonneg : ∀ i s, 0 ≤ p.factor t i s) (le : ∀ S, h S ≤ h' S) : p.gen u h t ≤ p.gen u h' t :=
  mul_le_mul_of_nonneg_left (restrictionSum_mono nonneg fun _ => le _) (pow_pos t.q_pos u).le

theorem gen_nonneg (nonneg : ∀ i s, 0 ≤ p.factor t i s) (le : ∀ S, 0 ≤ h S) : 0 ≤ p.gen u h t :=
  mul_nonneg (pow_pos t.q_pos u).le (restrictionSum_nonneg nonneg fun _ => le _)

/-! ## The normalization -/

/-- The probability of the monomial `T`, if each variable is included with its bias. -/
def chance (T : ι → Bool) : ℝ := ∏ i, if T i then p.bias i else 1 - p.bias i

theorem sum_chance : ∑ T, p.chance T = 1 := by
  simpa [chance] using (Fintype.prod_sum fun i (a : Bool) => if a then p.bias i else 1 - p.bias i).symm

theorem chance_nonneg (nonneg : ∀ i s, 0 ≤ p.factor t i s) (T : ι → Bool) : 0 ≤ p.chance T := prod_nonneg fun i _ => by
  have sum := add_nonneg (nonneg i (some (T i))) (nonneg i none)
  cases e : T i <;> simp only [e, factor, sub_add_cancel] at sum
  · exact sum
  · simpa using (le_div_iff₀ (pow_pos t.q_pos _)).1 sum

/-- **Lemma 9.8(c).** A monomial at depth `k` below the bound on the degree counts `q ^ k` times its probability. So the sum
over all monomials does not grow with the number of variables. -/
theorem gen_countOne (T : ι → Bool) (k : ℕ) : p.gen (degree p.weight T + k) (countOne T) t = t.q ^ k * p.chance T := by
  simp only [gen, countOne_subcube]
  rw [restrictionSum_prod fun i s => if s ≠ some (!T i) then 1 else 0, add_comm, pow_add, mul_assoc, degree,
    ← prod_pow_eq_pow_sum, prod_filter, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  cases T i <;> simp [factor, mul_div_cancel₀ _ (pow_pos t.q_pos (p.weight i)).ne']

end Profile

/-! ## The derivatives -/

variable [Fintype ι] [DecidableEq ι]

/-- A sum over subcubes splits into three parts, by the state of the variable `i`. Deletion and contraction move the factor of
the free state to one of the other two parts, and discard the third. -/
theorem exists_parts (c : ι → Option Bool → ℝ) {h : Quantity ι} (empty : h ∅ = 0) (i : ι) : ∃ part : Option Bool → ℝ,
    (∀ e, (restrictionSum (update c i e) fun ρ => h (subcube ρ)) = ∑ s, e s * part s) ∧
    ∀ a, (restrictionSum c fun ρ => h (subcube ρ ∩ half i a)) = (c i none + c i (some a)) * part (some a) := by
  refine ⟨fun s => restrictionSum (update c i fun s' => if s' = s then 1 else 0) fun ρ => h (subcube ρ),
    fun e => ?_, fun a => ?_⟩
  · simp only [restrictionSum, prod_update_factor, mul_sum]
    rw [sum_comm]
    simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_assoc]
  · rw [add_mul, ← restrictionSum_of_free]
    simp only [restrictionSum, prod_update_factor, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ρ _ => ?_
    rw [← mul_prod_erase _ _ (mem_univ i)]
    rcases state : ρ i with _ | a'
    · simp [subcube_inter_half_of_free state]
    · rw [subcube_inter_half_of_fixed state]
      cases a <;> cases a' <;> simp [empty, mul_assoc]

/-- The factors that take the loss from fixing a variable. -/
def lossFactor : Option Bool → ℝ
  | none => 1
  | some _ => -1

theorem restrictionSum_opZ (c : ι → Option Bool → ℝ) {h : Quantity ι} (empty : h ∅ = 0) (i : ι) :
    (restrictionSum c fun ρ => opZ i h (subcube ρ)) =
      restrictionSum (update c i fun s => c i none * lossFactor s) fun ρ => h (subcube ρ) := by
  obtain ⟨part, replaced, fixed⟩ := exists_parts c empty i
  have whole := replaced (c i)
  rw [update_eq_self] at whole
  simp only [opZ_apply, restrictionSum_sub, replaced, fixed, whole, sum_states, lossFactor]
  ring

namespace Profile
variable (p : Profile ι) (u : ℕ) {h : Quantity ι}

/-- **Lemma 5.1.** The gradient of `⟨h⟩` is `(⟨(u - X) h⟩, ⟨(u - Y) h⟩, ⟨Z h⟩)`. -/
theorem hasDerivAt_gen (empty : h ∅ = 0) {γ : ℝ → Params} {v : Params} {s : ℝ} (hγ : ∀ k, HasDerivAt (γ · k) (v k) s) :
    HasDerivAt (fun s => p.gen u h (γ s)) (v 0 * p.gen u (slack p.weight u opX h) (γ s) +
      v 1 * p.gen u (slack p.weight u opY h) (γ s) + v 2 * p.gen u (fun S => ∑ i, opZ i h S) (γ s)) s := by
  have power (n : ℕ) : HasDerivAt (fun s => (γ s).q ^ n) ((γ s).q ^ n * (n * (v 0 + v 1))) s := by
    simpa only [Params.q, exp_nat_mul] using (((hγ 0).fun_add (hγ 1)).const_mul (n : ℝ)).exp
  let α' (i : ι) := p.α (γ s) i * (v 2 - p.weight i * v 1)
  have free (i : ι) : HasDerivAt (fun s => p.α (γ s) i) (α' i) s :=
    ((((hγ 2).sub ((hγ 1).const_mul _)).exp).const_mul _).congr_deriv (mul_assoc ..).symm
  let factor' (i : ι) : Option Bool → ℝ
    | none => α' i
    | some false => -α' i
    | some true => -(p.bias i / (γ s).q ^ p.weight i * (p.weight i * (v 0 + v 1))) - α' i
  have factors (i : ι) : ∀ state, HasDerivAt (fun s => p.factor (γ s) i state) (factor' i state) s
    | none => free i
    | some false => (free i).const_sub _
    | some true => by
      have ne := (pow_pos (γ s).q_pos (p.weight i)).ne'
      exact (((hasDerivAt_const s _).div (power _) ne).congr_deriv (by field_simp; ring)).sub (free i)
  -- The derivative of the factors of one variable acts as a combination of its three operators.
  have one (i : ι) : (restrictionSum (update (p.factor (γ s)) i (factor' i)) fun ρ => h (subcube ρ)) =
      v 2 * (restrictionSum (p.factor (γ s)) fun ρ => opZ i h (subcube ρ)) -
      v 0 * (p.weight i * restrictionSum (p.factor (γ s)) fun ρ => opX i h (subcube ρ)) -
      v 1 * (p.weight i * restrictionSum (p.factor (γ s)) fun ρ => opY i h (subcube ρ)) := by
    obtain ⟨part, replaced, fixed⟩ := exists_parts (p.factor (γ s)) empty i
    have whole := replaced (p.factor (γ s) i)
    rw [update_eq_self] at whole
    simp only [opX_apply, opY_apply, opZ_apply, restrictionSum_sub, replaced, fixed, whole]
    simp only [sum_states, factor, factor', α']
    ring
  refine ((power u).mul (hasDerivAt_restrictionSum (c := fun s => p.factor (γ s)) factors _)).congr_deriv ?_
  simp only [one, gen, slack_apply, restrictionSum_sub, restrictionSum_sum, restrictionSum_const_mul, sum_sub_distrib,
    ← mul_sum]
  ring

theorem hasPartial_x (empty : h ∅ = 0) : HasPartial 0 (p.gen u h) (p.gen u (slack p.weight u opX h)) := fun t s => by
  simpa using p.hasDerivAt_gen u empty (hasDerivAt_pi.1 (hasDerivAt_update t 0 s))

theorem hasPartial_y (empty : h ∅ = 0) : HasPartial 1 (p.gen u h) (p.gen u (slack p.weight u opY h)) := fun t s => by
  simpa using p.hasDerivAt_gen u empty (hasDerivAt_pi.1 (hasDerivAt_update t 1 s))

theorem hasPartial_z (empty : h ∅ = 0) : HasPartial 2 (p.gen u h) (p.gen u fun S => ∑ i, opZ i h S) := fun t s => by
  simpa using p.hasDerivAt_gen u empty (hasDerivAt_pi.1 (hasDerivAt_update t 2 s))

end Profile
end Forrelation
