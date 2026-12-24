import Shared.Probability.Basic

/-!
# Using one instance for all tosses

The solver for SD derives all its tosses from the single matrix H that it is given, so the probabilities of its coins
depend on H. This dependence may be ignored if its variance is small compared with the inverse of the number of
tosses. The proof follows the likelihood ratio Z of the results so far, and shows that each toss adds little to the
mean of max(0, 1 - Z)².
-/

noncomputable section
namespace ConstantNoise
variable {C α β Ω : Type} {allowed : C → Prop} {R R' : ℕ}

/-- `A coin` is the result of a procedure that makes at most `R` tosses, of allowed coins, where a toss of `c` has the
law `coin c`. The procedure chooses each coin from its own random bits and the earlier results. -/
inductive Tosses (allowed : C → Prop) : ℕ → ((C → Law Bool) → Law α) → Prop
  | pure {R : ℕ} (a : α) : Tosses allowed R fun _ => .pure a
  | draw {R : ℕ} {Ω : Type} (μ : Law Ω) {next : Ω → (C → Law Bool) → Law α} :
      (∀ ω ∈ μ.support, Tosses allowed R (next ω)) → Tosses allowed R fun coin => μ.bind fun ω => next ω coin
  | toss {R : ℕ} {c : C} {next : Bool → (C → Law Bool) → Law α} : allowed c →
      (∀ b, Tosses allowed R (next b)) → Tosses allowed (R + 1) fun coin => (coin c).bind fun b => next b coin

namespace Tosses
variable {A : (C → Law Bool) → Law α}

theorem mono (h : Tosses allowed R A) (le : R ≤ R') : Tosses allowed R' A := by
  induction h generalizing R' with
  | pure a => exact .pure a
  | draw μ _ ih => exact .draw μ fun ω hω => ih ω hω le
  | toss ok _ ih =>
    obtain ⟨R', rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    exact .toss ok fun b => ih b (by omega)

/-- What follows matters only for the results that can occur. -/
theorem bind {B : α → (C → Law Bool) → Law β} (h : Tosses allowed R A)
    (next : ∀ a ∈ (A fun _ => unif Bool).support, Tosses allowed R' (B a)) :
    Tosses allowed (R' + R) fun coin => (A coin).bind fun a => B a coin := by
  induction h with
  | pure a => exact (next a (by simp [Law.support_pure])).mono (by omega)
  | draw μ _ ih => exact Tosses.draw μ fun ω hω => ih ω hω fun a ha => next a (Law.mem_support_bind.2 ⟨ω, hω, ha⟩)
  | toss ok _ ih =>
    exact Tosses.toss ok fun b => ih b fun a ha => next a (Law.mem_support_bind.2 ⟨b, mem_support_unif b, ha⟩)

theorem map (h : Tosses allowed R A) (f : α → β) : Tosses allowed R fun coin => (A coin).map f :=
  (h.bind (R' := 0) fun a _ => .pure (f a)).mono (by omega)

theorem once {c : C} (ok : allowed c) : Tosses allowed 1 fun coin => coin c :=
  Tosses.toss (R := 0) ok fun b => .pure b

theorem iid (h : Tosses allowed 1 A) (N : ℕ) : Tosses allowed N fun coin => (A coin).iid (Fin N) := by
  induction N with
  | zero =>
    simp only [Law.iid, Law.pi_of_isEmpty _ (Fin.elim0 : Fin 0 → α)]
    exact .pure _
  | succ N ih =>
    simp only [Law.iid, Law.pi_finCons]
    exact h.bind fun a _ => ih.map _

end Tosses

/-- How far a likelihood ratio falls short of 1, squared. -/
def shortfall (z : ℝ) : ℝ := max 0 (1 - z) ^ 2

theorem shortfall_mul_le {z : ℝ} (hz : 0 ≤ z) {d : ℝ} (hd : -1 ≤ d) :
    shortfall (z * (1 + d)) ≤ shortfall z - 2 * max 0 (1 - z) * z * d + d ^ 2 := by
  have sq (u : ℝ) : max 0 u ^ 2 ≤ u ^ 2 := by
    rcases le_total 0 u with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h]; nlinarith
  unfold shortfall
  rcases le_total z 1 with h | h
  · rw [max_eq_right (sub_nonneg.2 h)]
    nlinarith [sq (1 - z * (1 + d)), mul_nonneg (sq_nonneg d) (mul_nonneg (sub_nonneg.2 h) (add_nonneg zero_le_one hz))]
  · rw [max_eq_left (sub_nonpos.2 h)]
    have : max 0 (1 - z * (1 + d)) ≤ max 0 (-d) := max_le_max le_rfl (by nlinarith)
    nlinarith [sq (-d), le_max_left 0 (1 - z * (1 + d))]

variable {instances : Law Ω} {v : ℝ}

/-- One toss multiplies the likelihood ratio by a factor, which adds at most 2 v to the mean shortfall. -/
theorem exists_likelihood_factor {real : Ω → Law Bool} {ideal : Law Bool} (v0 : 0 ≤ v)
    (variance : ∀ b, (instances.ex fun H => ((real H).mass b - ideal.mass b) ^ 2) ≤ v * ideal.mass b) :
    ∃ factor : Bool → Ω → ℝ, (∀ b H, 0 ≤ factor b H) ∧
      (∀ H ∈ instances.support, ∀ φ, (real H).ex φ = ideal.ex fun b => factor b H * φ b) ∧
      ∀ Z : Ω → ℝ, (∀ H, 0 ≤ Z H) → (ideal.ex fun b => instances.ex fun H => shortfall (Z H * factor b H)) ≤
        (instances.ex fun H => shortfall (Z H)) + 2 * v := by
  let factor (b : Bool) (H : Ω) := (real H).mass b / ideal.mass b
  have nonneg (b H) : 0 ≤ factor b H := div_nonneg (Law.mass_nonneg _ _) (Law.mass_nonneg _ _)
  have density (H) (hH : H ∈ instances.support) (φ) : (real H).ex φ = ideal.ex fun b => factor b H * φ b := by
    rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases zero : ideal.mass b = 0
    · have := (instances.ex_eq_zero_iff fun H => sq_nonneg ((real H).mass b - ideal.mass b)).1
        (le_antisymm ((variance b).trans (by rw [zero, mul_zero])) (Law.ex_nonneg _ _ fun _ => sq_nonneg _)) H hH
      have : (real H).mass b = 0 := by simpa [zero] using this
      simp [zero, this]
    · simp only [factor]; field_simp
  have second (b) : (ideal.mass b * instances.ex fun H => (factor b H - 1) ^ 2) ≤ v := by
    rcases (ideal.mass_nonneg b).eq_or_lt with zero | pos
    · rwa [← zero, zero_mul]
    · refine le_trans (le_of_eq ?_) ((div_le_iff₀ pos).2 (variance b))
      rw [← Law.ex_const_mul, ← Law.ex_div_const]
      exact Law.ex_congr _ fun H => by simp only [factor]; field_simp
  refine ⟨factor, nonneg, density, fun Z Z0 => ?_⟩
  calc _ ≤ instances.ex fun H => shortfall (Z H) + ideal.ex fun b => (factor b H - 1) ^ 2 := by
        rw [Law.ex_comm]
        refine Law.ex_mono_support _ fun H hH => ?_
        have mean : (ideal.ex fun b => factor b H) = 1 := by simpa using (density H hH fun _ => 1).symm
        have := ideal.ex_mono fun b => shortfall_mul_le (Z0 H) (d := factor b H - 1) (by linarith [nonneg b H])
        simpa only [add_sub_cancel, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const, mean, sub_self, mul_zero,
          sub_zero] using this
    _ ≤ _ := by
        rw [Law.ex_add, Law.ex_comm, ideal.ex_eq_sum_mass, Fintype.sum_bool]
        linarith [second true, second false]

/-- **Reusing an instance.** If the probability of each result has a variance of at most `v` times its ideal value,
then `R` tosses may be taken as ideal at a loss of √(2 R v). This is the best value of the bound below. -/
theorem reusing_an_instance {A : (C → Law Bool) → Law α} (tosses : Tosses allowed R A) {real : Ω → C → Law Bool}
    {ideal : C → Law Bool} (v0 : 0 ≤ v) (variance : ∀ c, allowed c → ∀ b,
      (instances.ex fun H => ((real H c).mass b - (ideal c).mass b) ^ 2) ≤ v * (ideal c).mass b)
    (success : Ω → α → Prop) {s : ℝ} (s0 : 0 < s) :
    (instances.ex fun H => (A ideal).pr (success H)) ≤
      (instances.ex fun H => (A (real H)).pr (success H)) + (1 / (4 * s) + s * (2 * v * R)) := by
  classical
  suffices general : ∀ Z : Ω → ℝ, (∀ H, 0 ≤ Z H) → (instances.ex fun H => (A ideal).pr (success H)) ≤
      (instances.ex fun H => Z H * (A (real H)).pr (success H)) + s * (instances.ex fun H => shortfall (Z H)) +
        (1 / (4 * s) + s * (2 * v * R)) by
    simpa [shortfall] using general (fun _ => 1) fun _ => zero_le_one
  induction tosses with
  | @pure R a =>
    intro Z Z0
    rw [← Law.ex_const_mul, ← Law.ex_add, ← instances.ex_const (_ + s * (2 * v * R)), ← Law.ex_add]
    refine Law.ex_mono _ fun H => ?_
    have tangent : max 0 (1 - Z H) ≤ s * shortfall (Z H) + 1 / (4 * s) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), shortfall]
      nlinarith [sq_nonneg (2 * s * max 0 (1 - Z H) - 1)]
    have : 0 ≤ s * (2 * v * R) := by positivity
    rw [Law.pr_pure]
    split_ifs <;> linarith [le_max_left 0 (1 - Z H), le_max_right 0 (1 - Z H)]
  | draw μ _ ih =>
    intro Z Z0
    have := μ.ex_mono_support fun ω hω => ih ω hω Z Z0
    rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const, Law.ex_comm μ, Law.ex_comm μ] at this
    simpa only [Law.pr_bind, Law.ex_const_mul] using this
  | @toss R c next ok _ ih =>
    intro Z Z0
    obtain ⟨factor, nonneg, density, small⟩ := exists_likelihood_factor v0 (variance c ok)
    have := (ideal c).ex_mono fun b => ih b (fun H => Z H * factor b H) fun H => mul_nonneg (Z0 H) (nonneg b H)
    rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul] at this
    have same : (instances.ex fun H => Z H * ((real H c).bind fun b => next b (real H)).pr (success H)) =
        (ideal c).ex fun b => instances.ex fun H => Z H * factor b H * (next b (real H)).pr (success H) := by
      rw [Law.ex_comm]
      refine Law.ex_congr_support _ fun H hH => ?_
      simp only [Law.pr_bind, density H hH, mul_assoc, Law.ex_const_mul]
    rw [same]
    simp only [Law.pr_bind]
    rw [Law.ex_comm]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (small Z Z0) s0.le]

end ConstantNoise
