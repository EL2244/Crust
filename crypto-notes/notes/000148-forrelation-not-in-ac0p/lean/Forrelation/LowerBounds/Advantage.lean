import Forrelation.Fooling
import Forrelation.LowerBounds.Coefficients
import Forrelation.Projections
import Forrelation.Score
import Shared.Complexity.Boolean.Smolensky

/-!
# The forrelated distribution fools polynomials (Theorem 6.6)

Here the two halves of the proof meet. A function needs a large level-two sum to notice `μ_N`, and a polynomial of low degree
has a small one: approximately by Proposition 5.2, and exactly, if its values are 0 and 1, by Theorem 1.4.
-/

noncomputable section
namespace Forrelation
open Complexity

variable {k d : ℕ} {K : Type} [Field K]

/-- How well the test `E` tells `μ_N` from the uniform distribution. -/
def advantage (E : Input k → Prop) : ℝ := |(forrelated k).pr E - (unif (Input k)).pr E|

/-- **Theorem 6.6(a).** -/
theorem advantage_polynomial_le : ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] (k d : ℕ) (P : Input k → K), 1 ≤ d →
    HasCubeDegreeLE P d → advantage (P · ≠ 0) ≤ C * (d ^ 4 / √(2 ^ k) : ℝ) ^ (1 / 5 : ℝ) := by
  classical
  obtain ⟨C, hC, score⟩ := levelTwoWithin_accepts
  refine ⟨3 + 1600 ^ 2 * C * 2 ^ 4, by positivity, fun K _ k d P hd hP => ?_⟩
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have root : 1 ≤ √(2 ^ k) := Real.one_le_sqrt.2 (one_le_pow₀ one_le_two)
  have fifth : ((d ^ 4 / √(2 ^ k) : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = d ^ 4 / √(2 ^ k) := by
    simpa using Real.rpow_inv_natCast_pow (x := d ^ 4 / √(2 ^ k)) (n := 5) (by positivity) (by norm_num)
  have hy : 0 < (d ^ 4 / √(2 ^ k) : ℝ) ^ (1 / 5 : ℝ) := by positivity
  generalize (d ^ 4 / √(2 ^ k) : ℝ) ^ (1 / 5 : ℝ) = y at *
  -- With `D = ⌈d / y⌉`, the errors `d / D` and `D⁴ / √N` are both `O(y)`.
  have large : 1 ≤ d / y := (one_le_div hy).2 <| le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) <|
    fifth.trans_le <| (div_le_self (by positivity) root).trans (pow_le_pow_right₀ hd' (by norm_num))
  obtain ⟨D, lower, upper⟩ : ∃ D : ℕ, d / y ≤ D ∧ D ≤ 2 * (d / y) :=
    ⟨⌈d / y⌉₊, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  have mean (μ : Law (Input k)) : μ.pr (P · ≠ 0) = μ.ex (accepts P) := μ.pr_eq _
  calc advantage (P · ≠ 0) ≤ 3 * d / D + 1600 ^ 2 * (C * D ^ 4) / √(2 ^ k) := by
        rw [advantage, mean, mean]
        exact (score K _ P d D hP (Nat.one_le_cast.1 (large.trans lower))).fooled
    _ ≤ 3 * d / (d / y) + 1600 ^ 2 * (C * (2 * (d / y)) ^ 4) / √(2 ^ k) := by gcongr
    _ = 3 * y + 1600 ^ 2 * C * 2 ^ 4 * (d ^ 4 / √(2 ^ k)) / y ^ 4 := by field_simp
    _ = _ := by rw [← fifth]; field_simp

/-- **Theorem 6.6(b).** -/
theorem advantage_boolean_le {f : Input k → Bool} (hd : 1 ≤ d) (hf : HasCubeDegreeLE (fun z => ((f z).toNat : K)) d) :
    advantage (f · = true) ≤ 1600 ^ 2 * Ξ d / √(2 ^ k) := by
  have levelTwo : LevelTwoWithin 0 (Ξ d) fun z => (f z).toNat := levelTwoWithin_of_levelL1 fun ρ => by
    -- A restriction of `f` also has degree at most `d`.
    let e := Fintype.equivFin (Variable k)
    rw [← levelL1_rename e]
    exact level_two_bound K _ d (fun x => f (ρ.fill (x ∘ e))) hd <| hf.comp_affine (g := fun x => ρ.fill (x ∘ e)) fun i =>
      hasCubeDegreeLE_comp_apply (fun b => if (ρ i).getD b then (1 : K) else 0) (e i)
  simpa [advantage, Law.pr_eq, Bool.toNat, Bool.cond_eq_ite] using levelTwo.fooled

/-- The advantage of a circuit, from the end of Section 6.4. For constant depth and quasi-polynomial size, a
polylogarithmic `t` makes it `polylog(N) / √N`. -/
theorem advantage_circuit_le {p s h t : ℕ} [Fact p.Prime] {f : Input k → Bool} (hf : InSizeDepth (.andOrMod p) f s h)
    (ht : 1 ≤ t) : advantage (f · = true) ≤ 1600 ^ 2 * Ξ (((p - 1) * t) ^ h) / √(2 ^ k) + 2 * (s / p ^ t) := by
  -- Approximate the circuit under an even mixture of the two distributions.
  obtain ⟨g, degree, error⟩ := (hf.razborov_smolensky ht).exists_close <|
    (unif Bool).bind fun b => if b then forrelated k else unif (Input k)
  simp only [Law.pr_bind, ex_unif_bool, Bool.false_eq_true, ite_true, ite_false] at error
  have close (μ : Law (Input k)) : |μ.pr (g · = true) - μ.pr (f · = true)| ≤ μ.pr fun z => g z ≠ f z :=
    close_map_map μ g f (· = true)
  have fooled := advantage_boolean_le (K := ZMod p) (f := g)
    (Nat.pow_pos (Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) ht)) (degree.congr fun z => by cases g z <;> simp)
  rw [advantage, abs_le] at *
  constructor <;> linarith [abs_le.1 (close (forrelated k)), abs_le.1 (close (unif _))]

end Forrelation
