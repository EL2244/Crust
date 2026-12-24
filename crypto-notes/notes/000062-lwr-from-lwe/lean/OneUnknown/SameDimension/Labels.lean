import OneUnknown.Rounding.Repair
import OneUnknown.SameDimension.Square

/-!
# Choosing the labels with no new unknown (Step 2 of Theorem 6.2)

For each vector `v` we turn a solver `D` for LWR into a solver `D_v` for LWE. It announces the labels `⌊v⌉`, and guesses
that the error of its first sample is `x₀`. If it is right, then that sample is an exact equation, with which it slides
the inner products of the others to `v - e`.
-/

noncomputable section
namespace OneUnknown
open Matrix

variable {n m q p : ℕ} [NeZero q]

/-- Add `d` to the inner products by means of the equation `(z, h)`. If `h` is not a unit, then nothing is added. -/
def slide (A : Matrix (Fin m) (Fin n) (ZMod q)) (z : Fin n → ZMod q) (h : ZMod q) (d : Fin m → ZMod q) :=
  A + vecMulVec (Ring.inverse h • d) z

variable (D : Solver (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)) Bool) (o : ℤ)

/-- The paper's `D_v`. -/
def withLabels (x₀ : ZMod q) (v : Fin m → ZMod q) (x : Samples (Fin (m + 1)) (Fin n) q) : Law Bool :=
  D (slide (of fun i => x.1 i.succ) (x.1 0) (x.2 0 - x₀) (v - Fin.tail x.2), roundTo p o ∘ v)

/-- The paper's `H_s(y, x)`: how much more often `D` accepts the labels `y` once the inner products have been slid to
`x`. -/
def response (s : Fin n → ZMod q) (y : Fin m → ZMod p) (x : Fin m → ZMod q) : ℝ :=
  𝔼 z : _, (𝔼 A : _, accepts D (slide A z (z ⬝ᵥ s) (x - A *ᵥ s), y) - 𝔼 A : _, accepts D (A, y))

theorem ex_firstRow (F : Matrix (Fin (m + 1)) (Fin n) (ZMod q) → ℝ) :
    𝔼 A' : _, F A' = 𝔼 z : Fin n → ZMod q, 𝔼 A : Matrix (Fin m) (Fin n) (ZMod q), F (of (Fin.cons z (A ·))) :=
  (ex_join (fun z (A : Matrix _ _ _) => of (Fin.cons z (A ·))) (fun A' => (A' 0, of fun i => A' i.succ))
    (fun _ _ => rfl)
    (fun A' => Fin.cons_self_tail (A' ·)) F).symm

/-- When the guess is right, the gap of `D_v` is the response to nearly correct labels. -/
theorem gap_withLabels (x₀ : ZMod q) (v e : Fin m → ZMod q) (s : Fin n → ZMod q) :
    gap (withLabels D o x₀ v) s (Fin.cons x₀ e) = response D s (roundTo p o ∘ v) (v - e) := by
  rw [gap, response, Law.ex_sub, ex_unif_pair, ex_firstRow, ex_firstRow]
  congr 1
  · fix z A
    show accepts D (slide A z (z ⬝ᵥ s + x₀ - x₀) (v - (A *ᵥ s + e)), _) = _
    rw [add_sub_cancel_right, sub_add_eq_sub_sub_swap]
  · refine Law.ex_congr _ fun z => (Law.ex_comm ..).trans ((Law.ex_congr _ fun b => ?_).trans (Law.ex_const _ _))
    exact ex_add_right (vecMulVec (Ring.inverse (b 0 - x₀) • (v - Fin.tail b)) z) fun A =>
      accepts D (A, roundTo p o ∘ v)

/-- The advantage of `D` on LWR with the secret `s`, with its sign. -/
def signedAdvantage (s : Fin n → ZMod q) : ℝ :=
  𝔼 A : _, accepts D (A, roundTo p o ∘ (A *ᵥ s)) - 𝔼 v : Fin m → ZMod q, 𝔼 A : _, accepts D (A, roundTo p o ∘ v)

/-- The mean response to correct labels is the advantage, times the probability that the equation can be used. -/
theorem ex_response (s : Fin n → ZMod q) :
    𝔼 v : _, response D s (roundTo p o ∘ v) v = (unif _).pr (fun z => IsUnit (z ⬝ᵥ s)) * signedAdvantage D o s := by
  rw [Law.pr, ← Law.ex_mul_const]
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun z => ?_)
  split_ifs with unit
  · let slid (x : (Fin m → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q)) := slide x.2 z (z ⬝ᵥ s) (x.1 - x.2 *ᵥ s)
    have arrives (x) : slid x *ᵥ s = x.1 := by
      simp only [slid, slide, add_vecMulVec_mulVec, smul_smul, Ring.mul_inverse_cancel _ unit, one_smul, add_sub_cancel]
    have uniform := ex_additive slid (fun x y => by ext; simp [slid, slide, vecMulVec_apply, add_mulVec]; ring)
      (fun A => ⟨(A *ᵥ s, A), by simp [slid, slide]⟩) fun A => accepts D (A, roundTo p o ∘ (A *ᵥ s))
    simp only [arrives, ex_unif_pair] at uniform
    rw [one_mul, Law.ex_sub, signedAdvantage, ← uniform]
  · simp [slide, Ring.inverse_non_unit _ unit]

/-- That probability is `1 - ν` for nearly every secret, so the mean response bounds the advantage on LWR. -/
theorem advantage_le_response :
    (1 - ν q) * LWR n m q p o D ≤ |𝔼 s : _, 𝔼 v : _, response D s (roundTo p o ∘ v) v| + ν q ^ n := by
  have advantage : LWR n m q p o D = |𝔼 s : _, signedAdvantage D o s| := by
    simp only [signedAdvantage, Law.ex_sub, Law.ex_const]
    rw [Law.ex_comm, Law.ex_comm (unif (Fin m → ZMod q)), LWR, distinguish_eq, Law.ex_map (unif _), ex_unif_pair]
    rfl
  have atMostOne (s) : |signedAdvantage D o s| ≤ 1 :=
    abs_sub_le_of_nonneg_of_le (ex_accepts_nonneg (law _) D) (ex_accepts_le_one (law _) D)
      (ex_accepts_nonneg ((unif _).bind fun _ => law _) D) (ex_accepts_le_one ((unif _).bind fun _ => law _) D)
  have units : 0 ≤ 1 - ν q := sub_nonneg.2 ν_lt_one.le
  have near := abs_ex_sub_le_pr (unif (Fin n → ZMod q)) (f := fun s => (1 - ν q) * signedAdvantage D o s)
    (g := fun s => 𝔼 v : _, response D s (roundTo p o ∘ v) v) (¬ HasUnit ·)
    (fun s => by
      rw [ex_response, ← sub_mul, abs_mul]
      exact mul_le_one₀
        (abs_sub_le_of_nonneg_of_le units (sub_le_self _ ν_nonneg) (Law.pr_nonneg _ _) (Law.pr_le_one _ _))
        (abs_nonneg _) (atMostOne s))
    fun s unit => by
      rw [ex_response, ν, nonUnit, Law.pr_not, sub_sub_cancel,
        pr_unif_comp (Law.ext' (not_not.1 unit).ex_dotProduct) IsUnit]
  rw [pr_unif_not_hasUnit, Law.ex_const_mul] at near
  rw [advantage, ← abs_of_nonneg units, ← abs_mul]
  exact sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans near)

end OneUnknown
