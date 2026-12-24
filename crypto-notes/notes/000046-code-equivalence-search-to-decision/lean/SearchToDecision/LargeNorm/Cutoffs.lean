import SearchToDecision.Invariants.Basic
import Shared.Probability.Concentration.Jensen

/-!
# Cutoffs

A *cutoff* is an invariant with values in `[0, 1]` that is nearly 1 on most codes. We will multiply the moments of the count by
a cutoff, smooth the result, and do so several times over. This file has what such a chain does to a function, and makes the
cutoff that removes the equivalence classes on which a given invariant is large. See part (d) of the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι]

theorem pow_T_le (m β : ℕ) {f : Matrix ρ ι F → ℝ} (nonneg : ∀ Y, 0 ≤ f Y) (Y : Matrix ρ ι F) :
    T m f Y ^ β ≤ T m (fun Z => f Z ^ β) Y :=
  (Law.jensen_pow _ (fun _ _ => Law.ex_nonneg _ _ fun _ => nonneg _) β).trans
    (Law.ex_mono _ fun _ => Law.jensen_pow _ (fun _ _ => nonneg _) β)

theorem abs_T_le_T (m : ℕ) {f g : Matrix ρ ι F → ℝ} (le : ∀ Y, |f Y| ≤ g Y) (Y : Matrix ρ ι F) : |T m f Y| ≤ T m g Y :=
  (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun _ => (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun _ => le _))

/-- For each `ζ` in the list, from the last to the first, multiply by `ζ^n` and take 64 steps. The paper writes `ψ^(j)`. -/
def cutOff (n : ℕ) (ψ : Matrix ρ ι F → ℝ) : List (Matrix ρ ι F → ℝ) → Matrix ρ ι F → ℝ
  | [] => ψ
  | ζ :: ζs => T 64 fun Y => ζ Y ^ n * cutOff n ψ ζs Y

theorem cutOff_zero (n : ℕ) (ζs : List (Matrix ρ ι F → ℝ)) : cutOff n (fun _ => 0) ζs = fun _ => 0 := by
  induction ζs with
  | nil => rfl
  | cons ζ ζs ih => exact funext fun Y => by simp only [cutOff, ih, mul_zero, T_const]

variable [Bits F] [DecidableEq ρ] [DecidableEq ι]

/-- An invariant with values in `[0, 1]` and mean at least `1 - γ`. -/
structure Machine.IsCutoff (M : Machine F) (ζ : Matrix ρ ι F → ℝ) (B : Finset ι) (s γ : ℝ) : Prop where
  invariant : M.Invariant ζ B s
  nonneg : ∀ Y, 0 ≤ ζ Y
  le_mean : 1 - γ ≤ 𝔼 Y, ζ Y

variable {M : Machine F} {ζ ψ φ : Matrix ρ ι F → ℝ} {ζs : List (Matrix ρ ι F → ℝ)} {B B' : Finset ι} {s γ : ℝ}

theorem Machine.IsCutoff.le_one (hζ : M.IsCutoff ζ B s γ) (Y : Matrix ρ ι F) : ζ Y ≤ 1 := le_of_abs_le (hζ.invariant.abs_le Y)

/-- If `a` is small on most equivalence classes, then it has a small mean once the other classes are cut off. -/
theorem Machine.Invariant.exists_cutoff [M.Fits ρ] [M.Fits ι] {a : Matrix ρ ι F → ℝ} (ha : M.Invariant a B' s)
    (nonneg : ∀ Y, 0 ≤ a Y) {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1) (zγ : z ≤ γ) (rare : ℙ[Y, z < sym B a Y] ≤ γ) :
    ∃ ζ, M.IsCutoff ζ B (1000 / z ^ 3 * (s + 1)) (2 * γ) ∧ 𝔼 Y, ζ Y * a Y ≤ 3 * z := by
  have bound := (ha.sym B).abs_le
  have hζ := (ha.sym B).one_sub_threshold (by linarith [ha.estimates.nonneg]) z z0 z1
  refine ⟨_, ⟨hζ, fun Y => sub_nonneg.2 (threshold_le_one ..), ?_⟩, ?_⟩
  · have := Law.ex_le_add_pr (unif _) (φ := fun Y => threshold z z (sym B a Y)) (bad := fun Y => z < sym B a Y) z0.le
      (fun _ => threshold_le_one ..) fun Y low => threshold_le z0 (bound Y) (not_lt.1 low)
    rw [Law.ex_sub, Law.ex_const]
    linarith
  · rw [← mean_sym B]
    refine Law.ex_le_const _ fun Y => ?_
    have factor : sym B (fun Y => (1 - threshold z z (sym B a Y)) * a Y) Y = (1 - threshold z z (sym B a Y)) * sym B a Y :=
      (Law.ex_congr _ fun g : MonomialMap.fixing F B => congrArg (· * a (Y * g.1.matrix)) (hζ.marked g.1 g.2 Y)).trans
        (Law.ex_const_mul ..)
    have sym0 : 0 ≤ sym B a Y := Law.ex_nonneg _ _ fun _ => nonneg _
    rw [factor]
    rcases le_total (z + z) (sym B a Y) with high | low
    · grw [← le_threshold z0 (bound Y) high, sub_sub_cancel, le_of_abs_le (bound Y)]
      linarith
    · grw [← threshold_nonneg]
      linarith

/-! ## What a chain of cutoffs does -/

variable (cutoffs : ∀ ζ ∈ ζs, M.IsCutoff ζ B s γ)
include cutoffs

theorem cutOff_nonneg (n : ℕ) (nonneg : ∀ Y, 0 ≤ ψ Y) (Y : Matrix ρ ι F) : 0 ≤ cutOff n ψ ζs Y := by
  induction ζs generalizing Y with
  | nil => exact nonneg Y
  | cons ζ ζs ih =>
    obtain ⟨hζ, rest⟩ := List.forall_mem_cons.1 cutoffs
    exact const_le_T 64 (fun Z => mul_nonneg (pow_nonneg (hζ.nonneg Z) n) (ih rest Z)) Y

theorem cutOff_monomial (n : ℕ) {g : MonomialMap F ι} (hg : g ∈ MonomialMap.fixing F B) (Y : Matrix ρ ι F) :
    cutOff n (fun Z => ψ (Z * g.matrix)) ζs Y = cutOff n ψ ζs (Y * g.matrix) := by
  induction ζs generalizing Y with
  | nil => rfl
  | cons ζ ζs ih =>
    obtain ⟨hζ, rest⟩ := List.forall_mem_cons.1 cutoffs
    simp only [cutOff, ← T_mul_unit _ _ _ g.isUnit_matrix, ih rest, hζ.invariant.marked g hg]

/-- For an upper bound, the cutoffs may be dropped. -/
theorem abs_cutOff_le (n : ℕ) (le : ∀ Y, |ψ Y| ≤ φ Y) (Y : Matrix ρ ι F) : |cutOff n ψ ζs Y| ≤ T (64 * ζs.length) φ Y := by
  induction ζs generalizing Y with
  | nil => simpa [cutOff] using le Y
  | cons ζ ζs ih =>
    obtain ⟨hζ, rest⟩ := List.forall_mem_cons.1 cutoffs
    rw [List.length_cons, Nat.mul_succ, add_comm, T_add, cutOff]
    refine abs_T_le_T 64 (fun Z => ?_) Y
    grw [abs_mul, abs_pow, hζ.invariant.abs_le, one_pow, one_mul, ih rest]

/-- A bound on the square passes through the chain. -/
theorem sq_cutOff_le {n : ℕ} (hn : n ≠ 0) {C : ℝ} (le : ∀ Y, ψ Y ^ 2 ≤ C * φ Y) (Y : Matrix ρ ι F) :
    cutOff n ψ ζs Y ^ 2 ≤ C * cutOff 1 φ ζs Y := by
  induction ζs generalizing Y with
  | nil => exact le Y
  | cons ζ ζs ih =>
    obtain ⟨hζ, rest⟩ := List.forall_mem_cons.1 cutoffs
    rw [cutOff, cutOff, ← T_const_mul]
    refine (sq_T_le ..).trans (T_mono 64 (fun Z => ?_) Y)
    rw [mul_pow, ← pow_mul, pow_one, mul_left_comm]
    exact mul_le_mul (pow_le_of_le_one (hζ.nonneg Z) (hζ.le_one Z) (by omega)) (ih rest Z) (sq_nonneg _) (hζ.nonneg Z)

/-- A function with a small second moment loses little of its mean to each cutoff. -/
theorem le_mean_cutOff {t K : ℝ} (ht : 0 < t) (second : 𝔼 Y, ψ Y ^ 2 ≤ K) :
    𝔼 Y, cutOff 2 ψ ζs Y ^ 2 ≤ K ∧ (𝔼 Y, ψ Y) - ζs.length * (K / t + t * γ) ≤ 𝔼 Y, cutOff 2 ψ ζs Y := by
  induction ζs with
  | nil => exact ⟨second, by simp [cutOff]⟩
  | cons ζ ζs ih =>
    obtain ⟨hζ, rest⟩ := List.forall_mem_cons.1 cutoffs
    obtain ⟨second, first⟩ := ih rest
    rw [cutOff]
    generalize cutOff 2 ψ ζs = f at first second
    constructor
    · grw [Law.ex_mono _ (sq_T_le _ _), mean_T, ← second]
      refine Law.ex_mono _ fun Y => ?_
      grw [mul_pow, ← pow_mul, pow_le_one₀ (hζ.nonneg Y) (hζ.le_one Y), one_mul]
    have loss (Y) : f Y ≤ ζ Y ^ 2 * f Y + (f Y ^ 2 / t + t * (1 - ζ Y)) := by
      obtain ⟨x, hx⟩ : ∃ x, f Y = t * x := ⟨f Y / t, (mul_div_cancel₀ _ ht.ne').symm⟩
      have unit : x ≤ ζ Y ^ 2 * x + x ^ 2 + (1 - ζ Y) := by
        linarith [mul_nonneg (sub_nonneg.2 (pow_le_one₀ (n := 2) (hζ.nonneg Y) (hζ.le_one Y))) (sq_nonneg (x - 1 / 2)),
          sq_nonneg (ζ Y * x), sq_nonneg (1 - ζ Y), hζ.le_one Y]
      rw [hx, show (t * x) ^ 2 / t = t * x ^ 2 by field_simp]
      linarith [mul_le_mul_of_nonneg_left unit ht.le]
    have total := Law.ex_mono (unif _) loss
    grw [Law.ex_add, Law.ex_add, Law.ex_div_const, Law.ex_const_mul, Law.ex_sub, Law.ex_const, second, ← hζ.le_mean] at total
    rw [mean_T, List.length_cons, Nat.cast_succ]
    linarith

end SearchToDecision
