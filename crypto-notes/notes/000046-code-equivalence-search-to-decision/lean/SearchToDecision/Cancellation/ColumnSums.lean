import SearchToDecision.Cancellation.Form
import SearchToDecision.Cancellation.Rescaling
import Shared.Probability.Concentration.Hoeffding

/-!
# Sums over the matching columns cancel (Lemma 11.10)

Whatever a few frequencies tell us about `Y`, the matching columns at the end of a step from `Y` still carry nearly independent
random scalars. The random variable of a column has mean zero over its scalar, so by Hoeffding's inequality their sum is small.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix
open Fintype (card)
open Set (mulIndicator)

/-- An involution of an event preserves the mean over that event. -/
theorem mean_ite_involution {Ω : Type} [Finite Ω] [Nonempty Ω] {P : Ω → Prop} [DecidablePred P] {e : Ω → Ω}
    (involution : ∀ x, P x → P (e x) ∧ e (e x) = x) (f : Ω → ℝ) :
    𝔼 x, (if P x then f x else 0) = 𝔼 x, (if P x then f (e x) else 0) := by
  let e' (x) := if P x then e x else x
  rw [← mean_of_leftInverse e' e' fun x => by by_cases h : P x <;> simp [e', h, involution]]
  exact Law.ex_congr _ fun x => by by_cases h : P x <;> simp [e', h, involution]

variable {F ρ ι : Type} [Field F] [Fintype ρ] [Fintype ι]

open Classical in
/-- The columns in `C` that match the step `s` for all the frequencies in `σ`. The paper writes `B_σ(Y, s)`. -/
def matching (σ : List (Step F ρ ι)) (C : Finset ι) (Y : Matrix ρ ι F) (s : Step F ρ ι) : Finset ι :=
  {c ∈ C | ∀ b ∈ σ, Matches b Y s c}

variable {σ : List (Step F ρ ι)} {A B C : Finset ι} {Y : Matrix ρ ι F} {s : Step F ρ ι}

theorem mem_matching {c : ι} : c ∈ matching σ C Y s ↔ c ∈ C ∧ ∀ b ∈ σ, Matches b Y s c := by
  simp only [matching, Finset.mem_filter]

theorem matching_subset : matching σ C Y s ⊆ C := fun _ h => (mem_matching.1 h).1

variable [DecidableEq ι]

/-- A balanced rescaling of the matching columns keeps those columns, and all that the frequencies say about the start. -/
theorem rescaled_matching {t τ : ι → Fˣ} (hτ : τ = mulIndicator (matching σ C Y s) t) (balanced : Balanced τ s) :
    matching σ C (rescaledStart τ Y s) (rescaledStep τ (Y + rankOne s) s) = matching σ C Y s ∧
      Annihilates σ (rescaledStart τ Y s - Y) := by
  have only {b} (hb : b ∈ σ) (c) : τ c = 1 ∨ Matches b Y s c := by
    by_cases h : c ∈ matching σ C Y s
    · exact .inr ((mem_matching.1 h).2 b hb)
    · exact .inl (hτ ▸ Set.mulIndicator_of_notMem h t)
  have left {b} (hb : b ∈ σ) := rescaled_left balanced (only hb)
  have right {b} (hb : b ∈ σ) := rescaled_right balanced (only hb)
  refine ⟨Finset.ext fun c => ?_, fun b hb => ?_⟩
  · rw [mem_matching, mem_matching]
    refine and_congr_right fun _ => forall₂_congr fun b hb => ?_
    rw [Matches, Matches, (left hb).1, (left hb).2, (right hb).1]
  · rw [vecMul_sub, sub_mulVec, (left hb).2, (right hb).2]
    exact ⟨sub_self _, sub_self _⟩

variable [Fintype F] [Nonempty ι]

/-- What is unlikely when the matching columns are rescaled at random is unlikely at the end of a step, given the frequencies. -/
theorem smallGiven_of_rescaling (hq : 3 ≤ card F) {bad : Finset ι → Matrix ρ ι F → ℝ} {ε : ℝ} (nonneg : ∀ B Z, 0 ≤ bad B Z)
    (rare : ∀ B ⊆ C, ∀ Z, 𝔼 t : ι → Fˣ, bad B (Z * (scaling (mulIndicator B t)).matrix) ≤ ε) :
    SmallGiven σ ((card F : ℝ) ^ 2 * ε) fun Y => 𝔼 s : Step F ρ ι, bad (matching σ C Y s) (Y + rankOne s) := by
  classical
  intro g g0 invariant
  -- A sample consists of a start, a step and scalars.
  let Ω := Matrix ρ ι F × Step F ρ ι × (ι → Fˣ)
  let τ (x : Ω) := mulIndicator (matching σ C x.1 x.2.1) x.2.2
  let P (x : Ω) := Balanced (τ x) x.2.1
  let e (x : Ω) : Ω := (rescaledStart (τ x) x.1 x.2.1, rescaledStep (τ x) (x.1 + rankOne x.2.1) x.2.1, x.2.2⁻¹)
  let f (x : Ω) := g x.1 * bad (matching σ C x.1 x.2.1) (x.1 + rankOne x.2.1)
  have same {x} (hx : P x) := rescaled_matching (τ := τ x) rfl hx
  have involution (x) (hx : P x) : P (e x) ∧ e (e x) = x := by
    have inverse : τ (e x) = (τ x)⁻¹ :=
      (congrArg (fun B : Finset ι => mulIndicator B x.2.2⁻¹) (same hx).1).trans (Set.mulIndicator_inv' ..)
    constructor
    · show Balanced (τ (e x)) _
      rw [inverse]
      exact Balanced.inv _ hx
    · show (rescaledStart (τ (e x)) _ _, rescaledStep (τ (e x)) _ _, _) = x
      rw [inverse, rescaledStart]
      simp only [e, rescaledStart_add, rescaledStep_inv, scaling_inv, add_sub_cancel_right, inv_inv, Prod.mk.eta]
  have often (Y s) : g Y * bad (matching σ C Y s) (Y + rankOne s) ≤
      (card F : ℝ) ^ 2 * 𝔼 t : ι → Fˣ, (if P (Y, s, t) then f (Y, s, t) else 0) := by
    have chance : 1 ≤ (card F : ℝ) ^ 2 * ℙ[t : ι → Fˣ, P (Y, s, t)] := by
      refine (le_pr_balanced hq fun c => if c ∈ matching σ C Y s then s.2 c + 1 else 0).trans_eq
        (congrArg _ (Law.pr_congr _ fun t => Eq.congr_left (Finset.sum_congr rfl fun c _ => ?_)))
      by_cases h : c ∈ matching σ C Y s <;> simp [τ, h]
    rw [Law.ex_ite _ (fun t => P (Y, s, t)) (g Y * bad (matching σ C Y s) (Y + rankOne s)) 0, mul_zero, add_zero, ← mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (g0 _) (nonneg _ _)) chance
  have rescaled (Y s) : 𝔼 t : ι → Fˣ, (if P (Y, s, t) then f (e (Y, s, t)) else 0) ≤ g Y * ε := by
    have := g0 Y
    grw [← rare (matching σ C Y s) matching_subset (Y + rankOne s), ← Law.ex_const_mul]
    gcongr with t
    split_ifs with hx
    · have start := invariant Y _ (same hx).2
      rw [add_sub_cancel] at start
      exact (congrArg₂ (· * ·) start (congrArg₂ bad (same hx).1 (rescaledStart_add ..))).le
    · exact mul_nonneg (g0 _) (nonneg _ _)
  calc 𝔼 Y, g Y * 𝔼 s : Step F ρ ι, bad (matching σ C Y s) (Y + rankOne s)
      ≤ (card F : ℝ) ^ 2 * 𝔼 x : Ω, (if P x then f x else 0) := by
        rw [ex_unif_pair (Ξ := Matrix ρ ι F), ← Law.ex_const_mul]
        refine Law.ex_mono _ fun Y => ?_
        rw [ex_unif_pair (Ξ := Step F ρ ι), ← Law.ex_const_mul, ← Law.ex_const_mul]
        exact Law.ex_mono _ (often Y)
    _ = (card F : ℝ) ^ 2 * 𝔼 x : Ω, (if P x then f (e x) else 0) := by rw [mean_ite_involution involution]
    _ ≤ (card F : ℝ) ^ 2 * 𝔼 Y, g Y * ε := by
        rw [ex_unif_pair (Ξ := Matrix ρ ι F)]
        gcongr with Y
        rw [ex_unif_pair (Ξ := Step F ρ ι)]
        exact Law.ex_le_const _ (rescaled Y)
    _ = _ := by rw [Law.ex_mul_const]; ring

variable [DecidableEq ρ] (α : Fˣ) (ν : Law (Matrix ρ ι F)) (u : Matrix ρ ι F → ℝ) (l : Fˣ)

/-- The probability that the random variables of the columns `B` have a sum of size at least `z`. -/
def largeSum (z : ℝ) (B : Finset ι) (Z : Matrix ρ ι F) : ℝ := (ν.prod (unif _)).pr fun ω => z ≤ |∑ c ∈ B, columnDiff α u Z ω c l|

variable {ν u}

/-- **Lemma 11.10 (tail bound for column sums).** -/
theorem smallGiven_largeSum (hq : 3 ≤ card F) (isotropic : Isotropic ν) (bounded : ∀ Y, |u Y| ≤ 1) (marked : Marked u A)
    (outside : ∀ c ∈ C, c ∉ A) {z : ℝ} (hz : 0 ≤ z) (σ : List (Step F ρ ι)) :
    SmallGiven σ ((card F : ℝ) ^ 2 * (2 * Real.exp (-(z ^ 2 / (2 * card ι)))))
      fun Y => 𝔼 s : Step F ρ ι, largeSum α ν u l z (matching σ C Y s) (Y + rankOne s) := by
  refine smallGiven_of_rescaling hq (fun _ _ => Law.pr_nonneg _ _) fun B sub Z => ?_
  have relabel (t : ι → Fˣ) : largeSum α ν u l z B (Z * (scaling (mulIndicator B t)).matrix) =
      (ν.prod (unif _)).ex fun ω => if z ≤ |∑ c ∈ B, columnDiff α u Z ω c (t c * l)| then 1 else 0 := by
    have fixes : scaling (mulIndicator B t) ∈ MonomialMap.fixing F A := fun c hc =>
      ⟨rfl, Set.mulIndicator_of_notMem (fun h => outside c (sub h) hc) t⟩
    have equivalent := ex_columnDiff_equivalent α isotropic isUnit_one (u := u) (g := scaling (mulIndicator B t))
      (fun Y => by rw [Matrix.one_mul, marked _ fixes]) Z fun x => if z ≤ |∑ c ∈ B, x c l| then 1 else 0
    rw [Matrix.one_mul] at equivalent
    rw [largeSum, Law.pr_eq, equivalent]
    refine Law.ex_congr _ fun ω => congrArg (fun x => if z ≤ |x| then (1 : ℝ) else 0) (Finset.sum_congr rfl fun c hc => ?_)
    simp [scaling, hc]
  rw [Law.ex_congr _ relabel, Law.ex_comm]
  refine Law.ex_le_const _ fun ω => ?_
  rw [← Law.pr_eq, unif_fun]
  exact Law.hoeffding_centered_abs (μ := fun _ => unif Fˣ) (S := B) (X := fun c t => columnDiff α u Z ω c (t * l))
    (c := fun _ => 1) (fun c _ => (mean_mul_right l _).trans (mean_columnDiff ..)) (fun _ _ _ => abs_columnDiff_le bounded ..)
    (by simpa using B.card_le_univ) hz

end SearchToDecision.Cancellation
