import WalkingOut.Definitions.Staircases
import WalkingOut.Runs.Plans
import WalkingOut.Runs.MajorityVote

/-!
# Signed cancellation (Lemma 9.2)

Count each transcript with the sign of Bob's guess. If every relay looks like a stop, the levels cancel in pairs, and
all that is left is the difference between `a = 1` and `a = 0` at the top, and the errors of Read. No group is involved.

We prove the lemma in the form that Proposition 10.2 needs. Circuits may have extra gates, Read may err for both values
of Alice's bit, and even when `a = 1` a relay need only look like a stop. There are `L = m + 1` steps, so Bob relays at
`m` of them.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Finset
variable {V : Type} {m : ℕ}

theorem totalWeight_succ (m : ℕ) : totalWeight (m + 1) = 4 * m + 1 := by
  unfold totalWeight
  omega

theorem totalWeight_pos (m : ℕ) : (0 : ℝ) < totalWeight (m + 1) := by
  rw [totalWeight_succ]
  positivity

namespace Behavior
variable (B : Behavior V)

/-! ## Summing over the strategies -/

/-- The mean of a function of the run, given Alice's bit and Bob's strategy. -/
def mean (f : Outcome V → ℝ) (a : Bool) : Strategy → ℝ
  | .stop j => (B.stop j a).ex fun τ => f ⟨τ, a, true⟩
  | .relay j => (B.relay j a).ex fun τ => f ⟨τ, a, false⟩
  | .read | .dummy => (B.read a).ex fun p => f ⟨p.1, a, p.2⟩

/-- What step `j + 1` contributes, given `a`: one stop above it, one stop below it, and two relays. -/
def mixture (f : Outcome V → ℝ) (a : Bool) (j : ℕ) : ℝ :=
  B.mean f a (.stop j) + B.mean f a (.stop (j + 1)) + 2 * B.mean f a (.relay (j + 1))

/-- The mean over a run is made of Read and one mixture for each step. -/
theorem ex_run (m : ℕ) (f : Outcome V → ℝ) : 2 * totalWeight (m + 1) * (B.run (m + 1)).ex f =
    B.mean f true .read + B.mean f false .read + ∑ j ∈ range m, (B.mixture f true j + B.mixture f false j) := by
  have by_plans : (B.run (m + 1)).ex f =
      (unif Bool).ex fun a => (unif (Plan (stopsAndRelays m))).ex fun plan => B.mean f a plan.strategy := by
    refine (unif Bool).ex_congr fun a => (unif (StairPlan (m + 1))).ex_congr fun plan => ?_
    dsimp only
    generalize Plan.strategy plan = s
    cases s <;> rfl
  have given_bit (a : Bool) : ((unif (Plan (stopsAndRelays m))).ex fun plan => B.mean f a plan.strategy) =
      (B.mean f a .read + ∑ j ∈ range m, B.mixture f a j) / totalWeight (m + 1) := by
    rw [ex_plan, sum_stopsAndRelays, length_stopsAndRelays, totalWeight_succ, Nat.cast_succ]
    rfl
  have := totalWeight_pos m
  rw [by_plans, ex_unif_bool, given_bit, given_bit, sum_add_distrib]
  field

/-- The probability that Read guesses wrongly when Alice's bit is `a`. -/
def misread (a : Bool) : ℝ := (B.read a).pr fun p => p.2 ≠ a

/-- The sum of `Φ` over the transcripts on which Read guesses wrongly. For `a = 0` this is the paper's Err. -/
def onErrors (Φ : V → ℝ) (a : Bool) : ℝ := (B.read a).ex fun p => if p.2 ≠ a then Φ p.1 else 0

theorem onErrors_one (a : Bool) : B.onErrors (fun _ => 1) a = B.misread a := (Law.pr_eq _ _).symm

theorem abs_onErrors_le {Φ : V → ℝ} (bounded : ∀ τ, |Φ τ| ≤ 1) (a : Bool) : |B.onErrors Φ a| ≤ B.misread a := by
  rw [← onErrors_one]
  refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun p => ?_)
  split_ifs
  exacts [bounded _, abs_zero.le]

/-- Read enters with the sign of `a`, except where it errs. -/
theorem signed_read (Φ : V → ℝ) (a : Bool) : ((B.read a).ex fun p => signOf p.2 * Φ p.1) =
    signOf a * (((B.read a).map Prod.fst).ex Φ - 2 * B.onErrors Φ a) := by
  rw [onErrors, Law.ex_map, ← Law.ex_const_mul, ← Law.ex_sub, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun (τ, s) => ?_
  cases a <;> cases s <;> simp <;> ring

/-- **Bob's lead comes from Read.** In the other strategies his guess is independent of `a`. -/
theorem lead_eq (m : ℕ) : totalWeight (m + 1) * lead (B.run (m + 1)) = 1 - (B.misread true + B.misread false) := by
  let f (o : Outcome V) : ℝ := signOf o.bob * signOf o.alice
  have reads (a : Bool) : B.mean f a .read = 1 - 2 * B.misread a := by
    have guess := B.signed_read (fun _ => 1) a
    simp only [mul_one, Law.ex_const, onErrors_one] at guess
    simp only [mean, f, Law.ex_mul_const, guess]
    cases a <;> simp
  have blind (j : ℕ) : B.mixture f true j + B.mixture f false j = 0 := by
    norm_num [mixture, mean, f]
  have total := B.ex_run m f
  rw [reads, reads, sum_eq_zero fun j _ => blind j] at total
  rw [lead]
  linarith

/-- Read sends the requests of `Stop_m`. -/
def ReadPlaysStop (m : ℕ) : Prop := ∀ a, (B.read a).map Prod.fst = B.stop m a

/-- **The sums telescope: equation (9.1).** This holds for every function `Φ` of the transcript, efficient or not. Under
conditions (i) and (ii) of the lemma, the second sum and the last term vanish. -/
theorem telescoping (reads : B.ReadPlaysStop m) (Φ : V → ℝ) :
    2 * totalWeight (m + 1) * ((B.run (m + 1)).ex fun o => signOf o.bob * Φ o.view) =
      (B.stop 0 true).ex Φ - (B.stop 0 false).ex Φ
      + 2 * ∑ j ∈ range m, ((B.stop j false).ex Φ - (B.relay (j + 1) false).ex Φ)
      + 2 * ∑ j ∈ range m, ((B.stop (j + 1) true).ex Φ - (B.relay (j + 1) true).ex Φ)
      + 2 * B.onErrors Φ false - 2 * B.onErrors Φ true := by
  let Δ (j : ℕ) : ℝ := (B.stop j true).ex Φ - (B.stop j false).ex Φ
  let f (o : Outcome V) : ℝ := signOf o.bob * Φ o.view
  -- Reading contributes `Δ` at the bottom.
  have read (a : Bool) : B.mean f a .read = signOf a * ((B.stop m a).ex Φ - 2 * B.onErrors Φ a) :=
    reads a ▸ B.signed_read Φ a
  -- Each step contributes `Δ_j - Δ_(j+1)`, up to the difference between its relays and the stops that they imitate.
  have step (j : ℕ) : B.mixture f true j + B.mixture f false j = (Δ j - Δ (j + 1))
      + 2 * ((B.stop j false).ex Φ - (B.relay (j + 1) false).ex Φ)
      + 2 * ((B.stop (j + 1) true).ex Φ - (B.relay (j + 1) true).ex Φ) := by
    simp only [mixture, mean, f, Δ, Law.ex_const_mul, signOf_true, signOf_false]
    ring
  rw [B.ex_run m f, read, read, sum_congr rfl fun j _ => step j, sum_add_distrib, sum_add_distrib, sum_range_sub' Δ,
    ← mul_sum, ← mul_sum, signOf_true, signOf_false]
  simp only [Δ]
  ring

/-! ## Error and advantage -/

/-- If Read is right often enough, Bob's lead is at least `1 / (2Λ)`, and `N = 8λΛ²` runs give error `e^(-λ)`. -/
theorem error_le (reliable : B.misread true + B.misread false ≤ 1 / 2) (m lam : ℕ) :
    error (majorityVote (B.run (m + 1)) (stairRuns (m + 1) lam)) ≤ Real.exp (-lam) := by
  have := totalWeight_pos m
  refine majority_is_right (γ := 1 / (2 * totalWeight (m + 1))) (by positivity) ?leads (le_of_eq ?enough)
  case leads =>
    rw [div_le_iff₀ (by positivity)]
    linarith [B.lead_eq m]
  case enough =>
    rw [stairRuns]
    push_cast
    field

variable [Bits V]

/-- The four conditions of the lemma, each up to an error. -/
structure Cancels (O : GateSet) (m S : ℕ) (δ ε₀ ε₁ ε₂ : ℝ) : Prop where
  reads : B.ReadPlaysStop m
  /-- (i) Read is reliable. -/
  reliable : B.misread true + B.misread false ≤ δ
  /-- (ii) If `a = 1`, a relay looks like the stop below its step. -/
  sinks : ∀ j : Fin m, B.relay (j + 1) true ≈[O; S, ε₂] B.stop (j + 1) true
  /-- (iii) If `a = 0`, it looks like the stop above. -/
  rises : ∀ j : Fin m, B.relay (j + 1) false ≈[O; S, ε₁] B.stop j false
  /-- (iv) The top hides `a`. -/
  top : B.stop 0 true ≈[O; S, ε₀] B.stop 0 false

variable {B} {O : GateSet} {S : ℕ} {δ ε₀ ε₁ ε₂ : ℝ}

/-- The conditions bound each term of the telescoped sum, when `Φ` is the difference of two circuits. -/
theorem Cancels.guessIsHidden (h : B.Cancels O m S δ ε₀ ε₁ ε₂) :
    GuessIsHidden O (B.run (m + 1)) S ((ε₀ + 2 * m * (ε₁ + ε₂) + δ) / totalWeight (m + 1)) := by
  intro f₀ f₁ size₀ size₁
  let Φ (τ : V) : ℝ := oneIf (f₀ τ = 1) - oneIf (f₁ τ = 1)
  have fooled {μ ν : Law V} {ε : ℝ} (close : μ ≈[O; S, ε] ν) : μ.ex Φ - ν.ex Φ ≤ 2 * ε := by
    simp only [Φ, Law.ex_sub, ex_oneIf]
    linarith [(abs_le.1 (close f₀ size₀)).2, (abs_le.1 (close f₁ size₁)).1]
  have rises : ∑ j ∈ range m, ((B.stop j false).ex Φ - (B.relay (j + 1) false).ex Φ) ≤ m * (2 * ε₁) :=
    (sum_le_sum fun j mem => fooled (h.rises ⟨j, mem_range.1 mem⟩).symm).trans_eq (by simp)
  have sinks : ∑ j ∈ range m, ((B.stop (j + 1) true).ex Φ - (B.relay (j + 1) true).ex Φ) ≤ m * (2 * ε₂) :=
    (sum_le_sum fun j mem => fooled (h.sinks ⟨j, mem_range.1 mem⟩).symm).trans_eq (by simp)
  have errors (a : Bool) := abs_le.1 (B.abs_onErrors_le (Φ := Φ) (fun _ => abs_oneIf_sub_le _ _) a)
  show ((B.run (m + 1)).ex fun o => signOf o.bob * Φ o.view) ≤ _
  rw [le_div_iff₀ (totalWeight_pos m)]
  linarith [B.telescoping h.reads Φ, fooled h.top, h.reliable, (errors true).1, (errors false).2]

/-- **Signed cancellation.** Eve's advantage is at most `4λΛ (ε₀ + 2 (L - 1) (ε₁ + ε₂) + δ)`. -/
theorem Cancels.secure (h : B.Cancels O m S δ ε₀ ε₁ ε₂) (lam : ℕ) :
    SecureWith O (majorityVote (B.run (m + 1)) (stairRuns (m + 1) lam)) S
      (4 * lam * totalWeight (m + 1) * (ε₀ + 2 * m * (ε₁ + ε₂) + δ)) := by
  refine majority_is_secret h.guessIsHidden (le_of_eq ?_)
  have := totalWeight_pos m
  rw [stairRuns]
  push_cast
  field

end Behavior
end WalkingOut
