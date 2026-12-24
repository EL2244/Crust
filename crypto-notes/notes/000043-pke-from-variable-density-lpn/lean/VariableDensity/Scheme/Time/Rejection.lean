import Shared.Complexity.WordRAM.Fast.Tactic
import Shared.Probability.Basic

/-!
# Rejection sampling

The shared library's `Samples T μ` says that one program, given `a`, draws from `μ a` in time `T a`, up to logarithmic
factors and whatever its coins show. Such a program can only draw a candidate for a secret of fixed weight, together with a
verdict on whether to accept it.
-/

noncomputable section
namespace VariableDensity.RAM
open Complexity.WordRAM

/-- `ρ` draws a verdict and a candidate. The verdict is `true` at least half of the time, and then the candidate has the law
`μ`. -/
def IsAttempt {β : Type} (ρ : Law (Bool × β)) (μ : Law β) : Prop :=
  ∃ p : ℝ, 1 / 2 ≤ p ∧ ∀ φ : β → ℝ, (ρ.ex fun z => if z.1 then φ z.2 else 0) = p * μ.ex φ

variable {α α' : Type} [Stored α] [Stored α'] {β γ : α → Type} [∀ a, Stored (β a)] [∀ a, Stored (γ a)]

/-- One attempt to draw from `μ a` takes time `T a`, up to logarithmic factors. -/
def SamplesByRejection (T : α → ℕ) (μ : ∀ a, Law (β a)) : Prop :=
  ∃ ρ : ∀ a, Law (Bool × β a), Samples T ρ ∧ ∀ a, IsAttempt (ρ a) (μ a)

namespace SamplesByRejection
variable {T : α → ℕ} {μ : ∀ a, Law (β a)}

theorem congr {ν : ∀ a, Law (β a)} (h : SamplesByRejection T μ) (eq : ∀ a, ν a = μ a) : SamplesByRejection T ν :=
  (funext eq : ν = μ) ▸ h

theorem of_samples (h : Samples T μ) : SamplesByRejection T μ :=
  ⟨fun a => (μ a).map fun b => (true, b), by fast, fun _ => ⟨1, by norm_num, fun _ => (one_mul _).symm⟩⟩

/-- Conditioning on a likely event that is easy to test. -/
theorem cond {good : ∀ a, β a → Prop} (h : Samples T μ) (test : FastDec (fun p : Σ a, β a => T p.1) fun p => good p.1 p.2)
    (likely : ∀ a, 1 / 2 ≤ (μ a).pr (good a)) : SamplesByRejection T fun a => (μ a).cond (good a) := by
  classical
  refine ⟨fun a => (μ a).map fun b => (decide (good a b), b), by fast, fun a => ⟨_, likely a, fun φ => ?_⟩⟩
  simp only [Law.pr_mul_ex_cond, Law.ex_map, decide_eq_true_eq]

theorem bind {ν : ∀ a, β a → Law (γ a)} (h : SamplesByRejection T μ)
    (next : Samples (fun p : Σ a, β a => T p.1) fun p => ν p.1 p.2) : SamplesByRejection T fun a => (μ a).bind (ν a) := by
  obtain ⟨ρ, draw, attempt⟩ := h
  have next := next.call (T' := fun p => T p.1) (fun p : Σ a, Bool × β a => ⟨p.1, p.2.2⟩) (by fast) fun _ => le_rfl
  refine ⟨fun a => (ρ a).bind fun z => (ν a z.2).map fun c => (z.1, c), draw.bind (next.map (by fast)), fun a => ?_⟩
  obtain ⟨p, likely, accepted⟩ := attempt a
  refine ⟨p, likely, fun φ => Eq.trans ((ρ a).ex_congr ?_) (accepted fun b => (ν a b).ex φ)⟩
  rintro ⟨_ | _, b⟩ <;> simp

theorem map {φ : ∀ a, β a → γ a} (h : SamplesByRejection T μ)
    (next : Fast (fun p : Σ a, β a => T p.1) fun p => φ p.1 p.2) : SamplesByRejection T fun a => (μ a).map (φ a) :=
  h.bind (ν := fun a b => .pure (φ a b)) next

/-- Calling the sampler on the argument `φ a`. -/
theorem call {T' : α' → ℕ} (h : SamplesByRejection T μ) (φ : α' → α) (argument : Fast T' φ) (le : ∀ a, T (φ a) ≤ T' a) :
    SamplesByRejection T' fun a => μ (φ a) :=
  let ⟨ρ, draw, attempt⟩ := h
  ⟨fun a => ρ (φ a), draw.comp argument le, fun a => attempt (φ a)⟩

end SamplesByRejection

/-! ## Repeating an attempt -/

section
variable {β : Type} {D : Coins (Bool × β)} {μ : Law β}

/-- After the result `z`, make up to `k` further attempts, until one is accepted. -/
def retry (D : Coins (Bool × β)) : ℕ → Bool × β → Coins (Bool × β)
  | _, (true, b) => .ret (true, b)
  | 0, (false, b) => .ret (false, b)
  | k + 1, (false, _) => D.bind (retry D k)

/-- The accepted candidate has the right law, and `k` attempts all fail with probability at most `2 ^ (-k)`. -/
theorem IsAttempt.pr_le_retry (h : IsAttempt D.law μ) (E : β → Prop) (k : ℕ) (b : β) :
    μ.pr E ≤ ((retry D k (false, b)).law.pr fun z => z.1 = true ∧ E z.2) + (1 / 2) ^ k := by
  classical
  obtain ⟨p, likely, accepted⟩ := h
  induction k generalizing b with
  | zero => rw [pow_zero]; exact le_add_of_nonneg_of_le (Law.pr_nonneg _ _) (μ.pr_le_one E)
  | succ k ih =>
    -- If the first attempt fails, the others still give `E` with probability `q`.
    obtain ⟨q, gap⟩ : ∃ q, μ.pr E = q + (1 / 2) ^ k := ⟨_, (sub_add_cancel ..).symm⟩
    have after (z : Bool × β) :
        q + (if z.1 then (if E z.2 then 1 else 0) - q else 0) ≤ (retry D k z).law.pr fun z => z.1 = true ∧ E z.2 := by
      obtain ⟨_ | _, b⟩ := z
      · simpa [gap] using ih b
      · simp [retry, Coins.law, Law.pr_pure]
    have mean := D.law.ex_mono after
    rw [Law.ex_add, accepted fun b => (if E b then 1 else 0) - q, Law.ex_const, Law.ex_sub, Law.ex_const, ← Law.pr_eq, gap,
      add_sub_cancel_left] at mean
    rw [retry, Coins.law_bind, Law.pr_bind, pow_succ]
    linarith [mul_le_mul_of_nonneg_right likely (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)]

/-- If one attempt tosses at most `n` coins, then `k` attempts toss at most `k n`. -/
theorem retry_coins {n : ℕ} (few : ∀ r, r.length ≤ (D.run r).2.length + n) (k : ℕ) (z : Bool × β) (r : List ℕ) :
    r.length ≤ ((retry D k z).run r).2.length + k * n := by
  induction k generalizing z r with
  | zero => obtain ⟨_ | _, b⟩ := z <;> exact Nat.le_add_right ..
  | succ k ih =>
    obtain ⟨_ | _, b⟩ := z
    · rw [retry, Coins.run_bind]
      linarith [few r, ih (D.run r).1 (D.run r).2]
    · exact Nat.le_add_right ..

end
end VariableDensity.RAM
