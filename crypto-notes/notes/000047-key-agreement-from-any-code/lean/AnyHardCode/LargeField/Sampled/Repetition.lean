import AnyHardCode.Basic.RandomCircuits

/-! # Repeating a randomized circuit whose answers can be checked -/

namespace AnyHardCode.Sampled
open Complexity Cryptography

/-- Given a circuit that picks a good answer out of two, `M + 1` trials fail only if each of them does. -/
theorem exists_repeated {X Y : Type} [Bits X] [Bits Y] {f : X → Law Y} {S t : ℕ} (good : X → Y → Prop)
    [∀ x y, Decidable (good x y)] (trial : HasRandomCirc f S)
    (pick : HasCirc (fun p : (X × Y) × Y => if good p.1.1 p.1.2 then p.1.2 else p.2) t) :
    ∀ M : ℕ, ∃ g : X → Law Y, HasRandomCirc g ((M + 1) * (S + t)) ∧
      ∀ x, ((g x).pr fun y => ¬good x y) = (1 - (f x).pr (good x)) ^ (M + 1)
  | 0 => ⟨f, trial.mono (by omega), fun x => by rw [Law.pr_not, pow_one]⟩
  | M + 1 => by
    obtain ⟨g, circuit, fails⟩ := exists_repeated good trial pick M
    have again : HasRandomCirc (fun p : X × Y => f p.1) (0 + S) := (HasRandomCirc.pure IsProj.id.fst.hasCirc).bind trial
    refine ⟨fun x => (g x).bind fun y => (f x).map fun y' => if good x y then y else y',
      ((circuit.withInput.bind again.withInput).bind (.pure pick)).mono (by linarith), fun x => ?_⟩
    rw [pow_succ, ← fails, ← Law.pr_not, Law.pr_bind, Law.pr_eq (g x), ← Law.ex_mul_const]
    refine Law.ex_congr _ fun y => ?_
    by_cases h : good x y <;> simp [h, Law.pr_eq_zero_iff]

end AnyHardCode.Sampled
