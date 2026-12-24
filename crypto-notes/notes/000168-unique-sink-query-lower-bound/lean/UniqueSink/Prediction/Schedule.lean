import Shared.Probability.Basic

/-!
# Secrets that are released on a schedule

An instance is a family `I : C → V` of independent uniform secrets, and the secret `I c` is released at `time c`. This file
has the language of Section 5.3: what is known at time `t`, the law of the instance given that knowledge, and what it means
for a quantity to be predictable from what is known one step later.
-/

noncomputable section
namespace UniqueSink

variable {C V α β : Type} (time : C → ℕ) (t : ℕ)

/-- The two instances agree on everything that has been released by time `t`. -/
abbrev AgreeAt (I J : C → V) : Prop := Set.EqOn I J {c | time c ≤ t}

/-- `f` is determined by what has been released by time `t`. -/
abbrev KnownAt (f : (C → V) → α) : Prop := DependsOn f {c | time c ≤ t}

variable [Finite C] [Finite V] [Nonempty V]

/-- A random instance, given that what has been released by time `t` is as in `J`. -/
def given (J : C → V) : Law (C → V) := Law.pi fun c => if time c ≤ t then Law.pure (J c) else unif V

/-- Given that the past up to time `t` is as in `J`, the next release is enough to tell the value of `f`, and moreover
`good` holds, except with probability `δ`. -/
def Predictable (J : C → V) (δ : ℝ) (f : (C → V) → α) (good : (C → V) → Prop) : Prop :=
  ∃ g, KnownAt time (t + 1) g ∧ (given time t J).pr (fun I => ¬(f I = g I ∧ good I)) ≤ δ

variable {time t} {I J : C → V} {δ : ℝ}

theorem agreeAt_of_mem_support (possible : I ∈ (given time t J).support) : AgreeAt time t I J := fun c (released : _ ≤ t) => by
  simpa [released] using Law.mem_support_pi.1 possible c

theorem knownAt_given : KnownAt time t (given (V := V) time t) := fun I J agree =>
  congrArg Law.pi (funext fun c => ite_congr rfl (fun released => by rw [agree c released]) fun _ => rfl)

/-- The law of total probability, from the start. -/
theorem unif_bind_given : (unif (C → V)).bind (given time t) = unif (C → V) := by
  rw [unif_fun]
  refine (Law.pi_bind _ fun c x => if time c ≤ t then Law.pure x else unif V).symm.trans (congrArg Law.pi (funext fun c => ?_))
  by_cases released : time c ≤ t <;> simp [released]

/-- The law of total probability, for one step. -/
theorem given_bind_given : (given time t J).bind (given time (t + 1)) = given time t J := by
  refine (Law.pi_bind _ fun c x => if time c ≤ t + 1 then Law.pure x else unif V).symm.trans
    (congrArg Law.pi (funext fun c => ?_))
  by_cases released : time c ≤ t + 1
  · simp [released]
  · simp [released, show ¬time c ≤ t by omega]

namespace Predictable
variable {f : (C → V) → α} {f' : (C → V) → β} {good good' : (C → V) → Prop}

/-- What is already known is predictable. -/
theorem of_known (nonneg : 0 ≤ δ) (x : α) (known : ∀ I, AgreeAt time t I J → f I = x ∧ good I) :
    Predictable time t J δ f good :=
  ⟨fun _ => x, fun _ _ _ => rfl,
    (Law.pr_eq_zero_iff.2 fun I possible => not_not.2 (known I (agreeAt_of_mem_support possible))).trans_le nonneg⟩

/-- So is what can be computed from the past and a predictable quantity. -/
theorem map (predictable : Predictable time t J δ f good) (compute : α → β)
    (correct : ∀ I, AgreeAt time t I J → good I → f' I = compute (f I) ∧ good' I) : Predictable time t J δ f' good' := by
  obtain ⟨g, known, rare⟩ := predictable
  refine ⟨fun I => compute (g I), fun I I' agree => congrArg compute (known agree),
    (Law.pr_mono_support _ fun I possible => mt fun ⟨right, hgood⟩ => ?_).trans rare⟩
  simpa only [right] using correct I (agreeAt_of_mem_support possible) hgood

/-- Predictions for each value of the past fit together into one. -/
theorem exists_forall (predictable : ∀ J, Predictable time t J δ f good) :
    ∃ g, KnownAt time (t + 1) g ∧ ∀ J, (given time t J).pr (fun I => ¬(f I = g I ∧ good I)) ≤ δ := by
  choose g known rare using predictable
  let past (I : C → V) : C → V := fun c => if time c ≤ t then I c else Classical.arbitrary V
  have knownPast : KnownAt time t past := fun I J agree => funext fun c => ite_congr rfl (agree c) fun _ => rfl
  refine ⟨fun I => g (past I) I, fun I J agree => ?_, fun J => ?_⟩
  · dsimp only
    rw [knownPast.mono (fun _ => Nat.le_succ_of_le) agree, known _ agree]
  · refine le_trans ?_ (rare (past J))
    rw [knownAt_given (x := past J) (y := J) fun c released => ite_eq_left released]
    exact Law.pr_mono_support _ fun I possible => by simp only [knownPast (agreeAt_of_mem_support possible), imp_self]

end Predictable
end UniqueSink
