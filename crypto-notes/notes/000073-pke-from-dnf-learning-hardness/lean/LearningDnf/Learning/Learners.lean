import LearningDnf.Background.Chance

/-! # Learners in the working model -/

noncomputable section
namespace LearningDnf
open Pke Chance

/-- A point and a label. -/
abbrev Example (N : ℕ) : Type := V N × F2

/-- What is to be learned: a function, and a distribution of the points. -/
structure Target (N : ℕ) : Type 1 where
  f : V N → F2
  Ξ : Coins
  point : Ξ → V N

/-- A predictor reads examples and guesses the label of one more point. -/
abbrev Predictor (N : ℕ) (I : Type) : Type := (I → Example N) × V N → F2

variable {N s s' : ℕ} {I J : Type} [Finite I] [Finite J]

namespace Target

abbrev uniform (f : V N → F2) : Target N := ⟨f, .of (V N), fun x => x⟩

def sample (τ : Target N) (ξ : τ.Ξ) : Example N := (τ.point ξ, τ.f (τ.point ξ))

def error (τ : Target N) (A : Predictor N I) : ℝ :=
  (unif (I → τ.Ξ)).ex fun X => (unif τ.Ξ).pr fun ξ => A (fun i => τ.sample (X i), τ.point ξ) ≠ τ.f (τ.point ξ)

/-- τ has the same function as τ₀, and makes no event more than B times as likely. -/
def Reweights (τ τ₀ : Target N) (B : ℕ) : Prop := τ.f = τ₀.f ∧ ∀ E, (law τ.point).pr E ≤ B * (law τ₀.point).pr E

theorem error_nonneg (τ : Target N) (A : Predictor N I) : 0 ≤ τ.error A := Law.const_le_ex _ fun _ => Law.pr_nonneg _ _

theorem error_le_one (τ : Target N) (A : Predictor N I) : τ.error A ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one _ _

/-- Spare examples may be ignored. -/
theorem error_restrict (τ : Target N) (A : Predictor N I) (e : I ↪ J) :
    (τ.error fun p : (J → Example N) × V N => A (fun i => p.1 (e i), p.2)) = τ.error A :=
  ex_restrict e.injective fun X => (unif τ.Ξ).pr fun ξ => A (fun i => τ.sample (X i), τ.point ξ) ≠ τ.f (τ.point ξ)

end Target

/-- A learner is a random predictor with circuits of the given size. -/
structure Learner (N : ℕ) (I : Type) [Finite I] (size : ℕ) : Type 1 where
  Ω : Coins
  predict : Ω → Predictor N I
  circuit : ∀ ω, HasCirc (predict ω) size

def Learner.error (A : Learner N I s) (τ : Target N) : ℝ := (unif A.Ω).ex fun ω => τ.error (A.predict ω)

theorem Learner.enlarge {I : Type} [Fintype I] (A : Learner N I s) (examples : Fintype.card I ≤ s') (size : s ≤ s') :
    ∃ A' : Learner N (Fin s') s', ∀ τ, A'.error τ = A.error τ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (examples.trans_eq (Fintype.card_fin s').symm)
  exact ⟨⟨A.Ω, fun ω p => A.predict ω (fun i => p.1 (e i), p.2), fun ω => ((A.circuit ω).mono size).comp_proj (by fun_prop)⟩,
    fun τ => ex_congr _ fun ω => τ.error_restrict (A.predict ω) e⟩

end LearningDnf
