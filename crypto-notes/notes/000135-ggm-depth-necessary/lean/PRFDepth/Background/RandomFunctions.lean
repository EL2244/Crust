import PRFDepth.Definitions
import Shared.Probability.Basic
import Shared.Probability.Part
/-!
# Random functions on an infinite domain, and distinguishing

A law has finite support, so a random function can be uniform only at finitely many points. That will be enough.
-/
noncomputable section
namespace PRFDepth
open Cryptography

theorem card_str (k : ℕ) : (Fintype.card (Str k) : ℝ) = 2 ^ k := by simp

section
variable {Q : Type} [DecidableEq Q] {R : Q → Type} [∀ q, Finite (R q)] [∀ q, Nonempty (R q)]

/-- The value at `q` is uniform and independent of the others: drawing it afresh changes nothing. -/
def UniformAt (μ : Law (∀ q, R q)) (q : Q) : Prop :=
  ∀ φ, μ.ex φ = μ.ex fun O => (unif (R q)).ex fun a => φ (Function.update O q a)

theorem exists_uniformAt (R : Q → Type) [∀ q, Finite (R q)] [∀ q, Nonempty (R q)] {Γ : Set Q} (finite : Γ.Finite) :
    ∃ μ : Law (∀ q, R q), ∀ q ∈ Γ, UniformAt μ q := by
  classical
  have := finite.to_subtype
  let extend (x : ∀ q : Γ, R q) (q : Q) : R q := if h : q ∈ Γ then x ⟨q, h⟩ else Classical.arbitrary _
  refine ⟨(Law.pi fun q : Γ => unif (R q)).map extend, fun q hq φ => ?_⟩
  rw [Law.ex_map, Law.ex_map, Law.ex_pi_update _ (⟨q, hq⟩ : Γ)]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun a => congrArg φ (funext fun p => ?_)
  by_cases h : p = q
  · subst h
    simp [extend, hq]
  · simp [extend, h]

end

/-- A verdict as the number 0 or 1. -/
def indicator (b : Bool) : ℝ := if b then 1 else 0

theorem pr_eq_ex_indicator {U : Type} (μ : Law U) (D : U → Bool) : μ.pr (D · = true) = μ.ex fun u => indicator (D u) :=
  μ.pr_eq _

theorem gap_eq {U : Type} (μ ν : Law U) (D : U → Bool) :
    gap μ ν D = (μ.ex fun u => indicator (D u)) - ν.ex fun u => indicator (D u) := by
  rw [gap, pr_eq_ex_indicator, pr_eq_ex_indicator]

theorem gap_without_public_string {K U : Type} [Finite K] [Nonempty K] [Finite U] [Nonempty U] (g : K → U)
    (D : Unit × U → Bool) :
    gap ((unif Unit).bind fun c => law fun seed => (c, g seed)) (unif _) D = gap (law g) (unif U) fun y => D ((), y) :=
  congrArg₂ (· - ·) ((unif Unit).ex_const ((law g).pr fun y => D ((), y) = true)) (pr_unif_snd fun y => D ((), y) = true)

/-- Two tests that rarely disagree accept about equally often. -/
theorem abs_ex_indicator_sub_le {U : Type} (μ : Law U) (D D' : U → Bool) :
    |μ.ex fun u => indicator (D u) - indicator (D' u)| ≤ μ.pr fun u => D u ≠ D' u := by
  rw [μ.pr_eq]
  exact (μ.abs_ex_le _).trans (μ.ex_mono fun u => by cases D u <;> cases D' u <;> simp [indicator])

end PRFDepth
