import FunctionInversion.Trees.Adaptive
import Shared.Probability.Divergence.Pinsker

/-!
# The divergence of the answers of a decision tree

Let `μ` be the joint law of a function `f` and some data `z`, and let a decision tree that depends on `z` read the set
`S z f`. We measure how far its answers are from those of a uniform function that is independent of the data.

It is convenient to keep the answers inside a whole function. So we *forget* the values that were not read, by drawing
them afresh, and take the divergence of the result. The chain rule, Fact 4.2, then says how this grows with `S`.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable {U Y ζ : Type} [DecidableEq U] [Finite U] [Finite Y] [Nonempty Y]

/-- Keep the data and the values on `S`, and replace all other values by uniform ones. -/
def forget (S : ζ → (U → Y) → Finset U) (μ : Law ((U → Y) × ζ)) : Law ((U → Y) × ζ) :=
  μ.bind fun (f, z) => (unif (U → Y)).map fun g => ((S z f).piecewise f g, z)

/-- The divergence, in nats, of the data and the answers on `S` from data drawn from `ν` and uniform answers. -/
def information (μ : Law ((U → Y) × ζ)) (ν : Law ζ) (S : ζ → (U → Y) → Finset U) : ℝ :=
  klDiv (forget S μ) ((unif (U → Y)).prod ν)

variable {S S' : ζ → (U → Y) → Finset U} {μ : Law ((U → Y) × ζ)} {ν : Law ζ} {d : ℝ}

theorem ex_forget (φ : (U → Y) × ζ → ℝ) :
    (forget S μ).ex φ = 𝐄 w ∼ μ, 𝐄 g : U → Y, φ ((S w.2 w.1).piecewise w.1 g, w.2) := rfl

/-- Forgetting does not affect what the answers determine. -/
theorem ex_forget_of_determined {φ : (U → Y) × ζ → ℝ} (h : ∀ z, DeterminedBy (S z) fun f => φ (f, z)) :
    (forget S μ).ex φ = μ.ex φ := by
  rw [ex_forget]
  exact μ.ex_congr fun w => (Law.ex_congr _ ((h w.2).on_piecewise (Subset.refl _))).trans (Law.ex_const _ _)

theorem pr_forget_of_determined {E : (U → Y) × ζ → Prop} (h : ∀ z, DeterminedBy (S z) fun f => E (f, z)) :
    (forget S μ).pr E = μ.pr E :=
  ex_forget_of_determined (φ := fun w => 𝟙[E w]) fun z => (h z).comp ind

/-- Data processing: the answers are no farther from uniform than the whole function. -/
theorem forget_klAtMost (close : KLAtMost μ ((unif (U → Y)).prod ν) d) (adaptive : ∀ z, Adaptive (S z)) :
    KLAtMost (forget S μ) ((unif (U → Y)).prod ν) d := by
  have uniform : forget S ((unif (U → Y)).prod ν) = (unif (U → Y)).prod ν := Law.ext' fun φ => by
    rw [ex_forget, Law.ex_prod', Law.ex_prod']
    exact ν.ex_congr fun z => (adaptive z).ex_piecewise fun f => φ (f, z)
  rw [← uniform]
  exact close.bind_left _

/-- After forgetting, functions with the same answers are equally likely. -/
theorem mass_forget_determined (adaptive : ∀ z, Adaptive (S z)) (z : ζ) :
    DeterminedBy (S z) fun f => (forget S μ).mass (f, z) := by
  classical
  have le (f f' : U → Y) (agree : ∀ x ∈ S z f, f' x = f x) : (forget S μ).mass (f, z) ≤ (forget S μ).mass (f', z) := by
    simp only [Law.mass_def, ← ex_ind, ex_forget]
    refine μ.ex_mono fun w => ?_
    -- Exchange the values of `f` and `f'` in the fresh function.
    conv_rhs => rw [← ex_involution (fun (g : U → Y) x => Equiv.swap (f x) (f' x) (g x)) fun _ => by simp]
    refine Law.ex_mono _ fun g => ind_mono fun e => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [(adaptive w.2).on_piecewise (Subset.refl _)] at agree
    refine Prod.ext (funext fun x => ?_) rfl
    by_cases hx : x ∈ S w.2 w.1 <;> simp [hx, agree]
  exact fun f g agree => le_antisymm (le g f fun x hx => (agree x (adaptive z f g agree ▸ hx)).symm) (le f g agree)

/-- **Fact 4.2, with Pinsker's inequality.** Reading on from `S` to `S'` adds the divergence of the new answers. If it
adds little, then they are close to the answers of a uniform extension. -/
theorem chain_rule (close : KLAtMost μ ((unif (U → Y)).prod ν) d) (adaptive : ∀ z, Adaptive (S z))
    (more : ∀ z f, S z f ⊆ S' z f) :
    2 * statDist (forget S' μ) (forget S μ) ^ 2 ≤ information μ ν S' - information μ ν S := by
  have same {φ : (U → Y) × ζ → ℝ} (h : ∀ z, DeterminedBy (S z) fun f => φ (f, z)) :
      (forget S' μ).ex φ = (forget S μ).ex φ := by
    rw [ex_forget_of_determined h, ex_forget_of_determined fun z => (h z).mono (more z)]
  have mass := mass_forget_determined (μ := μ) adaptive
  have sub : (forget S' μ).support ⊆ (forget S μ).support := fun w hw => by
    have null : (forget S' μ).pr ((forget S μ).mass · = 0) = 0 :=
      (same (φ := fun w => 𝟙[(forget S μ).mass w = 0]) fun z => (mass z).comp fun p => 𝟙[p = 0]).trans
        (Law.pr_eq_zero_iff.2 fun _ => Law.mem_support.1)
    exact Law.mem_support.2 (Law.pr_eq_zero_iff.1 null w hw)
  have sub' := (forget_klAtMost close adaptive).1
  refine (pinsker sub).trans_eq ?_
  rw [information, information, klDiv_eq_sub sub, klDiv_eq_sub sub', klDiv_eq_sub (sub.trans sub'),
    same (φ := fun w => Real.log ((forget S μ).mass w)) fun z => (mass z).comp Real.log,
    same (φ := fun w => Real.log (((unif (U → Y)).prod ν).mass w)) fun z f g _ => by
      simp only [Law.mass_prod, mass_unif']]
  ring

end FunctionInversion
