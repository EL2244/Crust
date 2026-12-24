import Shared.Probability.Measure.Definitions

/-!
# Measurable functions

Further rules by which `fun_prop` proves that a formula is measurable. `measurable_set` does the same for a set
`{x | p x}`.
-/

noncomputable section

open scoped Matrix

variable {α β γ ι κ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

instance Matrix.instMeasurableSingletonClass [Countable ι] [Countable κ] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Matrix ι κ α) := inferInstanceAs (MeasurableSingletonClass (ι → κ → α))

attribute [fun_prop] Measurable.le' Measurable.lt

namespace Measurable

@[fun_prop] theorem matrix_of {f : α → ι → κ → β} (hf : Measurable f) : Measurable fun a => Matrix.of (f a) := hf

/-- A measurable choice among countably many measurable functions. -/
theorem select [Countable β] [MeasurableSingletonClass β] {c : α → β} (hc : Measurable c) {f : β → α → γ}
    (hf : ∀ b, Measurable (f b)) : Measurable fun a => f (c a) a :=
  (measurable_from_prod_countable_right (f := fun p : β × α => f p.1 p.2) hf).comp (hc.prodMk measurable_id)

variable {p : α → Prop}

@[fun_prop] theorem mem_set {f : α → β} {s : Set β} (hf : Measurable f) (hs : MeasurableSet s) :
    Measurable fun a => f a ∈ s := (hf hs).mem

@[fun_prop] theorem ite_prop {_ : DecidablePred p} {f g : α → β} (hp : Measurable p) (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => if p a then f a else g a := .ite hp.setOf hf hg

@[fun_prop] protected theorem decide {_ : DecidablePred p} (hp : Measurable p) : Measurable fun a => decide (p a) :=
  measurable_to_bool (by simpa [Set.preimage] using hp)

@[fun_prop] protected theorem round {f : α → ℝ} (hf : Measurable f) : Measurable fun a => round (f a) := by
  simp only [round_eq]
  fun_prop

@[fun_prop] theorem intCast {f : α → ℤ} (hf : Measurable f) : Measurable fun a => (f a : ℝ) := of_discrete.comp hf
@[fun_prop] theorem natCast {f : α → ℕ} (hf : Measurable f) : Measurable fun a => (f a : ℝ) := of_discrete.comp hf

@[fun_prop] protected theorem dotProduct [Fintype ι] {u v : α → ι → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => u a ⬝ᵥ v a :=
  Finset.measurable_fun_sum _ fun _ _ => hu.eval.fun_mul hv.eval

@[fun_prop] theorem mulVec [Fintype ι] {u : α → ι → ℝ} {A : α → Matrix κ ι ℝ} (hA : Measurable A) (hu : Measurable u) :
    Measurable fun a => A a *ᵥ u a :=
  Measurable.of_eval fun k => ((measurable_pi_apply (X := fun _ : κ => ι → ℝ) k).comp hA).dotProduct hu

@[fun_prop] theorem update [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {x : α → ∀ i, X i} {i : ι}
    {y : α → X i} (hx : Measurable x) (hy : Measurable y) : Measurable fun a => Function.update (x a) i (y a) :=
  measurable_update'.comp (hx.prodMk hy)

end Measurable

/-- Proves that a set `{x | p x}` is measurable, where `p` is a formula whose quantifiers range over countable types. -/
macro "measurable_set" : tactic =>
  `(tactic| (refine Measurable.setOf ?_
             repeat' first
               | fun_prop
               | with_reducible refine Measurable.and ?_ ?_
               | with_reducible refine Measurable.or ?_ ?_
               | with_reducible refine Measurable.not ?_
               | with_reducible refine Measurable.imp ?_ ?_
               | with_reducible refine Measurable.exists fun _ => ?_
               | with_reducible refine Measurable.forall fun _ => ?_))
