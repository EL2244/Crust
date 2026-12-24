import EKEX.Observers
import EKEX.Definitions.Session
import Shared.Cryptography.Definitions.Encodings

/-! # The runs of a batch, seen from outside

The direct product theorem replaces the runs of a batch one at a time. They are not independent, because their codes lie on
Alice's polynomials, so we must say how a replacement takes part. This file lists all that the theorem needs to know.

A run first draws a *plan*: the secret choices that decide whether it is kept. The plans of different runs are independent.
The messages are then *assembled* from the plans. In place of a plan, a run may be given a fixed *view*; it then prescribes
its body in every round. As long as the polynomials have room for that, a run can be drawn alone and the others around it. -/

noncomputable section
namespace EKEX
open Complexity Finset

/-- What becomes of a run. Nearly all agreeing runs are `hidden`. In an `exposed` one, the fact that Bob kept it may give
away its bit. -/
inductive Verdict
  | hidden | exposed | disagreeing | discarded
  deriving DecidableEq

/-- How Alice's runs are divided into half-batches, and what her polynomials can carry. -/
structure Layout (W : ℕ) where
  half : Fin W → Bool
  /-- The number of runs in a half-batch. -/
  size : ℕ
  card_half : ∀ i, #{j | half j = half i} = size
  /-- In a half-batch, at most this many of her coins have the same value: `size / 2` plus the imbalance. -/
  most : ℕ
  /-- The degree bounds in the first round and in the others. -/
  (firstDegree degree : ℕ)

namespace Layout
variable {W : ℕ} (L : Layout W)

def Balanced (a : Fin W → Bool) : Prop := ∀ g x, #{j | L.half j = g ∧ a j = x} ≤ L.most

/-- In every round, fewer runs other than `i` prescribe a body than the degree bound allows, if Alice has the coins `a` and
the runs in `fixed` have fixed views. -/
structure Room (fixed : Finset (Fin W)) (a : Fin W → Bool) (i : Fin W) : Prop where
  first : #fixed < L.firstDegree
  later : ∀ x, #{j | j ≠ i ∧ L.half j = L.half i ∧ (j ∈ fixed ∨ a j = x)} < L.degree

end Layout

structure RunModel (P : Protocol) extends Layout P.runs where
  (View Plan : Type)
  [viewBits : Bits View]
  [planBits : Bits Plan]
  /-- The view of a run on its own, with uniform bodies in place of values of the polynomials. -/
  alone : Plan → Law View
  /-- The plan prescribes a body only in rounds in which Alice relays when she has this coin. -/
  Fits : Plan → Bool → Prop
  assemble : (Fin P.runs → Plan ⊕ View) → Law P.Messages
  /-- If the others leave room, a run may be drawn first and then given as a fixed view. -/
  assemble_update : ∀ (d : Fin P.runs → Plan ⊕ View) (fixed : Finset (Fin P.runs)) (a : Fin P.runs → Bool) (i : Fin P.runs),
    (∀ j, j ≠ i → j ∉ fixed → ∃ y, d j = .inl y ∧ Fits y (a j)) → toLayout.Room fixed a i → ∀ x b, Fits x b →
    assemble (Function.update d i (.inl x)) = (alone x).bind fun v => assemble (Function.update d i (.inr v))
  /-- The plan of a real run, given the coin of the party who plays Alice in it. -/
  plan : Bool → Law Plan
  plan_fits : ∀ a, ∀ x ∈ (plan a).support, Fits x a
  verdict : Plan → Verdict
  /-- The bit that run `i` contributes to Bob's string. -/
  keyBit : Fin P.runs → Plan → Bool
  keyBit_hidden : ∀ i a, ∀ x ∈ (plan a).support, verdict x = .hidden → keyBit i x = a
  /-- The plan of an ideal hidden run. It has no bit, and prescribes nothing. -/
  ideal : Law Plan
  ideal_fits : ∀ a, ∀ x ∈ ideal.support, Fits x a
  /-- A batch is drawn as: almost balanced coins, then independent plans, then the messages. -/
  batch_eq : (P.batch.map fun B => (B.messages, B.bobString, B.kept, fun i => B.bobString i != B.aliceString i)) =
    (uniformOn toLayout.Balanced).bind fun a => (Law.pi fun i => plan (a i)).bind fun x =>
      (assemble fun i => .inl (x i)).map fun m => (m, fun i => keyBit i (x i),
        fun i => decide (verdict (x i) ≠ .discarded), fun i => decide (verdict (x i) = .disagreeing))

attribute [instance] RunModel.viewBits RunModel.planBits

namespace RunModel
variable {P : Protocol} (R : RunModel P)

/-- The plan of a hidden run with the bit `a`. -/
def hidden (a : Bool) : Law R.Plan := (R.plan a).cond fun x => R.verdict x = .hidden

def verdicts : Law Verdict := (R.plan false).map R.verdict

/-- The verdict is independent of Alice's coin. -/
def Impartial : Prop := ∀ a, (R.plan a).map R.verdict = R.verdicts

/-- A circuit can draw a batch. The factor `slack` is for protocols with longer codes. -/
structure Efficient (slack : ℕ := 1) : Prop where
  runs : P.runs ≤ 2 ^ 10
  plan_len : len R.Plan ≤ 2 ^ 50
  view_len : len R.View ≤ 2 ^ 50
  hidden : Samples R.hidden (2 ^ 72 * slack)
  ideal : Samples (fun _ : Unit => R.ideal) (2 ^ 72 * slack)
  assemble : Samples R.assemble (2 ^ 86 * slack)

/-- The view of a hidden run, with its bit. -/
def realRun : Law (R.View × Bool) := (unif Bool).bind fun a => ((R.hidden a).bind R.alone).map fun v => (v, a)

/-- The view of an ideal run, with an independent bit. -/
def idealRun : Law (R.View × Bool) := (R.ideal.bind R.alone).prod (unif Bool)

/-- **One run** hides its bit: to an observer of size `T ≥ T₀` the real and the ideal run differ by `τ ρ + σ T`. -/
def OneRun (O : Observers) (T₀ τ σ : ℝ) : Prop := ∀ T, T₀ ≤ T → O.Indist T τ (σ * T) R.realRun R.idealRun

end RunModel
end EKEX
