import SixRounds.Six.Chains
import Shared.Probability.Basic

/-!
# Computing with values of the round functions that stay hidden

An observer of the real world writes down expressions in the values of `F`, and now and then has one of them revealed.

A *perturbation* `δ` marks the values of `F` to which some unknown word is added. To first order, an expression changes by
that word or not at all. The expression is still hidden if it is changed by a perturbation that changes nothing revealed. So
perturbations are the duals of the paper's formal variables.

A hidden expression is nearly uniform. Two things follow: revealing it gives a random word, and a sum of four words that is
hidden is almost never zero. `AtMost` is the calculus of these two facts, and `Six.Coincidences` proves it sound. It takes
the place of the paper's games G₂ and G₃ and of its substitution lemma (Lemma 13.10).
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type}

/-- An expression in words, XOR and the round functions. -/
inductive Expr (K W : Type) : Type
  | word (w : W)
  | add (a b : Expr K W)
  | call (i : Fin 6) (k : K) (a : Expr K W)

variable [AddCommGroup W] (F : Point K W → W)

namespace Expr

/-- The value of an expression. -/
@[simp] def val : Expr K W → W
  | word w => w
  | add a b => a.val + b.val
  | call i k a => F (i, k, a.val)

/-- Its change under a perturbation. -/
@[simp] def change (δ : Point K W → F2) : Expr K W → F2
  | word _ => 0
  | add a b => a.change δ + b.change δ
  | call i k a => δ (i, k, a.val F)

/-- The expression reads `F` only at points of `S`. -/
@[simp] def ReadsIn (S : Set (Point K W)) : Expr K W → Prop
  | word _ => True
  | add a b => a.ReadsIn S ∧ b.ReadsIn S
  | call i k a => a.ReadsIn S ∧ (i, k, a.val F) ∈ S

end Expr

/-- A *call* is a point whose input is an expression. Its site is the point at which it reads `F`. -/
def site (a : Point K (Expr K W)) : Point K W := (a.1, a.2.1, a.input.val F)

/-- The perturbation changes none of the revealed expressions. -/
def Keeps (revealed : List (Expr K W)) (δ : Point K W → F2) : Prop := ∀ e ∈ revealed, e.change F δ = 0

/-- The word 0, and the inputs and outputs of the given calls. -/
def components (calls : Set (Point K (Expr K W))) : Set (Expr K W) :=
  {e | e = .word 0 ∨ ∃ p ∈ calls, e = p.input ∨ e = .call p.1 p.2.1 p.input}

/-- No relation among four components holds by accident: any that holds survives the perturbations. -/
def NoCoincidence (revealed : List (Expr K W)) (calls : Set (Point K (Expr K W))) : Prop :=
  ∀ δ, Keeps F revealed δ → ∀ a ∈ components calls, ∀ b ∈ components calls, ∀ c ∈ components calls, ∀ d ∈ components calls,
    a.val F + b.val F = c.val F + d.val F → a.change F δ + b.change F δ = c.change F δ + d.change F δ

/-- `AtMost S revealed X v` says that the event `X` has probability at most `v`, given the values of the revealed expressions and
apart from coincidences. The observer may read `F` only at the points of `S F`. -/
inductive AtMost [Finite W] (S : (Point K W → W) → Set (Point K W)) :
    List (Expr K W) → ((Point K W → W) → Prop) → ℝ → Prop
  /-- Every event has probability at most 1, and an impossible one has probability 0. -/
  | trivial {revealed X v} (nonneg : 0 ≤ v) (one : ∀ F, X F → 1 ≤ v) : AtMost S revealed X v
  /-- The event may be shrunk and the bound raised. -/
  | mono {revealed X X' v v'} (h : AtMost S revealed X' v') (hX : ∀ F, X F → X' F) (hv : v' ≤ v) : AtMost S revealed X v
  /-- We may assume that there is no coincidence among finitely many calls. -/
  | generic {revealed X v} (calls : Set (Point K (Expr K W))) (finite : calls.Finite)
      (reads : ∀ F, X F → ∀ p ∈ calls, (Expr.call p.1 p.2.1 p.input).ReadsIn F (S F))
      (h : AtMost S revealed (fun F => X F ∧ NoCoincidence F revealed calls) v) : AtMost S revealed X v
  /-- Revealing a hidden expression gives a uniformly random word. -/
  | reveal {revealed X} (e : Expr K W) (v : W → ℝ) (reads : ∀ F, X F → e.ReadsIn F (S F))
      (hidden : ∀ F, X F → ∃ δ, Keeps F revealed δ ∧ e.change F δ = 1)
      (h : ∀ w, AtMost S (e :: revealed) (fun F => X F ∧ e.val F = w) (v w)) : AtMost S revealed X ((unif W).ex v)

end SixRounds.Six
