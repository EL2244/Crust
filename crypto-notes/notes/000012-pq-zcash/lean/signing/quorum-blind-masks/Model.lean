import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.Basic
/- The model of Section 1: linear schemes, adaptive adversaries, and Open, Hide and Only. -/
open Finset
namespace Masks

variable {K : Type} [Field K] {F A : Type} [AddCommGroup F] [Module K F] [AddCommGroup A] [Module K A]
  {Ctx Var : Type} {N t : ℕ}

/-- The value at `y` of the polynomial with coefficients `f`, of degree below `t`. -/
def eval (f : Fin t → F) (y : K) : F := ∑ d : Fin t, y ^ (d : ℕ) • f d

/-- A linear scheme for the members `Fin N`, at the points `x`. Shares lie in `F` and answers in `A`.
Each context has one mask in `K` for each `v : Var`, known to the members `holders v`. -/
structure Scheme (K F A Ctx Var : Type) (N : ℕ) [Field K] [AddCommGroup F] [Module K F]
    [AddCommGroup A] [Module K A] where
  x : Fin N → K
  x_inj : Function.Injective x
  x_ne : ∀ i, x i ≠ 0
  holders : Var → Finset (Fin N)
  onShare : Ctx → Fin N → F →ₗ[K] A
  onMasks : Ctx → Fin N → (Var → K) →ₗ[K] A
  own : ∀ m i w, (∀ v, i ∈ holders v → w v = 0) → onMasks m i w = 0

/-- A deterministic adaptive adversary. A corrupted member shows its share and all masks that it holds. -/
inductive Adversary (K F A Ctx Var : Type) (N : ℕ) where
  | stop
  | ask (m : Ctx) (i : Fin N) (next : A → Adversary K F A Ctx Var N)
  | corrupt (i : Fin N) (next : F × (Ctx → Var → K) → Adversary K F A Ctx Var N)

inductive Event (K F A Ctx Var : Type) (N : ℕ) where
  | ask (m : Ctx) (i : Fin N) (y : A)
  | corrupt (i : Fin N) (s : F × (Ctx → Var → K))

namespace Scheme
variable (S : Scheme K F A Ctx Var N)

def answer (f : Fin t → F) (w : Ctx → Var → K) (m : Ctx) (i : Fin N) : A :=
  S.onShare m i (eval f (S.x i)) + S.onMasks m i (w m)

def state (f : Fin t → F) (w : Ctx → Var → K) (i : Fin N) : F × (Ctx → Var → K) :=
  (eval f (S.x i), fun m v => if i ∈ S.holders v then w m v else 0)

/-- The transcript of a run. -/
def run (f : Fin t → F) (w : Ctx → Var → K) : Adversary K F A Ctx Var N → List (Event K F A Ctx Var N)
  | .stop => []
  | .ask m i next => .ask m i (S.answer f w m i) :: run f w (next (S.answer f w m i))
  | .corrupt i next => .corrupt i (S.state f w i) :: run f w (next (S.state f w i))
end Scheme

open Classical in
noncomputable def corrupted (τ : List (Event K F A Ctx Var N)) : Finset (Fin N) :=
  univ.filter fun i => ∃ s, Event.corrupt i s ∈ τ

open Classical in
noncomputable def asked (τ : List (Event K F A Ctx Var N)) (m : Ctx) : Finset (Fin N) :=
  univ.filter fun i => ∃ y, Event.ask m i y ∈ τ

/-- Some context has `t - |C|` honest answers. -/
def Quorum (t : ℕ) (τ : List (Event K F A Ctx Var N)) : Prop :=
  ∃ m, t ≤ #(asked τ m ∪ corrupted τ)

namespace Scheme
variable (S : Scheme K F A Ctx Var N)

/-- Any `t` answers on one context give the secrets, by linear maps. -/
def Open (t : ℕ) : Prop :=
  ∀ m (Q : Finset (Fin N)), #Q = t → ∃ α : Fin N → A →ₗ[K] F,
    ∀ (f : Fin t → F) w, ∑ i ∈ Q, α i (S.answer f w m i) = eval f (0 : K)

/-- A transcript with at most `c` corruptions and no quorum is equally likely for any two secrets, over
uniform sharings and masks. -/
def Hide (t c : ℕ) : Prop :=
  ∀ adv τ (a a' : F), #(corrupted τ) ≤ c → ¬ Quorum t τ →
    Nat.card {p : (Fin t → F) × (Ctx → Var → K) // eval p.1 (0 : K) = a ∧ S.run p.1 p.2 adv = τ} =
    Nat.card {p : (Fin t → F) × (Ctx → Var → K) // eval p.1 (0 : K) = a' ∧ S.run p.1 p.2 adv = τ}

/-- A transcript with at most `c` corruptions and a quorum is equally likely, over uniform masks, for any
two sharings with the same secrets and the same corrupt shares. -/
def Only (t c : ℕ) : Prop :=
  ∀ adv τ (f f' : Fin t → F), #(corrupted τ) ≤ c → Quorum t τ → eval f (0 : K) = eval f' (0 : K) →
    (∀ i ∈ corrupted τ, eval f (S.x i) = eval f' (S.x i)) →
    Nat.card {w // S.run f w adv = τ} = Nat.card {w // S.run f' w adv = τ}
end Scheme

end Masks
