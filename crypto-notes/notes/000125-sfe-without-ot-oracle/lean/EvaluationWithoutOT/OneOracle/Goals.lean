import EvaluationWithoutOT.Definitions.Model
import EvaluationWithoutOT.Background.Algorithms

/-!
# From an attack on average to an attack relative to one oracle (Section 6.2)

An attack has a `Goal`, such as guessing the key, and is improved in two steps.

* `Goal.OnAverage`: for a given law of the oracle, an attack with few queries meets the goal whenever the oracle is no
  worse than average.
* `Goal.Covered`: with polynomially many bits of advice, it does so for all but a tiny fraction of the oracles.
* `Goal.Reached`: relative to one fixed oracle, every efficient protocol has an efficient attack.
-/

noncomputable section
namespace EvaluationWithoutOT
open Shared
open Cryptography (QueryAlg)

variable {Ω Q R Z : Type}

/-- A protocol whose computation is free, and whose queries are counted. -/
structure QueryProtocol (Q R Z : Type) where
  rounds : ℕ
  length : ℕ
  say : Party → View → QueryAlg Q R BitString
  output : Party → View → QueryAlg Q R Z

def QueryProtocol.run (π : QueryProtocol Q R Z) (O : Q → R) : Protocol Z :=
  ⟨π.rounds, π.length, fun p v => (π.say p v).run O, fun p v => (π.output p v).run O⟩

/-- The protocol has size at most `t`, and asks only queries in `ok`. -/
structure QueryProtocol.Within (π : QueryProtocol Q R Z) (ok : Set Q) (t : ℕ) : Prop where
  rounds : π.rounds ≤ t
  length : π.length ≤ t
  say : ∀ p v, (π.say p v).AsksWithin ok t
  output : ∀ p v, (π.output p v).AsksWithin ok t

/-- The view is short enough to arise in `P`, on an input of at most two bits. -/
structure View.Fits (v : View) (P : Protocol Z) : Prop where
  input : v.input.length ≤ 2
  tape : v.tape.length ≤ P.length
  rounds : v.messages.length ≤ P.rounds
  messages : ∀ m ∈ v.messages, m.length ≤ P.length

/-- The two protocols differ only on views that are too long to arise. -/
structure Protocol.Agrees (P P' : Protocol Z) : Prop where
  rounds : P.rounds = P'.rounds
  length : P.length = P'.length
  say : ∀ p (v : View), v.Fits P → P.say p v = P'.say p v
  output : ∀ p (v : View), v.Fits P → P.output p v = P'.output p v

/-- What it means for the deterministic adversaries `A (0, ·), A (1, ·), …` to break a protocol. -/
structure Goal where
  Met : Protocol Bool → (ℕ × View → Bool) → Prop
  congr : ∀ {P P' A}, Protocol.Agrees P P' → Met P A → Met P' A

/-- A distribution of oracles, as far as it is needed to choose one of them. `Rare t E` says that the typical oracles
in `E` have probability well below `4 ^ (-t)`, so that a union bound over all strings is possible. -/
structure RandomOracle (Ω Q R : Type) where
  answer : Ω → Q → R
  price : Q → ℕ
  Typical : Ω → Prop
  Rare : ℕ → Set Ω → Prop
  rare_empty : ∀ t, Rare t ∅
  rare_mono : ∀ {t t' E E'}, Rare t E → t' ≤ t → E' ⊆ E → Rare t' E'
  avoid : ∀ E : BitString → Set Ω, (∀ d, Rare d.length (E d)) → ∃ ω, Typical ω ∧ ∀ d, ω ∉ E d

def RandomOracle.cheap (W : RandomOracle Ω Q R) (t : ℕ) : Set Q := {q | W.price q ≤ t}

namespace Goal
variable (G : Goal)

/-- There are an attack on `π` and an experiment `φ` that scores it, both with `q` queries from `ok`. The attack meets
the goal with every oracle whose score is at most `1 / (q + 1)` below the mean under `μ`. -/
def OnAverage (μ : Law (Q → R)) (π : QueryProtocol Q R Bool) (ok : Set Q) (q : ℕ) : Prop :=
  ∃ (A : ℕ × View → QueryAlg Q R Bool) (φ : (Q → R) → ℝ), (∀ x, (A x).AsksWithin ok q) ∧ IsExperiment ok q φ ∧
    ∀ O, μ.ex φ - 1 / (q + 1) ≤ φ O → G.Met (π.run O) fun x => (A x).run O

/-- Each protocol of size `t` that asks only `allowed` queries has `2 ^ poly(t)` attacks, one for each value `h` of the
advice, and it is rare that none of them meets the goal. -/
def Covered (W : RandomOracle Ω Q R) (allowed : Set Q) : Prop :=
  ∃ q, PolyBounded q ∧ ∀ t (π : QueryProtocol Q R Bool), π.Within (allowed ∩ W.cheap t) t →
    ∃ A : ℕ → ℕ × View → QueryAlg Q R Bool, (∀ h x, (A h x).AsksWithin (W.cheap (q t)) (q t)) ∧
      W.Rare t {ω | ∀ h < 2 ^ q t, ¬G.Met (π.run (W.answer ω)) fun x => (A h x).run (W.answer ω)}

/-- Every protocol that is efficient relative to `O₁` is broken by adversaries that are efficient relative to `O`. -/
def Reached (O₁ O : Oracle) : Prop :=
  ∀ m P, Protocol.IsEfficient m O₁ P → ∃ A : ℕ → ℕ × View → Bool, Efficient m O A ∧ ∀ κ, G.Met (P κ) (A κ)

end Goal
end EvaluationWithoutOT
