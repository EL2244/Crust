import OneWayHelp.Machines.Calculus

/-!
# What the protocol needs of a pseudorandom generator

Theorem 8.4 of the paper, which is the theorem of Håstad, Impagliazzo, Levin and Luby in its uniform, black-box form. It
works length by length, so that it serves for ordinary and for infinitely-often security.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

/-- The probability that the randomized algorithm `R` finds a preimage of `f v`, for a uniform `v`. -/
def inversionRate {ℓ : ℕ} (f : Str ℓ → Str ℓ) (R : Str ℓ → Law (Str ℓ)) : ℝ :=
  (unif (Str ℓ)).ex fun v => (R (f v)).pr fun w => f w = f v

/-- How much more often the randomized test `D` accepts an output of `G` than a uniform string. -/
def preference {s k : ℕ} (G : Str s → Str k) (D : Str k → Law Bool) : ℝ :=
  ((unif (Str s)).ex fun x => (D (G x)).pr (· = true)) - (unif (Str k)).ex fun y => (D y).pr (· = true)

/-- A black-box construction of a pseudorandom generator from a one-way function. -/
structure Generator where
  /-- The length of the seed, for a function on `ℓ` bits. The paper calls it `k₀`. -/
  seed : ℕ → ℕ
  /-- The generator with `k` bits of output. -/
  run : ∀ {ℓ : ℕ}, (Str ℓ → Str ℓ) → ∀ k : ℕ, Str (seed ℓ) → Str k
  seed_time : PolyTime seed
  /-- Whatever can compute `f` can compute the generator. -/
  run_time : ∀ {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {ℓ k : α → ℕ}
    {f : ∀ a, Str (ℓ a) → Str (ℓ a)} {x : ∀ a, Str (seed (ℓ a))}, PTime e ℓ → PTime e k →
    (OTime (ext e fun a => Str (ℓ a)) (fun p => f p.1 p.2) fun p => O p.1) → PTime e x →
    OTime e (fun a => run (f a) (k a) (x a)) O
  /-- Whatever can compute `f`, and can run a test that noticeably prefers the generator's output, can invert `f`. -/
  secure : ∀ c : ℕ, ∃ d ℓ₀ : ℕ, ∀ {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {ℓ k : α → ℕ}
    {f : ∀ a, Str (ℓ a) → Str (ℓ a)} {D : ∀ a, Str (k a) → Law Bool}, PTime e ℓ → PTime e k →
    (OTime (ext e fun a => Str (ℓ a)) (fun p => f p.1 p.2) fun p => O p.1) →
    (OPPT (ext e fun a => Str (k a)) (fun p => D p.1 p.2) fun p => O p.1) →
    ∃ R : ∀ a, Str (ℓ a) → Law (Str (ℓ a)), (OPPT (ext e fun a => Str (ℓ a)) (fun p => R p.1 p.2) fun p => O p.1) ∧
      ∀ a, ℓ₀ ≤ ℓ a → k a ≤ ℓ a ^ c → 1 / (ℓ a : ℝ) ^ c ≤ preference (run (f a) (k a)) (D a) →
        1 / (ℓ a : ℝ) ^ d ≤ inversionRate (f a) (R a)

end OneWayHelp
