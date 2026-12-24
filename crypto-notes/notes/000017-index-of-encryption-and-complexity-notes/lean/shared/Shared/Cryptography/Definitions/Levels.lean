import Mathlib

/-!
# Negligible functions and levels of security

Every notion of security against circuits is first defined at one length, as a claim `P S ε` that attackers of size `S`
have advantage at most `ε`. A *level* turns a sequence of such claims into an asymptotic one. For example,
`Polynomially fun n => OneWay (f n)` is the textbook definition of one-wayness against circuits, for inputs of polynomial
length. Sizes are functions of `n` and not of the length of the input.
-/

noncomputable section
namespace Cryptography
open Filter

/-- `ε` falls faster than every inverse polynomial: `n ^ c * ε n` tends to 0 for every `c`. -/
def Negligible (ε : ℕ → ℝ) : Prop := Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ)) ε

/-- A level of security says for which security parameters `n`, sizes `S` and advantages `ε` a claim `P n S ε` has to
hold. -/
abbrev Level : Type := (ℕ → ℕ → ℝ → Prop) → Prop

/-- For all large `n`, attackers of size `S n` have advantage at most `1 / S n`. For a scheme, this has to be compared with
the size of the honest parties, since `n` can be rescaled. At a size `n ^ c`, some efficient encryption scheme without keys is secure. -/
def AtSize (S : ℕ → ℕ) : Level := fun P => ∀ᶠ n in atTop, P n (S n) (1 / S n)

/-- Attackers of size polynomial in `n` have negligible advantage. -/
def Polynomially : Level := fun P => ∀ c : ℕ, AtSize (· ^ c) P

/-- For some `δ > 0`, attackers of size `2 ^ n ^ δ` have advantage at most `2 ^ (-n ^ δ)`. -/
def Subexponentially : Level := fun P => ∃ δ : ℝ, 0 < δ ∧ AtSize (fun n => 2 ^ ⌊(n : ℝ) ^ δ⌋₊) P

/-- Polynomial security for infinitely many `n`, in place of all large `n`. -/
def InfinitelyOften : Level := fun P => ∀ c : ℕ, ∃ᶠ n in atTop, P n (n ^ c) (1 / (n ^ c : ℕ))

/-- For all large `n`, attackers of polynomial size have advantage at most `ε n`. This weak level is for assumptions, such as sparse LPN,
that fail with a small but noticeable probability. -/
def WithAdvantage (ε : ℕ → ℝ) : Level := fun P => ∀ c : ℕ, ∀ᶠ n in atTop, P n (n ^ c) (ε n)

end Cryptography
