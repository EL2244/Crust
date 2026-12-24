import Shared.Complexity.Definitions.PolyTime
import Shared.Cryptography.Definitions.Attackers

/-!
# Efficient algorithms

The algorithms of a scheme are Turing machines without advice. Each receives a parameter `a`, which is usually the
security parameter `n : ℕ` and is then written in unary. All randomness comes from fair coins.
-/

noncomputable section
namespace Cryptography
open Complexity

section
variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- One machine computes `f a x` in time polynomial in the lengths of the codes of `a` and `x`. Numbers are coded in
unary unless their type is `Binary`, and functions as tables. -/
def Efficient (f : ∀ a, X a → Y a) : Prop := PolyTime fun p : Σ a, X a => f p.1 p.2

/-- Given `a`, one machine draws exactly from `μ a` in polynomial time. So all probabilities are dyadic fractions. -/
def Samplable (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ (coins : α → ℕ) (g : ∀ a, Str (coins a) → Y a), PolyTime coins ∧ Efficient g ∧ ∀ a, μ a = law (g a)

end

/-- Probabilistic polynomial time: `f a x` is the distribution of the output of one machine on the input `a`, `x`. -/
def PPT {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] (f : ∀ a, X a → Law (Y a)) : Prop :=
  Samplable fun p : Σ a, X a => f p.1 p.2

/-- `f x` is the distribution of the output of a circuit with at most `S` gates and at most `S` fair coins. -/
def HasRandomCirc {X Y : Type} [Bits X] [Bits Y] (f : X → Law Y) (S : ℕ) : Prop :=
  ∃ r ≤ S, ∃ g : X × Str r → Y, HasCirc g S ∧ ∀ x, f x = law fun ρ => g (x, ρ)

/-! ## Attackers without advice -/

/-- The advantage of the randomized test `D` in telling `μ` from `ν`. -/
def advantage {X : Type} (D : X → Law F2) (μ ν : Law X) : ℝ := |(μ.bind D).pr (· = 1) - (ν.bind D).pr (· = 1)|

/-- Every test that runs in probabilistic polynomial time has negligible advantage. -/
def UniformlyIndistinguishable {X : ℕ → Type} [∀ n, Coded (X n)] (μ ν : ∀ n, Law (X n)) : Prop :=
  ∀ D : ∀ n, X n → Law F2, PPT D → Negligible fun n => advantage (D n) (μ n) (ν n)

/-- Every inverter that runs in probabilistic polynomial time finds a preimage of `f n x`, for uniform `x`, with
negligible probability. An inverter writes a string of `a n` bits, so the notion asks for nothing unless `a n` can be
computed in polynomial time from its input. -/
def UniformlyOneWay {a b : ℕ → ℕ} (f : ∀ n, Str (a n) → Str (b n)) : Prop :=
  ∀ A : ∀ n, Str (b n) → Law (Str (a n)), PPT A →
    Negligible fun n => (unif (Str (a n))).ex fun x => (A n (f n x)).pr (f n · = f n x)

end Cryptography
