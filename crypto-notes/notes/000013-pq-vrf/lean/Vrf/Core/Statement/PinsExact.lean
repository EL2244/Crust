import Vrf.Core.Statement.PinsGroup
/-! # The hard problems and the ideal primitives, written out as sums

Each value is a sum over all instances at every size, program and environment, with the number of instances written out. -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Matrix Finset

/-- A program meets each permutation, or each family of permutations, with the same chance, and reads it as a fixed function. -/
def Primitives : Prop := ∀ (K X : Type) [Fintype K] [Fintype X],
  (∀ p, (idealPerm X).Pr p = (∑ f : Equiv.Perm X, (Env.fixed fun | (true, x) => f x | (false, y) => f.symm y).Pr p) /
    (Fintype.card X).factorial) ∧
  ∀ p, (idealCipher K X).Pr p = (∑ f : K → Equiv.Perm X, (Env.fixed fun | (k, true, x) => f k x | (k, false, y) => (f k).symm y).Pr p) /
    (Fintype.card X).factorial ^ Fintype.card K
/-- The matrix is uniform and given to the solver. Secret, noise and the uniform vector are drawn apart from it. -/
def Lattices : Prop := ∀ (Q T A : Type) (R : Q → Type) (E : Env Q R) [CommRing A] [Fintype A] (m k : ℕ),
  let n : ℝ := Fintype.card A; let times (M : Matrix (Fin m) (Fin k) A) (x : Fin k → A) i := ∑ j, M i j * x j
  (∀ χ ψ (f : (Fin m → A) → T) D, mlweShown E χ ψ f D =
    (∑ M, ∑ s, ∑ e, (χ s).toReal * (ψ e).toReal * E.Pr (D (M, f fun i => times M s i + e i))) / n ^ (m * k) -
    (∑ M, ∑ u, E.Pr (D (M, f u))) / n ^ (m * k + m)) ∧
  ∀ short B, msis E short B = (∑ M, E.Pr ((fun x => (∃ j, x j ≠ 0) ∧ short x (times M x)) <$> B M)) / n ^ (m * k)
/-- One key or one permutation serves all calls. One public value serves the image, the solver and the check. -/
def Keyed : Prop := ∀ (Q : Type) (R : Q → Type) (E : Env Q R),
  (∀ (K X : Type) [Fintype K] [Nonempty K] [Fintype X] (F : K → X → Prog Q R X) D,
    let w (f : X → Prog Q R X) := E.Pr (D.via fun | .inl y => call y | .inr x => f x)
    prp E F D = (∑ k, w (F k)) / Fintype.card K - (∑ f : Equiv.Perm X, w fun x => pure (f x)) / (Fintype.card X).factorial) ∧
  ∀ (A S T : Type) [Fintype A] [Fintype S] (ρ : PMF A) (f : A → S → T) (χ : PMF S) B,
    oneWay E (sample ρ) (fun a s => pure (f a s)) χ B =
      ∑ a, ∑ s, (ρ a).toReal * (χ s).toReal * E.Pr ((f a · = f a s) <$> B a (f a s))
/-- The function of one-wayness may read the oracle that the solver reads: with one call it inverts, and with none it guesses. -/
def OneWayShares : Prop := let w := oneWay (.random fun _ : Unit => bit) (pure ()) (fun _ s => xor s <$> call ()) bit
  w (fun _ t => xor t <$> call ()) = 1 ∧ w (fun _ t => pure t) = 1 / 2
/-- An act that shows the oracle's answer and opens nothing. -/
@[reducible] def relay : System Unit fun _ => Bool :=
  { echo with
    Act := Unit, Ans := fun _ => Bool, act := fun _ _ s => (·, s) <$> call (), done := fun _ _ => true, opens := fun _ _ => False }
/-- **A count of oracle calls leaves requests free.** A player with no call of its own reads the oracle through an honest party.
So a premise on all players with few calls must also bound their requests. -/
def FreeRequests : Prop := let A : relay.Player _ := fun _ => (fun y => [((), y)]) <$> req relay (.act ())
  (∀ k, Law.Calls Sum.isLeft (A k) 0) ∧ ¬ Sends Sum.isLeft A 0 ∧ relay.chance (.random fun _ => bit) (relay.predicts 1) A = 1
end Vrf.Core.Pins
