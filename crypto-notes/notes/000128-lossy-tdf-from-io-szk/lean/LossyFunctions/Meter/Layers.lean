import LossyFunctions.Meter.Samplers
import LossyFunctions.Hybrids.Blind

/-!
# The three layers of the meter

The meter is built from an attacker who tells two halves with disjoint images from two halves with the same image, with
advantage `γ`. Each layer reads 0 on what has few values and `γ` on what has very many, and each is blind to more than
the one before.

1. `IsTest`, the paper's Φ, reads truth tables (file `Halves`).
2. `IsSamplerTest`, the paper's Φ̄, reads distributions. It tolerates only changes that are exponentially small in `n`
   (files `Coins` and `Retry`).
3. `IsMeter`, the paper's Ψ, tolerates any renaming and any small change (files `Reweighted`, `Histogram`, `Weights` and
   `Ends`).

The file `Assembly` puts the layers together. In `Mixture` and `Ladder`, the meter decides Statistical Difference.

The scales are `u ≪ w ≪ ℓ ≪ n ≪ m`. An instance of the hard problem has size `u`, a secret place has `w` bits, "few
values" are `2 ^ poly(ℓ)`, a table has about `2 ^ n` entries, and the weights have `m` digits.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

variable [Regime] {X Y : Index → Type}

/-- The table has at most `2 ^ poly(ℓ)` values. -/
def FewValues (ℓ : Scale) (L : ∀ i, X i → Y i) : Prop :=
  ∃ S : ∀ i, Finset (Y i), (Exp ℓ fun i => (S i).card) ∧ ∀* i, ∀ x, L i x ∈ S i

variable [Attackers] [∀ i, Bits (X i)] [∀ i, Bits (Y i)]

/-- **Lemma 9.3.** A test that separates one-to-one tables from tables with few values and two similar halves. -/
structure IsTest (u ℓ n s : Scale) (γ : Index → ℝ) (Φ : ∀ i, (Bool × Str (n i) → Y i) → ℝ) : Prop where
  observer : Observer s Φ
  names : BlindToNames s Φ
  one_to_one {L : ∀ i, Bool × Str (n i) → Y i} : Small s L → (∀* i, Injective (L i)) → (fun i => Φ i (L i)) ~[u] γ
  few {L : ∀ i, Bool × Str (n i) → Y i} {t : Scale} : Small s L → FewValues ℓ L → ℓ ≪ t → t ≪ n →
    (∀* i, ∀ y, |(law fun x => L i (true, x)).mass y - (law fun x => L i (false, x)).mass y| ≤ 1 / 2 ^ t i) →
    (fun i => Φ i (L i)) ~[u] fun _ => 0

/-- **Lemma 9.4.** A test of the output distribution of a sampling circuit. -/
structure IsSamplerTest [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (u ℓ n m : Scale) (γ : Index → ℝ)
    (G : ∀ i, (Y i → ℝ) → ℝ) : Prop where
  bounded : ∃ B, Poly ⊤ B ∧ ∀* i, ∀ μ, |G i μ| ≤ B i
  estimable {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Data (K i)] {μ : ∀ i, K i → Y i → ℝ} : Samples m μ →
    Estimable m fun i k => G i (μ i k)
  close {μ ν : ∀ i, Y i → ℝ} : Sampled m μ → Sampled m ν →
    (∀ y : ∀ i, Y i, (fun i => μ i (y i)) ~[n] fun i => ν i (y i)) → (fun i => G i (μ i)) ~[n] fun i => G i (ν i)
  swap {μ : ∀ i, Y i → ℝ} : Sampled m μ → ∀ a b : ∀ i, Y i,
    (fun i => G i fun y => μ i (Equiv.swap (a i) (b i) y)) ~[n] fun i => G i (μ i)
  few {μ : ∀ i, Y i → ℝ} {S : ∀ i, Finset (Y i)} : Sampled m μ → (Exp ℓ fun i => (S i).card) →
    (∀* i, ∀ y ∉ S i, μ i y = 0) → (fun i => G i (μ i)) ~[u] fun _ => 0
  many {μ : ∀ i, Y i → ℝ} {M : Index → ℕ} : Sampled m μ → (∀* i, ∀ y, μ i y ≤ 1 / 2 ^ (3 * n i)) → Poly m M →
    (∀* i, 1 ≤ M i * ∑ y, μ i y) → (fun i => G i (μ i)) ~[u] γ

/-- **A meter** (Lemma 9.9 and Theorem 9.7). It reads 0 on a distribution with few values, and `γ` on one in which every
value is very unlikely. The reading does not change if the values are renamed, by any permutation at all, and the
distribution is moved a little. -/
structure IsMeter [∀ i, Data (X i)] (u w ℓ n : Scale) (γ : Index → ℝ) (Ψ : ∀ i, (X i → Y i) → ℝ) : Prop where
  observer : Observer n Ψ
  few {C : ∀ i, X i → Y i} : Small n C → FewValues ℓ C → (fun i => Ψ i (C i)) ~[u] fun _ => 0
  many {C : ∀ i, X i → Y i} : Small n C → (∀* i, ∀ y, (law (C i)).mass y ≤ 1 / 2 ^ (3 * n i)) →
    (fun i => Ψ i (C i)) ~[u] γ
  close {C C' : ∀ i, X i → Y i} (φ : ∀ i, Equiv.Perm (Y i)) : Small n C → Small n C' →
    ((fun i => statDist ((law (C i)).map (φ i)) (law (C' i))) ~[w] fun _ => 0) →
    (fun i => Ψ i (C i)) ~[u] fun i => Ψ i (C' i)

end LossyFunctions.Meter
