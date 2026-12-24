import Mathlib
import Shared.Probability.Gaussian.Definitions
import Shared.Complexity.Definitions.Bits

/-!
# Tensor PCA, and the contraction of a network

Only the results of Part III use this file. It takes two measures on `ι → ℝ` from the shared library: `stdGaussian ι`,
the product of standard Gaussians, and `uniformSphere ι`, the direction of such a vector.
-/

noncomputable section

namespace PlantedClique

open Complexity Filter MeasureTheory

/-! ## Circuits that read and write real numbers -/

/-- A number in two's complement, with `S` places on each side of the point. The first bit has the weight -2^S,
and digit `i` has the weight 2^(i - S). -/
abbrev Numeral (S : ℕ) : Type := Bool × (Fin (2 * S) → Bool)

/-- What a circuit of size `S` reads of a real number. -/
def digits (S : ℕ) (y : ℝ) : Numeral S := (decide (y < 0), fun i => decide (⌊y * 2 ^ S / 2 ^ i.val⌋ % 2 = 1))

/-- The number that a circuit has written. -/
def value {S : ℕ} (w : Numeral S) : ℝ := (∑ i, if w.2 i then 2 ^ i.val / 2 ^ S else 0) - if w.1 then 2 ^ S else 0

/-- A circuit with at most `S` gates computes `f`, reading and writing `S` places on each side of the point. The paper
also charges a gate for each digit, which makes no difference to what has polynomial size. -/
def HasRealCirc {In Out : Type} [Finite In] [Finite Out] (f : (In → ℝ) → Out → ℝ) (S : ℕ) : Prop :=
  ∃ A : (In → Numeral S) → Out → Numeral S, HasCirc A S ∧ ∀ y k, f y k = value (A (fun i => digits S (y i)) k)

/-! ## Tensor PCA -/

/-- A tensor of order `P` and side `n`. -/
abbrev Tensor (P n : ℕ) : Type := (Fin P → Fin n) → ℝ

/-- The tensor σ x^{⊗P} + G. The noise `G` is not symmetrized. -/
def spiked {P n : ℕ} (σ : ℝ) (x : Fin n → ℝ) (G : Tensor P n) : Tensor P n := fun I => σ * ∏ j, x (I j) + G I

/-- `y` is a good answer for the unit vector `x`: it is not zero, and |⟨x, y⟩| ≥ 0.9 |y| in the Euclidean norm. -/
def Aligned {n : ℕ} (x y : Fin n → ℝ) : Prop := y ≠ 0 ∧ 0.9 * ‖WithLp.toLp 2 y‖ ≤ |x ⬝ᵥ y|

/-- The probability that `f` gives a good answer on σ x^{⊗P} + G, for a uniform unit vector x and Gaussian noise G. -/
def pcaSuccess {P n : ℕ} (σ : ℝ) (f : Tensor P n → Fin n → ℝ) : ℝ :=
  ((uniformSphere (Fin n)).prod (stdGaussian (Fin P → Fin n))).real {p | Aligned p.1 (f (spiked σ p.1 p.2))}

/-- Some circuit of size `S` solves tensor PCA at the signal-to-noise ratio `σ` with probability 0.95. -/
def PcaSolvable (P n : ℕ) (σ : ℝ) (S : ℕ) : Prop :=
  ∃ f : Tensor P n → Fin n → ℝ, HasRealCirc f S ∧ 0.95 ≤ pcaSuccess σ f

/-- **The assumption of Theorem 14.1.** For every order P ≥ 3, every sequence 0 ≤ σ(n) = o(n^(P/4)), every C and all
large n, no circuit of size n^C solves tensor PCA at the signal-to-noise ratio σ(n) with probability 0.95. -/
def TensorPcaAssumption : Prop :=
  ∀ P : ℕ, 3 ≤ P → ∀ σ : ℕ → ℝ, (∀ n, 0 ≤ σ n) → σ =o[atTop] (fun n => (n : ℝ) ^ (P / 4 : ℝ)) →
    ∀ C : ℕ, ∀ᶠ n in atTop, ¬PcaSolvable P n (σ n) (n ^ C)

/-- **(Odd-order), in Section 14.1.** At every odd order P + 1 ≥ 3, tensor PCA is hard at the ratio n^(P/4). -/
def HardAtOddOrders : Prop :=
  ∀ P : ℕ, 2 ≤ P → Even P → ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, ¬PcaSolvable (P + 1) n ((n : ℝ) ^ (P / 4 : ℝ)) (n ^ C)

/-- **(Near-threshold), in Section 14.1.** For every C, tensor PCA of order three is hard for circuits of size n^C at
some constant fraction of the threshold. -/
def HardNearThreshold : Prop :=
  ∀ C : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ¬PcaSolvable 3 n (ε * (n : ℝ) ^ (3 / 4 : ℝ)) (n ^ C)

/-! ## Networks -/

/-- **Definition 14.4.** A network has `k` nodes with the legs 0, 1 and 2. Leg 1 of `u` is joined to leg 0 of `next u`,
and these edges form one cycle through all nodes. Leg 2 of `u` is joined to leg 2 of `mate u`. -/
structure Network (k : ℕ) : Type where
  next : Equiv.Perm (Fin k)
  mate : Fin k → Fin k
  cycle : ∀ u w, next.SameCycle u w
  involutive : mate.Involutive
  mate_ne : ∀ u, mate u ≠ u

/-- The contraction of a network with a tensor of order three and side `m` on each node. It is a sum over all choices of
indices that agree on joined legs, divided by m^(3k/4). -/
def Network.contraction {k m : ℕ} (H : Network k) (z : Fin k × (Fin 3 → Fin m) → ℝ) : ℝ :=
  (∑ i : Fin k → Fin 3 → Fin m, if ∀ u, i u 1 = i (H.next u) 0 ∧ i u 2 = i (H.mate u) 2 then ∏ u, z (u, i u) else 0) /
    (m : ℝ) ^ (3 * k / 4 : ℝ)

/-- On Gaussian tensors of side `m`, no circuit of size `m ^ C` with values in [-1, 1] has correlation above `1 / m`
with the contraction. The paper's randomized tests are mixtures of such circuits. -/
def Network.IsHard {k : ℕ} (H : Network k) (C m : ℕ) : Prop :=
  ∀ f : (Fin k × (Fin 3 → Fin m) → ℝ) → ℝ, HasRealCirc (fun z (_ : Unit) => f z) (m ^ C) → (∀ z, |f z| ≤ 1) →
    |∫ z, f z * H.contraction z ∂stdGaussian _| ≤ 1 / (m : ℝ)

end PlantedClique
