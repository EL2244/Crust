import ThreeXors.ThinTables.Tables.IndistinguishabilityOnPublicSet
import Foundations.Circuit.Local
import Foundations.Prob.XorLemma

/-! # Noise systems

Definition 13.3, apart from the public set and the coin maps, which `BlockSystem` adds. The spaces Σ, Γ, V, U and Π_j
are called `mark`, `guess`, `word`, `thin` and `cof j`, and the noise E_j is `blk j`. The index j is 0 or 1, where the
paper has 1 or 2. The requirements are stated separately, as `Spaces`, `Biased`, `Secure` and `Samplers`. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.W

variable {X : Type} [Fintype X] [DecidableEq X]

instance (S : Submodule F2 (Table X)) : Finite S := inferInstance
instance (S : Submodule F2 (Table X)) : Nonempty S := ⟨0⟩

/-- The space D_j of the tables that depend only on part `j` of a cut. Part 0 is `C`, and part 1 is its complement. -/
def onPart (C : Finset X) : Fin 2 → Submodule F2 (Table X) := ![Bl Cᶜ, Bl C]

/-- The data of a noise system: a cut of the coordinates, the spaces of the encoding, and two noises. -/
structure NoiseSystem (X : Type) [Fintype X] [DecidableEq X] : Type 1 where
  /-- The first part C₁ of the cut. Its coordinates give the row of a point in the hybrid argument. -/
  C : Finset X
  /-- The space Σ of the arguments of the noise. -/
  mark : Submodule F2 (Table X)
  /-- The space Γ of the guesses and multipliers. -/
  guess : Submodule F2 (Table X)
  /-- The space V of the inputs. -/
  word : Submodule F2 (Table X)
  /-- The space U, which contains the encodings. -/
  thin : Submodule F2 (Table X)
  /-- The space Π_j of the cofactors f for which the noise E_j(m) absorbs mf. -/
  cof : Fin 2 → Submodule F2 (Table X)
  /-- The coins of each noise. -/
  Coins : Fin 2 → Type
  [finite : ∀ j, Finite (Coins j)]
  [nonempty : ∀ j, Nonempty (Coins j)]
  [bits : ∀ j, Bits (Coins j)]
  /-- The entry of a noise at a point, as a function of its coins and of the entry of its argument there. -/
  val : ∀ j, (X → F2) → Coins j → F2 → F2

attribute [instance] NoiseSystem.finite NoiseSystem.nonempty NoiseSystem.bits

namespace NoiseSystem
variable (B : NoiseSystem X)

/-- The noise table E_j(m; ξ), with the argument `m` and the coins `ξ`. -/
def blk (j : Fin 2) (m : Table X) (ξ : B.Coins j) : Table X := fun x => B.val j x ξ (m x)

/-- The conditions (Closure), (Cofactors) and (Range). For the second noise, (Cofactors) has V in place of V + Γ. -/
structure Spaces : Prop where
  one_mark : 1 ∈ B.mark
  one_guess : 1 ∈ B.guess
  one_word : 1 ∈ B.word
  mark_mul : B.mark * B.mark ≤ B.guess
  /-- Γ is closed under the map f ↦ f^y, which copies the row of `y` to all rows. -/
  subst_guess : ∀ f ∈ B.guess, ∀ y, (fun x => f (B.C.piecewise y x)) ∈ B.guess
  /-- So is V. -/
  subst_word : ∀ f ∈ B.word, ∀ y, (fun x => f (B.C.piecewise y x)) ∈ B.word
  /-- (Cofactors) for the first noise. -/
  cof_zero : B.mark * B.guess * (B.word ⊔ B.guess) * onPart B.C 0 ≤ B.cof 0
  /-- (Cofactors) for the second noise. -/
  cof_one : B.mark * B.guess * B.word * onPart B.C 1 ≤ B.cof 1
  /-- (Range) for the guesses and their checks. -/
  thin_mul : B.guess * (B.word ⊔ B.guess * B.guess) ≤ B.thin
  /-- (Range) for the noise. -/
  thin_blk : ∀ j, ∀ m ∈ B.mark, ∀ ξ, B.blk j m ξ ∈ B.thin

/-- A form of (Bias). At a point where its argument is 1 the noise is unbiased, and where its argument is 0 it has bias
at least `β` toward 0. -/
structure Biased (β : ℝ) : Prop where
  one : ∀ j x, ((unif (B.Coins j)).ex fun ξ => F2.sign (B.val j x ξ 1)) = 0
  zero : ∀ j x, β ≤ (unif (B.Coins j)).ex fun ξ => F2.sign (B.val j x ξ 0)

/-- (Absorption) and (Translation) on the public set `A`, against circuits of size `S` and with advantage `ε`. -/
structure Secure {K : Type} [Bits K] (A : Atom X K) (S : ℕ) (ε : ℝ) : Prop where
  /-- (Absorption). -/
  inv : ∀ j, ∀ m ∈ B.mark ⊔ onPart B.C j, ∀ η ∈ B.cof j,
    A.Indist S ε (law (B.blk j m)) (law fun ξ => B.blk j m ξ + m * η)
  /-- (Translation). -/
  switch : ∀ j, ∀ a ∈ onPart B.C j,
    A.Indist S ε (law fun p : B.mark × B.Coins j => B.blk j (p.1 + a) p.2)
      (law fun p : B.mark × B.Coins j => B.blk j p.1 p.2)

/-- The linear maps that sample Σ and Γ from bits, with a part of (Sizes): one entry of a sample costs `ω` gates, and
one entry of a noise costs `σ`. -/
structure Samplers (ω σ : ℕ) : Type where
  /-- The number of bits from which a member of Σ is sampled. -/
  nm : ℕ
  /-- The number of bits from which a member of Γ is sampled. -/
  ng : ℕ
  /-- The sampler of Σ. -/
  sm : (Fin nm → F2) →ₗ[F2] B.mark
  /-- The sampler of Γ. -/
  sg : (Fin ng → F2) →ₗ[F2] B.guess
  sm_surj : Function.Surjective sm
  sg_surj : Function.Surjective sg
  sm_circ : ∀ x, HasCirc (fun b => (sm b : Table X) x) ω
  sg_circ : ∀ x, HasCirc (fun b => (sg b : Table X) x) ω
  val_circ : ∀ j x, HasCirc (fun p : B.Coins j × F2 => B.val j x p.1 p.2) σ

end NoiseSystem

end Pke.Keys.W
