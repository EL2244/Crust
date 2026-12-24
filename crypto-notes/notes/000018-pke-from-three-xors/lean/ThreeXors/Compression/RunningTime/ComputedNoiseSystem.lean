import ThreeXors.Compression.NoiseSystem.SystemWithCoins
import Foundations.Bridge.PolySize
import Foundations.Math.Fold
import Foundations.Math.Loss
import Foundations.Notions.EveryLength
import Foundations.PolyTime.Bits.LinearHash
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Bits.Spanned
import Foundations.PolyTime.Calculus.Budget
import Foundations.PolyTime.Circuit.RichAdvice
import Foundations.PolyTime.Circuit.Sized
import Foundations.PolyTime.Machine.Circuit
import Foundations.PolyTime.Program.Vector
import Foundations.Prob.Beside
import Foundations.Prob.Hash
import Foundations.Prob.Queries
import Foundations.Prob.Stream
import Foundations.Prob.Tree

/-! # Computable noise systems

`UBlockSystem` is the conclusion of Proposition 29.9(b) for the noise system. It lists what has to be computed in
polynomial time so that the circuits of the compression scheme can be written, as in Theorem 13.8(c). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys Unif BiasedNoise

/-- Representations as data for the types in a noise system, so that algorithms can work with them. -/
class BlockCodes {X : Type} [Fintype X] [DecidableEq X] {p d σ Z : ℕ} (C : BlockSystem X p d σ Z) : Type where
  [products : Coded C.coins.Pr]
  [coins : ∀ j, Coded (C.blocks.Coins j)] [coinsIdx : ∀ j, Coded (Idx (C.blocks.Coins j))]
  [first : Coded C.M] [firstIdx : Coded (Idx C.M)]
  [second : Coded C.M'] [secondIdx : Coded (Idx C.M')]
  [short : Coded C.Ω] [shortIdx : Coded (Idx C.Ω)]

attribute [instance_reducible, instance] BlockCodes.products BlockCodes.coins BlockCodes.coinsIdx
  BlockCodes.first BlockCodes.firstIdx BlockCodes.second BlockCodes.secondIdx BlockCodes.short BlockCodes.shortIdx

/-- The noise system `C a` is computed from the input `e a` in polynomial time, and its tables have polynomial length.
This covers the public set and the selected columns, generators for the spaces of the seeds and for a small space that
contains U, and circuits of size `σ` for each entry of the samplers, the noises and the coin maps. -/
structure UBlockSystem {α : Type} (e : α → Unif.Tree) {X : α → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
    [∀ a, Coded (X a)] {p d σ Z : α → ℕ} (C : ∀ a, BlockSystem (X a) (p a) (d a) (σ a) (Z a))
    [∀ a, BlockCodes (C a)] : Prop where
  coords : Listed e X
  /-- Tables have polynomial length. -/
  points : PBound e fun a => 2 ^ Fintype.card (X a)
  /-- The number of bits of the sampler of Σ. -/
  marks : PTime e fun a => (C a).samplers.nm
  /-- The number of bits of the sampler of Γ. -/
  guesses : PTime e fun a => (C a).samplers.ng
  rows : PTime e fun a => (C a).coins.rows
  products : Listed e fun a => (C a).coins.Pr
  /-- In this and the next three fields, strings are converted to and from their bits in polynomial time. -/
  coins : ∀ j, PSpace e fun a => (C a).blocks.Coins j
  first : PSpace e fun a => (C a).M
  second : PSpace e fun a => (C a).M'
  short : PSpace e fun a => (C a).Ω
  seeds : USpan e fun a => (C a).seeds
  seeds' : USpan e fun a => (C a).coins.seeds
  /-- Generators of a space of dimension at most `d` that contains U. -/
  thin : ∃ U : ∀ a, Submodule F2 (Table (X a)), USpan e U ∧
    ∀ a, (C a).blocks.thin ≤ U a ∧ Module.finrank F2 (U a) ≤ d a
  /-- The public set, from the first seed. -/
  ind : PTime (ext e fun a => (C a).M) fun q => (C q.1).ind q.2
  /-- The selected columns, from the second seed. -/
  sel : PTime (ext e fun a => (C a).M') fun q => (C q.1).coins.sel q.2
  /-- For each point, a circuit for the sampler of Σ. -/
  sm : UCirc (ext e fun a => X a → F2) (fun q b => ((C q.1).samplers.sm b : Table (X q.1)) q.2) fun q => σ q.1
  /-- For each point, a circuit for the sampler of Γ. -/
  sg : UCirc (ext e fun a => X a → F2) (fun q b => ((C q.1).samplers.sg b : Table (X q.1)) q.2) fun q => σ q.1
  /-- For each point, a circuit for each noise. -/
  val : ∀ j, UCirc (ext e fun a => X a → F2)
    (fun q (z : (C q.1).blocks.Coins j × F2) => (C q.1).blocks.val j q.2 z.1 z.2) fun q => σ q.1
  /-- For each point, a circuit for each coin map. -/
  part : UCirc (ext e fun a => Option ((C a).coins.Pr × Fin 2) × (X a → F2))
    (fun q o => (C q.1).coins.part q.2.1 o q.2.2) fun q => σ q.1

end Pke.IndependentFactors
