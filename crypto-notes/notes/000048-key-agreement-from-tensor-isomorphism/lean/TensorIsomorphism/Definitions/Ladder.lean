import Shared.Complexity.PolyTime.Bits.Space
import TensorIsomorphism.Definitions.Conventions

/-!
# Ladders (Definition 7.1)

A `Ladder` holds what the parties need to run the protocol. `Ladder.Valid` holds the conditions on it, and
`Ladder.IsEfficient` says that the maps of a family of ladders take polynomial time.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography

/-! ## Moves -/

/-- A move from objects `X` with witnesses `W` to objects `X'` with witnesses `W'`. -/
structure Move (X W X' W' : Type) : Type 1 where
  /-- The public coins `ρ`. -/
  Coins : Type
  /-- The indices `u` of the children. -/
  Child : Type
  [bitsCoins : Bits Coins] [codedCoins : Coded Coins] [inhabitedCoins : Inhabited Coins]
  [fintypeChild : Fintype Child] [codedChild : Coded Child]
  coins : Law Coins
  /-- The child `m_u(y, ρ)`. -/
  child : Child → X → Coins → X'
  /-- Bob's choice: the index of the correct child, and a witness for it. -/
  correct : X → W → Coins → Child × W'

namespace Move
attribute [instance] bitsCoins codedCoins inhabitedCoins fintypeChild codedChild
variable {X W X' W' : Type} (m : Move X W X' W')

/-- The correct child of a live pair is live, whatever the coins. -/
def Steers (Live : X → W → Prop) (Live' : X' → W' → Prop) : Prop :=
  ∀ y w ρ, Live y w → let (u, w') := m.correct y w ρ; Live' (m.child u y ρ) w'

/-- For each index `u` there is a randomized circuit of size `size` that, given `x` drawn from `μ'`, invents a parent
and coins. The three are within statistical distance `ζ` of a parent drawn from `μ`, with real coins and its child
`u`. -/
def HasPreimageSampler [Bits X] [Bits X'] (μ : Law X) (μ' : Law X') (ζ : ℝ) (size : ℕ) : Prop :=
  ∀ u, ∃ sampler : Law (X' → X × m.Coins), (∀ f ∈ sampler.support, HasCirc f size) ∧
    Close ζ (μ'.bind fun x => sampler.map fun f => (f x, x))
      (μ.bind fun y => m.coins.map fun ρ => ((y, ρ), m.child u y ρ))

end Move

/-! ## Ladders -/

/-- A ladder with the levels `0, …, L`. The walk does not use the levels after `L`. -/
structure Ladder : Type 1 where
  L : ℕ
  /-- The objects at each level. -/
  X : ℕ → Type
  /-- The masks. -/
  G : ℕ → Type
  /-- The witnesses. -/
  W : ℕ → Type
  [bitsX : ∀ j, Bits (X j)] [codedX : ∀ j, Coded (X j)] [inhabitedX : ∀ j, Inhabited (X j)]
  [finiteG : ∀ j, Finite (G j)] [nonemptyG : ∀ j, Nonempty (G j)] [codedG : ∀ j, Coded (G j)]
  [codedW : ∀ j, Coded (W j)]
  μ : ∀ j, Law (X j)
  mask : ∀ j, G j → X j → X j
  maskWitness : ∀ j, G j → W j → W j
  Live : ∀ j, X j → W j → Prop
  move : ∀ j, Move (X j) (W j) (X (j + 1)) (W (j + 1))
  /-- The distribution of Bob's first pair. -/
  top : Law (X 0 × W 0)
  /-- The test, which is applied at level `L`. -/
  Z : ∀ j, X j → Prop

namespace Ladder
attribute [instance] bitsX codedX inhabitedX finiteG nonemptyG codedG codedW
variable (𝓛 : Ladder)

/-- The conditions of Definition 7.1, with preimage samplers of size `size`. -/
structure Valid (ζ δ : ℝ) (size : ℕ) : Prop where
  one_le : 1 ≤ 𝓛.L
  /-- Masks erase history: `[x h]` is distributed as `[x]`. This is all that is needed of the action of a group. -/
  erases : ∀ j ≤ 𝓛.L, ∀ h x, law (𝓛.mask j · (𝓛.mask j h x)) = law (𝓛.mask j · x)
  invariant : ∀ j ≤ 𝓛.L, ∀ g, (𝓛.μ j).map (𝓛.mask j g) = 𝓛.μ j
  mask_live : ∀ j ≤ 𝓛.L, ∀ g x w, 𝓛.Live j x w → 𝓛.Live j (𝓛.mask j g x) (𝓛.maskWitness j g w)
  /-- (Top) -/
  top : 𝓛.top.map Prod.fst = 𝓛.μ 0 ∧ ∀ p ∈ 𝓛.top.support, 𝓛.Live 0 p.1 p.2
  /-- (Correct child) -/
  correct_child : ∀ j < 𝓛.L, (𝓛.move j).Steers (𝓛.Live j) (𝓛.Live (j + 1))
  /-- (Preimage sampling) -/
  preimage_sampling : ∀ j < 𝓛.L, (𝓛.move j).HasPreimageSampler (𝓛.μ j) (𝓛.μ (j + 1)) ζ size
  /-- (Read) -/
  read : (∀ x w, 𝓛.Live 𝓛.L x w → 𝓛.Z 𝓛.L x) ∧ (𝓛.μ 𝓛.L).pr (𝓛.Z 𝓛.L) ≤ δ ∧ δ ≤ 1 / 2

/-- For any fixed masks, a circuit of size `size` computes the list of masked children. -/
def AnswersIn (size : ℕ) : Prop :=
  ∀ j < 𝓛.L, ∀ h : (𝓛.move j).Child → 𝓛.G (j + 1),
    HasCirc (fun (p : 𝓛.X j × (𝓛.move j).Coins) u => 𝓛.mask (j + 1) (h u) ((𝓛.move j).child u p.1 p.2)) size

/-- The total number `D` of children. -/
def D : ℕ := ∑ j : Fin 𝓛.L, Fintype.card (𝓛.move j).Child

end Ladder

/-! ## Efficient families

Definition 7.1 also says: "All maps are efficient, masks and coins can be sampled efficiently." The fields `blank` ask
for a default value, which a party reads in place of a message that is missing. -/

variable {α : Type} [Coded α]

/-- Circuits are given an element as `Bits` writes it, and machines as `Coded` does. The two hold the same information:
in polynomial time one can list the positions of the bits, and pass from either form to the other. The library calls
this `PSpace`, which has nothing to do with PSPACE. Its time is that of Turing machines, by `Sanity.written_iff`. -/
def Written (X : α → Type) [∀ a, Coded (X a)] [∀ a, Bits (X a)] : Prop := ∃ _ : ∀ a, Coded (Idx (X a)), PSpace enc X

/-- A family of moves has polynomially many children, and takes polynomial time. -/
structure Move.IsEfficient {X W X' W' : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (W a)] [∀ a, Coded (X' a)]
    [∀ a, Coded (W' a)] (m : ∀ a, Move (X a) (W a) (X' a) (W' a)) : Prop where
  children : PolyTime fun a => allOf (m a).Child
  short : Short fun a => (m a).Coins
  written : Written fun a => (m a).Coins
  blank : PolyTime fun a => (default : (m a).Coins)
  coins : NearlySamplable fun a => (m a).coins
  child : Efficient fun a (p : (m a).Child × X a × (m a).Coins) => (m a).child p.1 p.2.1 p.2.2
  correct : Efficient fun a (p : X a × W a × (m a).Coins) => (m a).correct p.1 p.2.1 p.2.2

/-- A family of ladders has polynomial length, and its maps take polynomial time. A pair `l : α × ℕ` names a ladder and
one of its levels, which may be one of the unused ones. -/
structure Ladder.IsEfficient (𝓛 : α → Ladder) : Prop where
  length : PolyTime fun a => (𝓛 a).L
  top : NearlySamplable fun a => (𝓛 a).top
  /-- Objects, masks and witnesses are all short. -/
  short : Short fun l : α × ℕ => (𝓛 l.1).X l.2 ⊕ (𝓛 l.1).G l.2 ⊕ (𝓛 l.1).W l.2
  written : Written fun l : α × ℕ => (𝓛 l.1).X l.2
  blank : PolyTime fun l : α × ℕ => (default : (𝓛 l.1).X l.2)
  objects : NearlySamplable fun l : α × ℕ => (𝓛 l.1).μ l.2
  masks : NearlySamplable fun l : α × ℕ => unif ((𝓛 l.1).G l.2)
  mask : Efficient fun l : α × ℕ => Function.uncurry ((𝓛 l.1).mask l.2)
  maskWitness : Efficient fun l : α × ℕ => Function.uncurry ((𝓛 l.1).maskWitness l.2)
  moves : Move.IsEfficient fun l : α × ℕ => (𝓛 l.1).move l.2
  test : PolyDecidable {p : Σ l : α × ℕ, (𝓛 l.1).X l.2 | (𝓛 p.1.1).Z p.1.2 p.2}

end TensorIsomorphism
