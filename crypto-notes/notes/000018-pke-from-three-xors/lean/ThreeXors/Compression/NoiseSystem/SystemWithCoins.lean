import ThreeXors.Background.Probability.UniformOnSubspace
import ThreeXors.Compression.Encoding.NoiseSystemRequirements

/-! # Noise systems with coins and sizes

`BlockSystem` is the whole of Definition 13.3: a `NoiseSystem` with its public set, its coin maps and the bounds on its
sizes. It differs from the paper in (Coins). A second public seed selects some of the columns, and the coins have to
look uniform only on these. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

open Pke.Keys

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The coin maps of Definition 13.3(iv) with the condition (Inputs), for the input space `word`. Each expands a short
string in `Ω` to a table that depends only on the column. A public seed in `M` selects the columns. -/
structure CoinMaps (word : Submodule F2 (Table X)) (M Ω : Type) [AddCommGroup M] [Module F2 M] [Zero Ω] : Type 1 where
  /-- The set H of the coordinates that give the row. -/
  rows : Finset X
  /-- The indices π of the products in the coins. -/
  Pr : Type
  [fintype : Fintype Pr]
  /-- The subspace from which the second seed is drawn. -/
  seeds : Submodule F2 M
  /-- The indicator of the columns that a seed selects. -/
  sel : M → Table X
  sel_mem : ∀ k ∈ seeds, sel k ∈ Bl rows
  /-- The map ψ₀, with the index `none`, and the maps ψ_{π,0} and ψ_{π,1}. -/
  part : Option (Pr × Fin 2) → Ω → Table X
  part_mem : ∀ a o, part a o ∈ Bl rows
  part_zero : ∀ a, part a 0 = 0
  /-- If each row has its own string, the values of a coin map form an input table. -/
  mem : ∀ a, ∀ s : (rows → F2) → Ω, (fun x => part a (s fun c => x c) x) ∈ word
  /-- The functions of the row are input tables. -/
  row_le : Bl rowsᶜ ≤ word
  /-- So are the functions of the column. -/
  col_le : Bl rows ≤ word

attribute [instance] CoinMaps.fintype

namespace CoinMaps
variable {word : Submodule F2 (Table X)} {M Ω : Type} [AddCommGroup M] [Module F2 M] [Zero Ω] (Γ : CoinMaps word M Ω)

/-- The coins of one row, ψ₀ + ∑ ψ_{π,0} ψ_{π,1}, expanded from the short string `o`. -/
def coin (o : Ω) : Table X := Γ.part none o + ∑ π, Γ.part (some (π, 0)) o * Γ.part (some (π, 1)) o

/-- (Coins): given the seed, the coins of a row look uniform on the selected columns. -/
def Secure [Finite M] [Bits M] [Finite Ω] (S : ℕ) (ε : ℝ) : Prop :=
  (law fun p : Γ.seeds × Ω => ((p.1 : M), Γ.sel p.1 * Γ.coin p.2)) ≈[S, ε]
    law fun p : Γ.seeds × Bl Γ.rows => ((p.1 : M), Γ.sel p.1 * (p.2 : Table X))

end CoinMaps

/-- A noise system with the parameters (p, d, s₀, Z₀), the last two of which are called `σ` and `Z`. The bias and the
densities are at least 2^-p, and the coins have at most `p` products. The number `d` bounds the dimension of U and the
numbers of random bits, `σ` the cost of one entry, and `Z` the seeds and the work on them. -/
structure BlockSystem (X : Type) [Fintype X] [DecidableEq X] (p d σ Z : ℕ) : Type 1 where
  /-- The cut, the spaces and the two noises. -/
  blocks : W.NoiseSystem X
  [coinsGroup : ∀ j, AddCommGroup (blocks.Coins j)]
  [coinsLinear : ∀ j, LinearBits (blocks.Coins j)]
  spaces : blocks.Spaces
  biased : blocks.Biased (1 / 2 ^ p)
  /-- The samplers of Σ and Γ. -/
  samplers : blocks.Samplers σ σ
  /-- The strings that hold the first seed, which determines the public set. -/
  M : Type
  [group : AddCommGroup M] [module : Module F2 M] [finite : Finite M] [bits : Bits M] [linear : LinearBits M]
  /-- The subspace from which the first seed is drawn. -/
  seeds : Submodule F2 M
  /-- The indicator of the public set. -/
  ind : M → Table X
  /-- (Density). -/
  dense : ∀ x, 1 / 2 ^ p ≤ (unifOn seeds).pr fun k => ind k x = 1
  /-- The strings that hold the second seed, which selects the columns. -/
  M' : Type
  [group' : AddCommGroup M'] [module' : Module F2 M'] [finite' : Finite M'] [bits' : Bits M'] [linear' : LinearBits M']
  /-- The short strings from which the coins of a row are expanded. -/
  Ω : Type
  [groupΩ : AddCommGroup Ω] [finiteΩ : Finite Ω] [bitsΩ : Bits Ω] [linearΩ : LinearBits Ω]
  /-- The coin maps. -/
  coins : CoinMaps blocks.word M' Ω
  products_le : Fintype.card coins.Pr ≤ p
  /-- Each column is selected with probability at least 2^-p. -/
  selected : ∀ x, 1 / 2 ^ p ≤ (unifOn coins.seeds).pr fun k => coins.sel k x = 1
  /-- This and the remaining fields are the bounds of (Sizes). -/
  part_circ : ∀ a x, HasCirc (fun o => coins.part a o x) σ
  ind_circ : HasCirc ind Z
  sel_circ : HasCirc coins.sel Z
  len_le : len M ≤ Z
  len_le' : len M' ≤ Z
  dim_le : Module.finrank F2 blocks.thin ≤ d
  mark_le : samplers.nm ≤ d
  guess_le : samplers.ng ≤ d
  coins_le : ∀ j, len (blocks.Coins j) ≤ d
  rows_le : 2 ^ coins.rows.card * (len Ω + 1) ≤ d
  cols_le : 2 ^ coins.rowsᶜ.card ≤ d

attribute [instance] BlockSystem.coinsGroup BlockSystem.coinsLinear BlockSystem.group BlockSystem.module
  BlockSystem.finite BlockSystem.bits BlockSystem.linear BlockSystem.group' BlockSystem.module' BlockSystem.finite'
  BlockSystem.bits' BlockSystem.linear' BlockSystem.groupΩ BlockSystem.finiteΩ BlockSystem.bitsΩ BlockSystem.linearΩ

/-- The noise system is (S, ε)-secure: (Absorption), (Translation) and (Coins) hold. -/
structure BlockSystem.Secure {p d σ Z : ℕ} (C : BlockSystem X p d σ Z) (S : ℕ) (ε : ℝ) : Prop where
  /-- (Absorption) and (Translation). -/
  blocks : C.blocks.Secure ⟨unifOn C.seeds, C.ind⟩ S ε
  /-- (Coins). -/
  coins : C.coins.Secure S ε

/-- There is an (S, ε)-secure noise system with compression exponent `ℓ`, on at most `a` coordinates and with Z₀ =
2^a. -/
def HasBlockSystem (p a ℓ S : ℕ) (ε : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (d σ : ℕ) (C : BlockSystem X p d σ (2 ^ a)),
    Fintype.card X ≤ a ∧ 0 < σ ∧ σ * d * 2 ^ ℓ ≤ 2 ^ Fintype.card X ∧ C.Secure S ε

end Pke.BiasedNoise
