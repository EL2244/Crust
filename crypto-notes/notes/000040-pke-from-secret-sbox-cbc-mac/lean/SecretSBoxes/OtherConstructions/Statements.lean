import SecretSBoxes.Definitions

/-!
# Two Feistel networks and another MAC

These results go beyond the paper. In each of three further constructions, a secret table reads a sum of lookups at public
positions, as a middle S-box of the cipher does. So each gives public keys if it is hard to break with `N ^ ρ` samples, where
the number `K` of lookups is large and `ρ ≥ K ^ ε`. The range of interest is `ρ` far below `K`. The README lists the attacks and
the weak components.
-/

set_option synthInstance.maxSize 4096 -- the types of keys are deeply nested
noncomputable section
namespace SecretSBoxes.OtherConstructions
open Complexity Filter
open Cipher (Column EntriesInvertible)

variable {r a K w : ℕ}

/-! ## The constructions -/

/-- A block has `a` branches of `K` words. -/
abbrev Block (a K w : ℕ) : Type := Fin a → Column K w

/-- A key has two layers of `K` S-boxes for each of `r` rounds. -/
abbrev Key (r K w : ℕ) : Type := Fin r → Fin 2 → Fin K → SBox w

/-- A key, written out. -/
def tables (S : Key r K w) : Fin r → Fin 2 → Fin K → Table w := fun round layer i => S round layer i

/-- Apply its own S-box to each word of a branch. -/
def subWords (S : Fin K → SBox w) (x : Column K w) : Column K w := fun i => S i (x i)

/-- A Feistel network with three rounds. A round function applies S-boxes, an invertible linear map, and S-boxes again. -/
def feistel (Λ : Fin 3 → (Column K w ≃+ Column K w)) (S : Key 3 K w) : Block 2 K w → Block 2 K w :=
  Fin.foldl 3 fun x round => ![x 1, x 0 + subWords (S round 1) (Λ round (subWords (S round 0) (x 1)))]

/-- A Feistel network of type 2, with four branches and five rounds. Each round has two functions, which apply S-boxes and then
an invertible linear map. -/
def fourBranchFeistel (Λ : Fin 5 → Fin 2 → (Column K w ≃+ Column K w)) (S : Key 5 K w) : Block 4 K w → Block 4 K w :=
  Fin.foldl 5 fun x round =>
    ![x 1 + Λ round 0 (subWords (S round 0) (x 0)), x 2, x 3 + Λ round 1 (subWords (S round 1) (x 2)), x 0]

/-- A MAC shaped like PMAC, with the tag `g (x₀ + S₁ x₁ + ⋯ + S_K x_K)`. Its tables need not be permutations. -/
def pmac (S : Fin K → Table w) (g : Table w) (x : Fin (K + 1) → Word w) : Word w := g (x 0 + ∑ i, S i (x i.succ))

/-! ## The assumptions -/

/-- For each circuit of size `Z` there is some key for which it finds an equivalent key from `M` samples less than half the
time. -/
def KeyIsHard (encrypt : Key r K w → Block a K w → Block a K w) (M Z : ℕ) : Prop :=
  ∀ A : (Fin M → Block a K w × Block a K w) → Fin r → Fin 2 → Fin K → Table w, HasCirc A Z →
    ∃ S, ((samples (encrypt S) M).pr fun data => ∃ S', tables S' = A data ∧ encrypt S' = encrypt S) < 1 / 2

/-- For each circuit of size `Z` there is some function in `C` whose whole codebook it computes from `M` samples less than half
the time. -/
def HardToLearn {X Y : Type} [Bits X] [Bits Y] [Finite X] [Nonempty X] (C : Set (X → Y)) (M Z : ℕ) : Prop :=
  ∀ A : (Fin M → X × Y) × X → Y, HasCirc A Z → ∃ f ∈ C, ((samples f M).pr fun data => ∀ x, A (data, x) = f x) < 1 / 2

/-! ## The theorems -/

/-- The network with two branches gives public keys if it is hard to find a key, for some public linear maps with invertible
entries. It is also enough that the network is hard to learn when these maps are secret. -/
def FeistelGivesPublicKeys : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ ρ ≥ (K : ℝ) ^ ε,
    let Admissible w (Λ : Fin 3 → (Column K w ≃+ Column K w)) := ∀ round, EntriesInvertible (Λ round)
    GivesPublicKeys (fun w M Z => ∃ Λ, Admissible w Λ ∧ KeyIsHard (feistel Λ) M Z) ρ ∧
    GivesPublicKeys (fun w => HardToLearn {f | ∃ Λ S, Admissible w Λ ∧ feistel Λ S = f}) ρ

/-- The network with four branches gives public keys if it is hard to find a key, for some public linear maps. -/
def FourBranchesGivePublicKeys : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ ρ ≥ (K : ℝ) ^ ε,
    GivesPublicKeys (fun w M Z => ∃ Λ, KeyIsHard (fourBranchFeistel (K := K) (w := w) Λ) M Z) ρ

/-- The MAC gives public keys if it is hard to learn. -/
def PmacGivesPublicKeys : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ ρ ≥ (K : ℝ) ^ ε,
    GivesPublicKeys (fun w => HardToLearn {pmac S g | (S : Fin K → Table w) (g : Table w)}) ρ

end SecretSBoxes.OtherConstructions
