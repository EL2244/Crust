import Shared.Cryptography.Definitions.Encodings
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.LinearAlgebra.Definitions.Growth

/-!
# The cipher and the deck

LPN, circuits, strong pseudorandom permutations and polynomial time are defined in the shared library. This file adds
substitution-permutation networks, and the function that shuffles and cuts a deck.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv Filter Matrix Shared

/-! ## Substitution-permutation networks (Definition 6.3) -/

/-- A block of `b` words with four bits each. Its length is `n = 4 b`, and addition is XOR. -/
abbrev Block (b : ℕ) : Type := Fin b × Fin 4 → F2

/-- A bit permutation of such a block. -/
abbrev Wiring (b : ℕ) : Type := Perm (Fin b × Fin 4)

/-- Pass every word through the S-box `S`. -/
def substitute {b : ℕ} (S : Perm (Str 4)) : Perm (Block b) where
  toFun v p := S (fun j => v (p.1, j)) p.2
  invFun v p := S.symm (fun j => v (p.1, j)) p.2
  left_inv v := by simp
  right_inv v := by simp

/-- Move the bit at each position `p` to the position `L p`, so that the block `v` becomes `v ∘ L.symm`. -/
def rewire {b : ℕ} (L : Wiring b) : Perm (Block b) := L.arrowCongr (.refl F2)

/-- The network `SPN_R[S; L]` under the round keys `k 0, …, k R`. Each round adds a key, substitutes and rewires, and
the last key is added at the end. (`f.trans g` is `f` followed by `g`.) -/
def spn {b : ℕ} (S : Perm (Str 4)) (L : Wiring b) : (R : ℕ) → (Fin (R + 1) → Block b) → Perm (Block b)
  | 0, k => Equiv.addRight (k 0)
  | R + 1, k => Equiv.addRight (k 0) |>.trans (substitute S) |>.trans (rewire L) |>.trans (spn S L R fun i => k i.succ)

/-- The S-box: a Toffoli gate and a spare wire. -/
def toffoli : Perm (Str 4) :=
  Function.Involutive.toPerm (fun x => ![x 0, x 1, x 2 + x 0 * x 1, x 3]) (by unfold Function.Involutive; decide)

/-- The `N`th bit permutation acts on `N ^ Θ(1)` bits, and a Turing machine that is given `N` in unary prints its table in
polynomial time. -/
structure Explicit {b : ℕ → ℕ} (L : ∀ N, Wiring (b N)) : Prop where
  long : ∀ N, N ≤ 4 * b N
  short : PolyBounded b
  polyTime : PolyTime L

/-- The number of rounds is polynomial, and at least the square of the block length. -/
def EnoughRounds (b R : ℕ → ℕ) : Prop := PolyBounded R ∧ ∀ᶠ N in atTop, (4 * b N) ^ 2 ≤ R N

/-! ## Rates of noise and levels of security -/

/-- The noise rate is at most `1 / (lg N) ^ C`. -/
def LowNoise (C : ℕ) (η : ℕ → ℝ) : Prop := ∀ᶠ N : ℕ in atTop, η N ≤ 1 / Real.logb 2 N ^ C

/-- For every `c`, attackers of size `2 ^ (lg N) ^ c` have advantage at most the inverse of their size. -/
def Quasipolynomially : Level := fun P => ∀ c : ℕ, AtSize (fun N => 2 ^ Nat.log 2 N ^ c) P

/-! ## Shuffling and cutting (Sections 2 and 7.1) -/

/-- A weak pseudorandom function (Definition 6.2): under a uniform key, `q` uniform inputs with their values look like
`q` uniform inputs with independent uniform values. -/
def WeaklyPseudorandom {K X Y : Type} [Finite K] [Nonempty K] [Bits X] [Finite X] [Nonempty X] [Bits Y] [Finite Y]
    [Nonempty Y] (F : K → X → Y) (q S : ℕ) (ε : ℝ) : Prop :=
  Pseudorandom ((law F).bind (examples q)) S ε

/-- Four wires give a position in a deck of sixteen cards. A shuffle is an even permutation of these positions. -/
abbrev Shuffle : Type := alternatingGroup (Str 4)

/-- An attacker sees the whole table of a shuffle. -/
instance : Bits Shuffle := bitsOfInjective (fun h : Shuffle => ⇑h.val) (DFunLike.coe_injective.comp Subtype.val_injective)

/-- The cut negates the first wire, so that the two halves of the deck change places. -/
def cut : Shuffle := ⟨Equiv.addRight ![1, 0, 0, 0], show Perm.sign _ = 1 by decide +kernel⟩

/-- The final order of the deck, as in equation (2.1). The key is `σ`, and the input is a list of pairs `(h, X)`. For each
pair in turn, the deck is shuffled by `h` and then cut if `⟨X, σ⟩ = 1`. (In Lean the last factor of a product acts first.) -/
def finalOrder (N m : ℕ) (σ : Str N) (input : Fin m → Shuffle × Str N) : Shuffle :=
  (List.ofFn fun j => (if (input j).2 ⬝ᵥ σ = 1 then cut else 1) * (input j).1).reverse.prod

/-- The product `h₁ τ(X₁ σ) ⋯ hₘ τ(Xₘ σ)` in any group `Γ`, as in equation (7.2). Several parities, indexed by `ρ`, now
choose a cut together. -/
def shuffleAndCut {Γ ρ : Type} [Group Γ] (τ : (ρ → F2) → Γ) (N m : ℕ) (σ : Str N)
    (input : Fin m → Γ × Matrix ρ (Fin N) F2) : Γ :=
  (List.ofFn fun j => (input j).1 * τ ((input j).2 *ᵥ σ)).prod

/-- The setting of Section 7: `Γ` is perfect, `τ` is a homomorphism, and the conjugates of its values generate `Γ`. -/
structure IsCut {Γ ρ : Type} [Group Γ] (τ : (ρ → F2) → Γ) : Prop where
  perfect : Group.IsPerfect Γ
  map_add : ∀ y z, τ (y + z) = τ y * τ z
  generates : Subgroup.normalClosure (Set.range τ) = ⊤

end SpnFromLpn
