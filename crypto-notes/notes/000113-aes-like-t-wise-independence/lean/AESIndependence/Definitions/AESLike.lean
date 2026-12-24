import AESIndependence.Definitions.Independence

/-!
# Ciphers of the same design as AES

The state consists of `m` columns of `a` words each, and `x c i` is word `i` of column `c`. In the theorems the words
form a field with `2 ^ b` elements. So an invertible additive map (`≃+`) is an invertible linear map of the bits.
-/

noncomputable section
namespace AESIndependence
open Equiv Function

variable {W F ι : Type} [AddCommGroup W] [Field F] {m a : ℕ}

/-! ## The cipher -/

/-- **Definition 7.3.** The components of an AES-like cipher. -/
structure Cipher (W : Type) [AddCommGroup W] (m a : ℕ) where
  /-- The S-box at each position. -/
  sbox : Fin m → Fin a → Perm W
  /-- The MixColumns matrix of each column. -/
  mix : Fin m → (Fin a → W) ≃+ (Fin a → W)
  /-- The word permutation: the word at position `p` goes to position `shuffle p`. -/
  shuffle : Perm (Fin m × Fin a)

/-- The layer that applies `g i` to part `i` of the state, for every `i`. -/
def layer {W : Type} (g : ι → Perm W) : Perm (ι → W) := Equiv.piCongrRight g

/-- The layer that moves the word at position `p` to position `σ p`. -/
def moveWords {W : Type} (σ : Perm (Fin m × Fin a)) : Perm (Fin m → Fin a → W) where
  toFun x := curry (uncurry x ∘ σ.symm)
  invFun x := curry (uncurry x ∘ σ)
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- One round without its key: the S-boxes, then MixColumns, then the word permutation. -/
def Cipher.round (C : Cipher W m a) : Perm (Fin m → Fin a → W) :=
  moveWords C.shuffle * layer (fun c => (C.mix c).toEquiv) * layer fun c => layer (C.sbox c)

/-- The cipher `E_r`, with `r` rounds and `r + 1` independent uniform keys. -/
def Cipher.rounds [Fintype W] (C : Cipher W m a) (r : ℕ) : Law ((Fin m → Fin a → W) → Fin m → Fin a → W) :=
  withRandomKeys (fun _ => C.round) r

/-! ## Conditions on the linear layer -/

/-- **(Invertible-blocks).** For some `j`, all blocks in row `j` of `M` and in column `j` of its inverse are
invertible. -/
def InvertibleBlocks (M : (Fin a → W) ≃+ (Fin a → W)) : Prop :=
  ∃ j, ∀ i, (Bijective fun w => M (Pi.single i w) j) ∧ Bijective fun w => M.symm (Pi.single j w) i

/-- **MDS.** Every square block submatrix of `M`, with rows `I` and columns `J`, has a trivial kernel. -/
def IsMDS (M : (Fin a → W) ≃+ (Fin a → W)) : Prop :=
  ∀ I J : Finset (Fin a), I.card = J.card → ∀ v, (∀ j ∉ J, v j = 0) → (∀ i ∈ I, M v i = 0) → v = 0

/-- `M` is linear over the field of the words, and not only over the bits. -/
def IsFieldLinear (M : (Fin a → F) ≃+ (Fin a → F)) : Prop := ∀ (c : F) v, M (c • v) = c • M v

/-- **(Connected).** One can go from any position to any other by steps inside input columns and inside output columns.
The output columns are the images of the input columns under the word permutation `σ`. -/
def Connected (σ : Perm (Fin m × Fin a)) : Prop :=
  ∀ p q, Relation.ReflTransGen (fun p q => p.1 = q.1 ∨ (σ.symm p).1 = (σ.symm q).1) p q

/-! ## Conditions on the S-box -/

/-- `S` is inversion in the field, with `0⁻¹ = 0`, followed by an invertible affine map of the bits. -/
def IsInversionThenAffine (S : Perm F) : Prop := ∃ (A : F ≃+ F) (c : F), ∀ x, S x = A x⁻¹ + c

/-- `S` is affine equivalent to inversion: there may be affine maps of the bits on both sides. -/
def IsEquivalentToInversion (S : Perm F) : Prop := ∃ (A B : F ≃+ F) (c d : F), ∀ x, S x = A (B x + d)⁻¹ + c

variable [Fintype W] [DecidableEq W]

/-- **(Generation).** The key additions before and after `S` generate the even permutations of a word. -/
def Generation (S : Perm W) : Prop :=
  Subgroup.closure (Set.range addKey ∪ Set.range fun u => S⁻¹ * addKey u * S) = alternatingGroup W

/-- One step of the random walk that the keys around `S` perform. -/
def keyStep (S : Perm W) : Law (Perm W) :=
  law fun ((u, v, w) : W × W × W) => addKey u * (S⁻¹ * addKey v * S) * addKey w

/-- **Definition 7.4.** The spectral gap of that walk on the even permutations of a word. As for any reversible walk, it
is the largest `γ` such that `γ` times the variance of a function is at most half its mean squared change in one
step. -/
def spectralGap (S : Perm W) : ℝ :=
  sSup {γ | ∀ f : Perm W → ℝ, γ * (unif (alternatingGroup W)).variance (fun g => f g) ≤
    (unif (alternatingGroup W)).ex fun g => (keyStep S).ex fun h => (f (h * g) - f g) ^ 2 / 2}

end AESIndependence
