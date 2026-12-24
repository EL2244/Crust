import AESIndependence.Definitions.AESLike
import Shared.Cryptography.Definitions.Queries

/-!
# The three ciphers, and what is asked of them

A cipher with a random key is a random function on blocks, `E : Law (V → V)`. Two short files are shared with the paper
on AES (note 000113), whose numbering they follow, and are to be read with this one.

* `AESIndependence.Definitions.Independence` has pointwise closeness (`PointwiseClose`), bounds on the norm of the
  transition operator (`ShrinksBias`), and the cipher with independent round keys (`withRandomKeys`).
* `AESIndependence.Definitions.AESLike` has AES-like ciphers (`Cipher`), `IsMDS` and `Generation`.
-/

noncomputable section
namespace OptimalRounds
open Equiv Function Matrix AESIndependence Cryptography

/-! ## Weaker notions of closeness -/

section
variable {V : Type} [Fintype V]

/-- **Definition 7.1(b).** `E` has separation distance at most `ε` on `t`-tuples: every tuple of distinct outputs has at
least `1 - ε` times its ideal probability. -/
def SeparationAtMost (E : Law (V → V)) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : Fin t → V, Injective x → Injective y → (1 - ε) * sends (uniformPermutation V) x y ≤ sends E x y

/-- **Definition 7.1(c).** The outputs on any `t` distinct inputs are within statistical distance `ε` of those of a
uniform permutation. -/
def StatisticallyClose (E : Law (V → V)) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ x : Fin t → V, Injective x → Close ε (E.map (· ∘ x)) ((uniformPermutation V).map (· ∘ x))

/-- An attacker with unlimited time and `t` adaptive queries, each to the cipher (`true`) or to its inverse (`false`),
has advantage at most `ε` in telling it from a uniform permutation. -/
def ResistsQueries [Nonempty V] (E : Law (V → V)) (t : ℕ) (ε : ℝ) : Prop :=
  QueryIndist t ε (E.map fun e q => if q.1 then e q.2 else invFun e q.2) (idealPermutation V)

/-- `P` holds for all but a fraction `ε` of the choices. -/
def ForAllBut {Ω : Type} [Finite Ω] [Nonempty Ω] (ε : ℝ) (P : Ω → Prop) : Prop := (unif Ω).pr (¬P ·) ≤ ε

end

/-- A word of `b` bits. Addition is XOR. -/
abbrev Word (b : ℕ) := Fin b → ZMod 2

/-! ## The four-word cipher -/

/-- One round: add the product of two words to a third, and rotate. -/
def fourWordRound (F : Type) [Field F] : Perm (Fin 4 → F) where
  toFun x := ![x 1, x 2, x 3, x 0 + x 1 * x 2]
  invFun y := ![y 3 - y 0 * y 1, y 0, y 1, y 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

/-- The four-word cipher over the field `F`, with `r` rounds and `r + 1` independent uniform keys. -/
def fourWordCipher (F : Type) [Field F] [Fintype F] (r : ℕ) : Law ((Fin 4 → F) → Fin 4 → F) :=
  withRandomKeys (fun _ => fourWordRound F) r

/-! ## The structure of LowMC -/

/-- The number of the seven component functions `x ↦ ⟨w, π x⟩` of a 3-bit S-box that are affine. -/
def affineComponents (π : Word 3 → Word 3) : ℕ :=
  Finset.card {w : Word 3 | w ≠ 0 ∧ ∃ (w' : Word 3) (e : ZMod 2), ∀ x, w ⬝ᵥ π x = w' ⬝ᵥ x + e}

/-- The S-box of LowMC. -/
def lowMCSBox (x : Word 3) : Word 3 := ![x 0 + x 1 * x 2, x 0 + x 1 + x 0 * x 2, x 0 + x 1 + x 2 + x 0 * x 1]

/-- **Definition 10.1.** The fixed part of a LowMC-like cipher: `g` copies of a non-affine S-box on three bits, and an
identity part of `rest` bits. The layer is full if `rest = 0`. -/
structure LowMC where
  sbox : Perm (Word 3)
  g : ℕ
  rest : ℕ
  nonaffine : affineComponents sbox < 7
  g_pos : 0 < g

namespace LowMC

variable (L : LowMC)

/-- The number of bits. -/
def n : ℕ := 3 * L.g + L.rest

/-- The bit positions: three for each S-box, and those of the identity part. -/
abbrev Bit := Fin L.g × Fin 3 ⊕ Fin L.rest

abbrev Block := L.Bit → ZMod 2

/-- The S-box layer. -/
def sboxLayer (x : L.Block) : L.Block
  | .inl (box, j) => L.sbox (fun i => x (.inl (box, i))) j
  | .inr i => x (.inr i)

/-- The `r + 1` invertible matrices of the cipher with `r` rounds. -/
abbrev Matrices (r : ℕ) := Fin (r + 1) → GL L.Bit (ZMod 2)

/-- The cipher `A_r S ⋯ A₁ S A₀`, where `Aⱼ x = Mⱼ x + uⱼ`. -/
def encrypt : (r : ℕ) → L.Matrices r → (keys : Fin (r + 1) → L.Block) → L.Block → L.Block
  | 0, M, u, x => (M 0).val *ᵥ x + u 0
  | r + 1, M, u, x => (M (Fin.last _)).val *ᵥ L.sboxLayer (encrypt r (Fin.init M) (Fin.init u) x) + u (Fin.last _)

/-- The cipher whose key consists of the matrices and the round keys. -/
def withSecretMatrices (r : ℕ) : Law (L.Block → L.Block) := law (uncurry (L.encrypt r))

/-- The cipher with the public matrices `M` and independent uniform round keys. -/
def withMatrices {r : ℕ} (M : L.Matrices r) : Law (L.Block → L.Block) := law (L.encrypt r M)

/-- An affine key schedule from a master key of `K` bits: a matrix and a vector for each round key. -/
abbrev Schedule (r K : ℕ) := Fin (r + 1) → Matrix L.Bit (Fin K) (ZMod 2) × L.Block

/-- The cipher with the public matrices `M`, the public key schedule `G` and a uniform master key `z`. -/
def withSchedule {r K : ℕ} (M : L.Matrices r) (G : L.Schedule r K) : Law (L.Block → L.Block) :=
  law fun z : Word K => L.encrypt r M fun j => (G j).1 *ᵥ z + (G j).2

/-- **Definition 10.2.** `β` is 11/32, 7/16 or 5/8, as the S-box has no, one or three affine components. -/
def β : ℝ := (11 + 3 * affineComponents L.sbox) / 32

/-- The least value of `c₀` that Definition 10.2 admits. The quotient `rest / 2` is rounded down. -/
def c₀ : ℝ := if L.rest < 2 then 3.47 else 1 / (1 - 1 / 2 ^ (L.rest / 2))

/-- The bound on the norm of one round. -/
def τ : ℝ := L.c₀ ^ 2 * L.β ^ L.g + (19 * L.n + 430) * 2 ^ (-L.n / 2 : ℝ)

end LowMC

/-! ## The sparse cipher -/

/-- **Definition 11.1.** The AES-like cipher on `m` columns of `a` words, with the S-box `S` on every word, the matrix
`M c` on column `c` and the word permutation `ϖ`. It has `r` rounds and `r + 1` independent uniform keys. -/
def sparseCipher {m a b : ℕ} (S : Perm (Word b)) (M : Fin m → (Fin a → Word b) ≃+ (Fin a → Word b))
    (ϖ : Perm (Fin m × Fin a)) (r : ℕ) : Law ((Fin m → Fin a → Word b) → Fin m → Fin a → Word b) :=
  Cipher.rounds { sbox := fun _ _ => S, mix := M, shuffle := ϖ } r

end OptimalRounds
