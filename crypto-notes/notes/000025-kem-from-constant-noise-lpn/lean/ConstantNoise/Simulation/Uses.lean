import ConstantNoise.Definitions.Game
import ConstantNoise.Background.Parameters

/-!
# The uses of the hash functions

This is the paper's table of hash inputs, as a type.
-/

noncomputable section
namespace ConstantNoise
open Parameters

/-- The input of one step of a chain: ξ, the numbers of the chain and of the step, and the previous link. -/
abbrev ChainInput : Type := Str 704 × Str 64 × Str 256

/-- A string ξ and the number of one of its chains. -/
abbrev Chain : Type := Str 704 × Fin 9

def ChainInput.chain (x : ChainInput) : Chain := (x.1, Fin.ofNat 9 (num x.2.1 / 2 ^ 32))

/-- The input that follows `count` steps of a chain, of which the last gave the block `last`. -/
def Chain.input (ch : Chain) (count : ℕ) (last : Str 1088) : ChainInput :=
  (ch.1, word (2 ^ 32 * ch.2 + (count + 1)), reread last)

inductive Use
  | row (seedA : Str 256) (i : Fin n)
  | set (seedx : Str 512) (j : Fin L)
  | secret (σ rnd : Str 256) (r : Fin 64)
  | coin (σ rnd : Str 256) (i : Fin 12463056)
  | chain (x : ChainInput)
  | message (h : Str 256) (z : Str 512)
  | seeds (sk : SecretKey)
  | key (pk : PublicKey)
  | band (σ : Str 256) (i : Fin 1040)
  | offset (σ : Str 256) (i : Fin 25816)
  | code (r₀ : Str 384) (g : Fin 6) (i : Fin 5267)

def Use.shake : Use → Shake
  | band .. | offset .. | code .. => .shake128
  | _ => .shake256

def Use.input : Use → List F2
  | row seedA i => toBits (seedA, word 0, word i)
  | set seedx j => toBits (seedx, word 10, word j)
  | secret σ rnd r => toBits (σ, rnd, word 3, word r)
  | coin σ rnd i => toBits (σ, rnd, word 5, word i)
  | chain x => toBits x
  | message h z => toBits (h, z, word 0)
  | seeds sk => toBits (sk, label, word k, word n, word w, word P, word 128, word 7718684)
  | key pk => toBits pk
  | band σ i => toBits (σ, word 8, word i)
  | offset σ i => toBits (σ, word 2, word i)
  | code r₀ g i => toBits (r₀, word (2 ^ 32 * g + i))

/-- The output of the hash function for the use `u`. -/
def Hash.output (H : Hash) (u : Use) : Tape := H u.shake u.input

/-- Its beginning, read as a value. -/
abbrev Hash.get {β : Type} [Format β] (H : Hash) (u : Use) : β := ofBits (H.output u)

/-! ## Enc, cut into two steps -/

/-- The hash blocks of an inner code. -/
abbrev CodeBlocks : Type := Fin 6 × Fin 5267 → Fin 42 → Str 32

/-- The hash block that holds the vector ℓ_(j,r), and its place in this block. -/
def codePlace (j : Fin L) (r : Fin 64) : (Fin 6 × Fin 5267) × Fin 42 :=
  ((j.divNat, Fin.ofNat 5267 ((64 * j.modNat.val + r.val) / 42)), Fin.ofNat 42 (64 * j.modNat.val + r.val))

def innerCodeOf (blocks : CodeBlocks) : InnerCode := fun j r => reread (blocks (codePlace j r).1 (codePlace j r).2)

/-- What step 2 of Enc derives by hashing. -/
abbrev Randomness : Type := InnerCode × Secrets × PublicString × Coins

def randomness (H : Hash) (r₀ : Str 384) (rnd : Str 256) : Randomness :=
  (innerCode H r₀, senderSecrets H (reread r₀) rnd, publicString H (reread r₀), senderCoins H (reread r₀) rnd)

/-- Step 3 of Enc. -/
def compressedBody (M : KeyMatrix) (m : Message) (ρ : Randomness) : Option Compressed :=
  compress ρ.2.2.1 ρ.2.2.2 (parities M ρ.2.1 + codeword ρ.1 m)

/-- The short strings of an encryption: (salt, τ, r₀, r₁, K). -/
abbrev Header : Type := Salt × Str 384 × Str 384 × Str 192 × SharedKey

namespace Header
variable (a : Header)

abbrev salt : Salt := a.1
abbrev τ : Str 384 := a.2.1
abbrev r₀ : Str 384 := a.2.2.1
abbrev r₁ : Str 192 := a.2.2.2.1
abbrev K : SharedKey := a.2.2.2.2
abbrev σ : Str 256 := reread a.r₀

/-- The ciphertext with the compressed string `y`, and its shared key. -/
def attach (y : Compressed) : Ciphertext × SharedKey := ((a.salt, a.τ, a.r₀, a.r₁, y), a.K)

end Header

/-- (r₀, K, rnd, r₁) -/
abbrev SlowParts : Type := Str 384 × SharedKey × Str 256 × Str 192

def headerOf (salt : Salt) (τ : Str 384) (s : SlowParts) : Header := (salt, τ, s.1, s.2.2.2, s.2.1)

/-- Five integers of four bytes, cut where `messageOf` reads them. -/
abbrev MessageBytes : Type := Fin 5 → Str 20 × Str 10 × Str 2

/-- If ξ is a message input, this gives back its h, its salt and its message. -/
def messageParts (ξ : Str 704) : Str 256 × Salt × Message :=
  let parts : Str 256 × Salt × MessageBytes := reread ξ
  (parts.1, parts.2.1, messageOf parts.2.2)

end ConstantNoise
