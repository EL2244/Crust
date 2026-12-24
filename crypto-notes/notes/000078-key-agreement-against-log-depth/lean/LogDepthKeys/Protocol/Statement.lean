import LogDepthKeys.Definitions

/-!
# Guess or ask (Sections 3.1 and 3.2)

Alice knows a bit `a`. Bob has a formula for it, and no time to evaluate it. He takes a noisy copy of the bit instead,
which Eve cannot follow. This is a step of the proof, and need not be read to trust Theorem 1.1.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix

/-! ## Public keys made from formulas -/

/-- The square matrices that serve as public keys. -/
abbrev Key (N : ℕ) : Type := Matrix (Fin (N + 1)) (Fin (N + 1)) F2

variable {N : ℕ}

namespace Key

/-- `H` has ones on the subdiagonal and zeros below it, and its determinant is `b`. -/
structure HasValue (H : Key N) (b : F2) : Prop where
  shape : ∀ i j, j < i → H i j = if i.val = j.val + 1 then 1 else 0
  det : H.det = b

/-- Ones on the subdiagonal, and zeros elsewhere. -/
def M₀ (N : ℕ) : Key N := of fun i j => if i.val = j.val + 1 then 1 else 0

/-- The bit `c` in the upper right corner, and zeros elsewhere. Adding it to a key of the above shape adds `c` to the
determinant. -/
def corner (N : ℕ) (c : F2) : Key N := single 0 (Fin.last N) c

/-- Ones on the diagonal, and the coins `r` above it. -/
def R₁ (r : Fin (N + 1) × Fin (N + 1) → F2) : Key N := of fun i j => if i = j then 1 else if i < j then r (i, j) else 0

/-- Bob's secret key when he asks: the coins `r`, with the last one set to 1. It is the last column of `R₂`. -/
def secret (r : Str (N + 1)) : Str (N + 1) := Function.update r (Fin.last N) 1

/-- The identity matrix, with the coins `r` above the diagonal in the last column. -/
def R₂ (r : Str (N + 1)) : Key N := updateCol 1 (Fin.last N) (secret r)

end Key

/-- Bob's three moves. -/
inductive Move
  | guess (g : F2)
  | ask
  deriving DecidableEq, Fintype, Nonempty

namespace Exchange

/-! ## Encryption, after Degwekar, Vaikuntanathan and Vasudevan -/

/-- The coins with which Bob makes a public key: the free entries of `R₁` and of `R₂`. -/
abbrev KeyCoins (N : ℕ) : Type := (Fin (N + 1) × Fin (N + 1) → F2) × Str (N + 1)

def publicKey (H : Key N) (r : KeyCoins N) : Key N := Key.R₁ r.1 * H * Key.R₂ r.2

/-- A random combination `h` of the rows of the key, with the bit added to its last entry. -/
def encrypt (U : Key N) (h : Str (N + 1)) (a : F2) : Str (N + 1) := h ᵥ* U + Pi.single (Fin.last N) a

/-- A secret key is a vector that lies in the kernel and ends in 1. -/
def IsSecretKey (U : Key N) (k : Str (N + 1)) : Prop := U *ᵥ k = 0 ∧ k (Fin.last N) = 1

/-- The coins for a key, and those with which Alice encrypts under it. -/
abbrev Coins (N : ℕ) : Type := KeyCoins N × Str (N + 1)

/-- What Eve sees of an encryption: the public key, and the reply. -/
abbrev View (N : ℕ) : Type := Key N × Str (N + 1)

/-- A public key made from `H`, and an encryption of `a` under it. -/
def encryption (H : Key N) (a : F2) (r : Coins N) : View N := (publicKey H r.1, encrypt (publicKey H r.1) r.2 a)

open Classical in
/-- We grant that Eve decrypts everything that can be decrypted. -/
def eveReads (v : View N) : Option F2 := if h : ∃ k, IsSecretKey v.1 k then some (v.2 ⬝ᵥ h.choose) else none

/-! ## A noisy copy -/

/-- Let `H` be the matrix of Bob's formula. To guess, he lays out "my guess is right". To ask, he starts from `M₀`. -/
def layout (H : Key N) : Move → Key N
  | .guess g => H + Key.corner N (g + 1)
  | .ask => Key.M₀ N

/-- Bob sends the key for his move, and Alice encrypts `a` under whatever she receives. -/
def view (H : Key N) (a : F2) (move : Move) : Coins N → View N := encryption (layout H move) a

/-- Bob's copy of `a` is his guess or, if he asked, the decryption of the reply. -/
def copy (H : Key N) (a : F2) : Move → Coins N → F2
  | .guess g, _ => g
  | .ask, r => (view H a .ask r).2 ⬝ᵥ Key.secret r.1.2

/-- The joint distribution of Eve's view and the copy, for a uniform move. -/
def noisyCopy (H : Key N) (a : F2) : Law (View N × F2) :=
  (unif Move).bind fun move => law fun r => (view H a move r, copy H a move r)

/-- The table of Section 3.2, and what follows from it. All of this is exact, and holds against an unbounded Eve who
sees only this exchange. -/
structure FollowsTable (H : Key N) (a : F2) : Prop where
  guesses_right : ∀ r, copy H a (.guess a) r = a ∧ eveReads (view H a (.guess a) r) = none
  guesses_wrong : ∀ r, copy H a (.guess (a + 1)) r = a + 1 ∧ eveReads (view H a (.guess (a + 1)) r) = some a
  asks : ∀ r, copy H a .ask r = a ∧ eveReads (view H a .ask r) = some a
  /-- A right guess destroys the bit: what Eve sees depends neither on the bit nor on the formula. -/
  destroys : ∀ (H' : Key N) a', H'.HasValue a' → law (view H a (.guess a)) = law (view H' a' (.guess a'))
  /-- The last two rows look alike. -/
  look_alike : law (view H a (.guess (a + 1))) = law (view H a .ask)
  /-- The copy is right two times out of three. -/
  two_thirds : ((noisyCopy H a).pr fun (_, X) => X = a) = 2 / 3
  /-- Given that Eve reads the bit, the copy is a fair coin, independent of all that she sees. -/
  fair_coin : ((noisyCopy H a).cond fun (v, _) => eveReads v = some a) = (law (view H a .ask)).prod (unif F2)

end Exchange

/-- **Guess or ask.** A formula of depth `d` can be laid out as a matrix with `2 ^ d + 1` rows. Each entry is an input
bit or a constant, so nothing is evaluated. With this matrix, or any other whose value is Alice's bit, the exchange goes
as the table says. -/
def GuessOrAsk : Prop :=
  (∀ (ℓ d : ℕ) (f : Str ℓ → F2), HasCircuitOfDepth f d → ∃ H : Str ℓ → Key (2 ^ d),
    (∀ i j, (∃ l, ∀ x, H x i j = x l) ∨ ∃ c, ∀ x, H x i j = c) ∧ ∀ x, (H x).HasValue (f x)) ∧
  ∀ (N : ℕ) (H : Key N) (a : F2), H.HasValue a → Exchange.FollowsTable H a

end LogDepthKeys
