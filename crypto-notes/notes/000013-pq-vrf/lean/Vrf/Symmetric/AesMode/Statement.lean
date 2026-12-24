import Vrf.Core.Statement
/-! # The AES-mode function for an ideal cipher (designs/d-symmetric/proofs.md, section 4)

The value is E_a(k + b) + k, where (a, b) = H(pk, x). The public key is a seed with two such values under a second cipher,
at points that the seed fixes. Both ciphers are ideal, and H is a random oracle. Queries are classical. -/
noncomputable section
namespace Vrf.Symmetric.AesMode
open Classical Common Quantum Vrf.Core

/-- Blocks X with x + x = 0, which are also the secret keys. A holds the hashed cipher keys of values and A' those of the
public key. base is the hash of a seed, here any function. -/
structure Setting where
  (X A A' Seed In : Type) [blocks : Fintype X] [group : AddCommGroup X] [long : Fintype A] [some : Nonempty A]
  [short : Fintype A'] [seeds : Fintype Seed] [seed : Nonempty Seed] (xor : ∀ x : X, x + x = 0) (base : Seed → Bool → A' × X)
attribute [instance] Setting.blocks Setting.group Setting.long Setting.some Setting.short Setting.seeds Setting.seed
namespace Setting
variable (C : Setting)

abbrev PK := C.Seed × C.X × C.X
/-- The two ciphers in both directions, and the hash H(pk, x). -/
abbrev Call := ((C.A ⊕ C.A') × Bool × C.X) ⊕ C.PK × C.In
abbrev Ans : C.Call → Type := Two (fun _ => C.X) fun _ => C.A × C.X
def world : Env C.Call C.Ans := beside (idealCipher (C.A ⊕ C.A') C.X) (.random fun _ => unif (C.A × C.X))
/-- E_a(k + b) + k. -/
def mode (k : C.X) (a : C.A ⊕ C.A') (b : C.X) : Prog C.Call C.Ans C.X := (· + k) <$> call (R := C.Ans) (.inl (a, true, b + k))
def pair (k : C.X) (s : C.Seed) : Prog C.Call C.Ans (C.X × C.X) := do
  pure (← C.mode k (.inr (C.base s false).1) (C.base s false).2, ← C.mode k (.inr (C.base s true).1) (C.base s true).2)
def value (k : C.X) (pk : C.PK) (x : C.In) : Prog C.Call C.Ans C.X := do
  let e ← call (R := C.Ans) (.inr (pk, x)); C.mode k (.inl e.1) e.2
/-- One owner, who shows the public key and gives the value at each requested input. -/
@[reducible] def values : System C.Call C.Ans where
  Pub := C.PK
  σ := C.X
  Entry := C.In
  Out := C.X
  Act := Empty
  Ans _ := Unit
  start := do let k ← sample (unif C.X); let s ← sample (unif C.Seed); pure ((s, ← C.pair k s), k)
  output pk x k := Option.some <$> C.value k pk x
  act _ a := a.elim
  done _ _ := true
  opens _ _ := False
/-- The attacker sends guesses at values, which get no answer. -/
abbrev Sys := C.values.guessing
/-- **The listing game.** The last word lists the key, or a guess was the value of an input that had not been requested. -/
def lists : C.Sys.Goal (List C.X) := fun w s => (s.2.1 ∈ w ∨ ·) <$> C.values.foretells () s
/-- Marks on the attacker's calls: ciphers, hashes, requests for values and guesses. -/
def ciphers : C.Call ⊕ C.Sys.Ask → Bool | .inl (.inl _) => true | _ => false
def hashes : C.Call ⊕ C.Sys.Ask → Bool | .inl (.inr _) => true | _ => false
def requests : C.Call ⊕ C.Sys.Ask → Bool | .inr (.output _) => true | _ => false
def guesses : C.Call ⊕ C.Sys.Ask → Bool | .inr (.act _) => true | _ => false
/-- At most u calls of the ciphers, h hashes, n requests, g guesses at values and m listed keys. -/
structure Budget (A : C.Sys.Player (List C.X)) (u h n g m : ℕ) : Prop where
  (cipher : ∀ pk, Law.Calls C.ciphers (A pk) u) (hash : ∀ pk, Law.Calls C.hashes (A pk) h)
  (ask : ∀ pk, Law.Calls C.requests (A pk) n) (guess : ∀ pk, Law.Calls C.guesses (A pk) g)
  (list : ∀ pk, Leaves (·.length ≤ m) (A pk))
end Setting

/-- **Prediction** with free parameters. A call of a cipher tests two keys unless three hashed inputs share a cipher key, and
it rules out up to four. The last term is for two inputs with one hash value. -/
def Listing : Prop := ∀ (C : Setting) (A : C.Sys.Player (List C.X)) u h n g m, C.Budget A u h n g m →
  4 * u + 2 < Fintype.card C.X → let N : ℝ := Fintype.card C.X; let M : ℝ := Fintype.card C.A
  C.Sys.chance C.world C.lists A ≤
    (2 * u + g + m) / (N - (4 * u + 2)) + (h + n + g) ^ 3 / (6 * M ^ 2) + (h + n + g) ^ 2 / (M * N)
/-- **Prediction** for blocks of 128 bits and hashed keys of 192 bits, where q counts all calls, requests and guesses. -/
def Listing192 : Prop := ∀ (C : Setting) (A : C.Sys.Player (List C.X)) u h n g m (q : ℕ), C.Budget A u h n g m →
  Fintype.card C.X = 2 ^ 128 → Fintype.card C.A = 2 ^ 192 → u + h + n + g + m ≤ q → q ≤ 2 ^ 120 →
  C.Sys.chance C.world C.lists A ≤ 2.04 * q / 2 ^ 128 + q ^ 3 / 2 ^ 386
end Vrf.Symmetric.AesMode
