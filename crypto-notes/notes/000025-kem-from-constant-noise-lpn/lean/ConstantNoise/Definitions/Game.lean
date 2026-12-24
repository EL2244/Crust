import ConstantNoise.Definitions.Machine
import ConstantNoise.Definitions.Scheme

/-! # The chosen-ciphertext game -/

noncomputable section
namespace ConstantNoise

instance : Fintype Shake := ⟨{.shake128, .shake256}, fun f => by cases f <;> simp⟩

/-- **The random oracles.** All output bits are independent and uniform. So that the probability space is finite, the
inputs and outputs are cut off at a length `B`. The theorems hold for all large `B`. -/
def randomOracle (B : ℕ) : Law Hash :=
  law fun (table : Shake → (l : Fin B) → Str l → Str B) f x =>
    if h : x.length < B then tape (table f ⟨x.length, h⟩ x.get) else 0

inductive Query
  /-- Hash block `j ≥ 1` of the function `f` on the input `x`. -/
  | hash (f : Shake) (x : List F2) (j : ℕ)
  /-- The decapsulation of `ct` under the key `ν`. -/
  | decaps (ν : ℕ) (ct : Ciphertext)
  /-- Challenge number `t` for the key `ν`. -/
  | challenge (ν t : ℕ)

/-- The names of the attacker's oracles. For a hash query, the input has `l` bits and j has `d + 1` binary digits. -/
inductive QueryName
  | hash (f : Shake) (l d : ℕ)
  | decaps
  | challenge

/-- **The cost of hashing.** A hash block costs as much as the Keccak permutation, unless the query is very long.
Decapsulation queries and challenges are free. -/
def gameOracles : QueryName → Oracle Query
  | .hash f l d =>
    { query := fun s => .hash f (List.ofFn (s.take l)) (2 ^ d + num ((s.drop l).take d))
      answerLength := f.blockLength, cost := max 153600 (4 * (l + d + 1)) }
  | .decaps =>
    { query := fun s => .decaps (num (s.take 64)) (ofBits (s.drop 64))
      answerLength := 1 + bitLength SharedKey, cost := 0 }
  | .challenge =>
    { query := fun s => .challenge (num (s.take 64)) (num ((s.drop 64).take 64))
      answerLength := 1 + bitLength (Ciphertext × SharedKey), cost := 0 }

/-- An attacker receives `U` public keys. Its guess is the first bit of its output. -/
abbrev Attacker (U : ℕ) : Type := (Fin U → PublicKey) → Strategy Query

/-- The attacker is a program of cost `T`, with any amount of memory. It makes at most `qD` decapsulation queries and
asks for at most `N` challenges. -/
structure Attacker.Within {U : ℕ} (A : Attacker U) (T qD N : ℕ) : Prop where
  program : ∃ memory, HasProgram gameOracles A T memory
  decaps : ∀ pk, (A pk).AsksAtMost (fun q => ∃ ν ct, q = .decaps ν ct) qD
  challenges : ∀ pk, (A pk).AsksAtMost (fun q => ∃ ν t, q = .challenge ν t) N

/-- A value is handed over after a bit 1. A rejection or an error symbol is all zeros. -/
def flagged {α : Type} [Format α] : Option α → Tape
  | some a => tape ((1 : F2), a)
  | none => 0

variable {U c : ℕ}

open Classical in
/-- The answer to a query. A challenge ciphertext that the attacker has received for a key is not decapsulated under
that key. -/
def answer (H : Hash) (decaps : Fin U → Ciphertext → Option SharedKey)
    (challenges : Fin U → Fin c → Option (Ciphertext × SharedKey)) (earlier : List Query) : Query → Tape
  | .hash f x j => tape (((H f x).drop ((j - 1) * f.blockLength)).take f.blockLength)
  | .challenge ν t => if h : ν < U ∧ t < c then flagged (challenges ⟨ν, h.1⟩ ⟨t, h.2⟩) else 0
  | .decaps ν ct =>
    if h : ν < U then
      if ∃ (t : Fin c) (K : SharedKey), .challenge ν t ∈ earlier ∧ challenges ⟨ν, h⟩ t = some (ct, K) then 0
      else flagged (decaps ⟨ν, h⟩ ct)
    else 0

variable (decaps : Hash → SecretKey → Ciphertext → Option SharedKey)

/-- The attacker's guess in the real or the random game, with `U` keys and `c` challenges for each of them. -/
def game (A : Attacker U) (c : ℕ) (real : Bool) (H : Hash) : Law F2 :=
  (unif (Fin U → SecretKey)).bind fun sk =>
  (unif (Fin U → Fin c → Str 512)).bind fun z =>
  (unif (Fin U → Fin c → SharedKey)).bind fun random =>
    let pk ν := publicKey H (sk ν)
    let challenges ν t := (encaps H (pk ν) (z ν t)).map fun (ct, K) => (ct, if real then K else random ν t)
    ((A pk).run (fun earlier q => .pure (answer H (fun ν => decaps H (sk ν)) challenges earlier q)) []).map (· 0)

def advantage (A : Attacker U) (c : ℕ) (oracle : Law Hash) : ℝ :=
  |(oracle.bind (game decaps A c true)).pr (· = 1) - (oracle.bind (game decaps A c false)).pr (· = 1)|

/-- The probability that an honest exchange does not end with the same key on both sides. -/
def exchangeError (oracle : Law Hash) : ℝ :=
  oracle.ex fun H => (unif SecretKey).ex fun sk => (unif (Str 512)).pr fun z =>
    ¬ ∃ ct K, encaps H (publicKey H sk) z = some (ct, K) ∧ decaps H sk ct = some K

end ConstantNoise
