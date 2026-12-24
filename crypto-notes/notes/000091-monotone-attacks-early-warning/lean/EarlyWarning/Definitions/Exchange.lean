import EarlyWarning.Definitions.Decoding
import EarlyWarning.Definitions.Programs

/-!
# The key exchange (Section 8.1), and attacks on it (Section 9)
-/

noncomputable section
namespace EarlyWarning
open Matrix

/-- The number of error vectors of each party. -/
irreducible_def J : ℕ := 15

/-- The size of the field of the Reed–Solomon code. -/
irreducible_def M : ℕ := 757

/-- Its dimension. -/
irreducible_def K : ℕ := 16

instance : Fact M.Prime := ⟨by rw [M_def]; norm_num⟩
instance : NeZero M := ⟨by rw [M_def]; norm_num⟩

/-! ## Messages and hash functions -/

/-- Strings of 256, 512 and 256 bits, in words of 16 bits. -/
abbrev Seed := Fin 16 → Fin (2 ^ 16)
abbrev Tag := Fin 32 → Fin (2 ^ 16)
abbrev Key := Fin 16 → Fin (2 ^ 16)

/-- The secret `P` is a polynomial over `𝔽_M` of degree less than `K`, given by its coefficients. -/
abbrev Secret := Fin K → ZMod M

/-- One vector of length `k` for each `i < J`. -/
abbrev Vectors := Fin J → Fin k → 𝔽

/-- One element of the field for each pair `(i, j)`. -/
abbrev Entries := Fin J → Fin J → 𝔽

/-- `pk = (seed, b)`. -/
abbrev PublicKey := Seed × Vectors

/-- `ct₀ = (c, y)`. -/
abbrev Body := Vectors × Entries

abbrev Ciphertext := Body × Tag

inductive HashName | G | F

/-- `G` gives a matrix entry by entry, and `F` gives a tag and a key. -/
def hashes : Interface where
  Name := HashName
  Query | .G => Seed × Fin k × Fin k | .F => PublicKey × Body × Secret
  Answer | .G => 𝔽 | .F => Tag × Key
  queryWords | .G | .F => inferInstance
  answerWords | .G | .F => inferInstance

/-- A pair of functions `G` and `F`. The random oracles are `unif Hashes`. -/
abbrev Hashes := (Seed × Fin k × Fin k → 𝔽) × (PublicKey × Body × Secret → Tag × Key)

def Hashes.G (O : Hashes) (seed : Seed) : Matrix (Fin k) (Fin k) 𝔽 := of fun i j => O.1 (seed, i, j)

def Hashes.F (O : Hashes) : PublicKey × Body × Secret → Tag × Key := O.2

/-- The randomized algorithm `A`, which has access to `G` and `F`, has running time `T`. A query to `G` is charged 62 steps. A query
to `F` contains both messages, and is charged about `2 ^ 21.5`. -/
def RunsWithHashes {α β : Type} [Words α] [Words β] (ops : Set (ℕ → ℕ → ℕ)) (A : Hashes → α → Law β) (T : ℝ) : Prop :=
  RunsWithOracles ops hashes (fun O => A (O HashName.G, O HashName.F)) T

/-! ## The key-encapsulation mechanism (Figure 3)

The algorithms are written as functions of their coins. An error vector `e i` is the pair `(sᵢ, sᵢ')`, and `f j` is `(wⱼ, wⱼ')`. -/

/-- The values `P(i J + j)`, as elements of the large field. -/
def encode (P : Secret) : Entries := fun i j => (((Polynomial.ofFn K P).eval ((i * J + j : ℕ) : ZMod M)).val : 𝔽)

/-- The public key and the secret key. -/
def keyGen (O : Hashes) (seed : Seed) (e : Fin J → ErrorVector) : PublicKey × Vectors :=
  ((seed, fun i => O.G seed *ᵥ (e i ∘ .inl) + e i ∘ .inr), fun i => e i ∘ .inl)

/-- The ciphertext and the sender's key. -/
def encapsulate (O : Hashes) (pk : PublicKey) (P : Secret) (f : Fin J → ErrorVector) : Ciphertext × Key :=
  let c : Vectors := fun j => (O.G pk.1)ᵀ *ᵥ (f j ∘ .inl) + f j ∘ .inr
  let y : Entries := fun i j => (f j ∘ .inl) ⬝ᵥ pk.2 i + encode P i j
  let hash := O.F (pk, (c, y), P)
  (((c, y), hash.1), hash.2)

/-- Erase the entries of `z` outside `{0, …, M - 1}`, and let `N` remain. Then `P` differs from at most `(N - K) / 2` of them. -/
def Fits (P : Secret) (z : Entries) : Prop :=
  let kept : Finset (Fin J × Fin J) := {x | (z x.1 x.2).val < M}
  2 * {x ∈ kept | encode P x.1 x.2 ≠ z x.1 x.2}.card + K ≤ kept.card

open Classical in
/-- The polynomial `P'` that the recipient finds with the secret key `s`. At most one polynomial fits. -/
def recover (s : Vectors) (body : Body) : Option Secret :=
  if h : ∃ P, Fits P fun i j => body.2 i j - s i ⬝ᵥ body.1 j then some h.choose else none

/-- The recipient's key, if there is one. -/
def decapsulate (O : Hashes) (pk : PublicKey) (s : Vectors) (ct : Ciphertext) : Option Key :=
  (recover s ct.1).bind fun P => if (O.F (pk, ct.1, P)).1 = ct.2 then some (O.F (pk, ct.1, P)).2 else none

/-! ## The exchange -/

/-- What happens in one attempt. -/
structure Attempt where
  pk : PublicKey
  ct : Ciphertext
  secret : Secret
  recovered : Option Secret
  senderKey : Key
  recipientKey : Option Key

/-- The bit with which the recipient reports that decapsulation returned a key. -/
def Attempt.succeeded (a : Attempt) : Bool := a.recipientKey.isSome

/-- One attempt, with fresh randomness. -/
def attempt (O : Hashes) : Law Attempt := do
  let seed ← unif Seed
  let e ← (χ t).iid (Fin J)
  let P ← unif Secret
  let f ← (χ t).iid (Fin J)
  let (pk, s) := keyGen O seed e
  let (ct, key) := encapsulate O pk P f
  return ⟨pk, ct, P, recover s ct.1, key, decapsulate O pk s ct⟩

/-- The parties make attempts until one succeeds, and give up after `m` of them. -/
def attempts (O : Hashes) : (m : ℕ) → Law (List Attempt)
  | 0 => return []
  | m + 1 => do
    let a ← attempt O
    if a.succeeded then return [a] else return a :: (← attempts O m)

/-- The attempts of one exchange. -/
def exchange (O : Hashes) : Law (List Attempt) := attempts O 100

/-! ## Eavesdroppers -/

/-- An eavesdropper sees the three messages of each attempt, and a key. Attempts that were not made, and the key if all fail, are zero. -/
abbrev View := (Fin 100 → PublicKey × Ciphertext × Bool) × Key

/-- The view of an exchange, where `key` says which key is shown for the successful attempt. -/
def view (run : List Attempt) (key : Attempt → Key) : View :=
  (fun i => (run.map fun a => (a.pk, a.ct, a.succeeded)).getD i (0, 0, false), (run.find? (·.succeeded)).elim 0 key)

/-- The eavesdropper's output when she is shown the sender's key, or else a uniform one. -/
def eavesdrop (A : Hashes → View → Law Bool) (real : Bool) : Law Bool := do
  let O ← unif Hashes
  let run ← exchange O
  let other ← unif Key
  A O (view run fun a => if real then a.senderKey else other)

/-- `Adv(A)`. -/
def advantage (A : Hashes → View → Law Bool) : ℝ := |(eavesdrop A true).pr (· = true) - (eavesdrop A false).pr (· = true)|

/-! ## Message recovery (Section 9.4) -/

/-- A message-recovery attack, as a test sees it, is a function of the oracles, the messages of one attempt and its coins. -/
abbrev RecoveryAttack (Coins : Type) := Hashes × (PublicKey × Ciphertext) × Coins → Secret

/-- The problem of finding `P` in `KEM_v`. Each of the `v` elements of a list holds one error for each of the `2 J` error vectors. -/
def messageRecovery {Coins : Type} (coins : Law Coins) :
    Problem (Fin J ⊕ Fin J → Error) (Hashes × Seed × Secret × Coins) (Hashes × (PublicKey × Ciphertext) × Coins) Secret where
  setup := (unif Hashes).prod ((unif Seed).prod ((unif Secret).prod coins))
  input := fun (O, seed, P, c) x =>
    let vectors i := errorVector (x.map (· i))
    let pk := (keyGen O seed (vectors ∘ .inl)).1
    (O, (pk, (encapsulate O pk P (vectors ∘ .inr)).1), c)
  solution := fun (_, _, P, _) _ => P

end EarlyWarning
