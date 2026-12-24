import Shared.Cryptography.Definitions.Queries

/-!
# Key-alternating ciphers and their security

The cipher, the distinguishing game in the random permutation model, four key schedules, and chains. Distributions
(`Law`, `unif`, `law`) and algorithms that query an oracle (`QueryAlg`, `bothWays`) come from the shared library.
-/

noncomputable section
namespace OneKey
open Cryptography Equiv

/-! ## The cipher -/

/-- Strings of `n` bits. Their sum is the XOR. -/
abbrev Block (n : ℕ) := Fin n → ZMod 2

/-- The key-alternating cipher `x ↦ kᵣ + Pᵣ (⋯ P₂ (k₁ + P₁ (k₀ + x)) ⋯)`. (A product of permutations applies its right
factor first, and `Fin.init` drops the last member of a tuple.) -/
def keyAlternating {n : ℕ} : {r : ℕ} → (Fin (r + 1) → Block n) → (Fin r → Perm (Block n)) → Perm (Block n)
  | 0, k, _ => Equiv.addLeft (k 0)
  | r + 1, k, P => Equiv.addLeft (k (Fin.last (r + 1))) * P (Fin.last r) * keyAlternating (Fin.init k) (Fin.init P)

/-- The same cipher when all rounds share one permutation. (The family `P` has a single member, `P ()`.) -/
def onePermutation {n r : ℕ} (k : Fin (r + 1) → Block n) (P : Unit → Perm (Block n)) : Perm (Block n) :=
  keyAlternating k fun _ => P ()

/-! ## The game

A cipher is built from a key and from public permutations `P i` of a set `X`, one for each `i : ι`. -/

variable {ι X K : Type}

/-- A query names a permutation (`none` for the cipher, `some i` for `P i`), a direction and a value. -/
abbrev Query (ι X : Type) := Option ι × Bool × X

/-- The oracle that gives access to `E` and to every `P i`, in both directions. -/
def oracle (E : Perm X) (P : ι → Perm X) : Query ι X → X
  | (none, q) => bothWays E q
  | (some i, q) => bothWays (P i) q

/-- `D` makes at most `qe` queries to the cipher and at most `qp` to each public permutation. It chooses them adaptively,
in any order and in both directions, and its computation is free. -/
def IsDistinguisher [DecidableEq ι] (qe qp : ℕ) (D : QueryAlg (Query ι X) X Bool) : Prop :=
  D.CostsAtMost (fun q => if q.1 = none then 1 else 0) qe ∧
    ∀ i, D.CostsAtMost (fun q => if q.1 = some i then 1 else 0) qp

variable [Finite ι] [Finite X]

/-- In the real world the key and the uniform public permutations are independent, and `E` is the cipher. -/
def realWorld (key : Law K) (cipher : K → (ι → Perm X) → Perm X) : Law (Query ι X → X) := do
  let k ← key
  let P ← unif (ι → Perm X)
  return oracle (cipher k P) P

/-- In the ideal world `E` is one more independent uniform permutation. -/
def idealWorld : Law (Query ι X → X) := do
  let E ← unif (Perm X)
  let P ← unif (ι → Perm X)
  return oracle E P

/-- The best advantage in telling the two worlds apart with `qe` queries to the cipher and `qp` to each public
permutation. -/
def Adv [DecidableEq ι] (key : Law K) (cipher : K → (ι → Perm X) → Perm X) (qe qp : ℕ) : ℝ :=
  ⨆ D : {D // IsDistinguisher qe qp D}, D.val.advantage (realWorld key cipher) idealWorld

/-! ## Key schedules

A key schedule is given by the joint distribution of its round keys `k₀, …, kᵣ`. `law f` is the distribution of `f K` for a
uniform `K`. -/

/-- The round keys are independent and uniform. -/
def independentKeys (n r : ℕ) : Law (Fin (r + 1) → Block n) := unif _

/-- Every round uses the same key. -/
def repeatedKey (n r : ℕ) : Law (Fin (r + 1) → Block n) := law fun (K : Block n) _ => K

/-- Round `i` uses a fixed bijective function `γ i` of the key. -/
def bijectiveSchedule {n r : ℕ} (γ : Fin (r + 1) → Perm (Block n)) : Law (Fin (r + 1) → Block n) :=
  law fun (K : Block n) i => γ i K

/-- A string rotated by `i` bits. (`finRotate n` sends each position to the next, and the last to the first.) -/
def rotate {n : ℕ} (i : ℕ) (K : Block n) : Block n := K ∘ (finRotate n)^[i]

/-- Round `i` uses the key rotated by `i` bits. -/
def rotatedKey (n r : ℕ) : Law (Fin (r + 1) → Block n) := law fun (K : Block n) i => rotate i K

/-! ## Chains

Only the statements about chains and sum capture use these definitions. -/

/-- With the oracle `O`, the distinguisher learns the entry `u ↦ v` of the permutation `i`, by a forward query or by an
inverse query. -/
def Learns (D : QueryAlg (Query ι X) X Bool) (O : Query ι X → X) (i : Option ι) (u v : X) : Prop :=
  (i, true, u) ∈ D.asked O ∧ O (i, true, u) = v ∨ (i, false, v) ∈ D.asked O ∧ O (i, false, v) = u

open Classical in
/-- The chains for the repeated key `K`. A chain encrypts a plaintext `v 0`, whose ciphertext is known, by looking up one
known entry in each round. The outputs of those entries are `v 1, …, v r`. So a chain tests `K` without another query.
(Working backward from the ciphertext, or from both ends, only changes which link is tested. Those cases are symmetric.) -/
def chainsFor {n r : ℕ} (D : QueryAlg (Query (Fin r) (Block n)) (Block n) Bool) (O : Query (Fin r) (Block n) → Block n)
    (K : Block n) : Finset (Fin (r + 1) → Block n) :=
  {v | (∃ y, Learns D O none (v 0) y) ∧ ∀ i : Fin r, Learns D O (some i) (K + v i.castSucc) (v i.succ)}

end OneKey
