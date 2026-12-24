import BlockCiphers.Definitions.PseudorandomFunctions

/-! # Other hypotheses that can replace the hint problem

Hinting generators, security for key-dependent messages, and 3-SAT. No bound on depth is imposed. -/

namespace ThreeXors
open Classical

/-! ## Hinting generators -/

/-- The positions of m + 1 blocks of m bits. The block with the index `none` is y₀ in the paper. -/
abbrev Blocks (m : Nat) : Type := Option (Fin m) × Fin m

/-- What a distinguisher sees: p public coins, the block y₀, and two strings of m bits for each bit of the seed. -/
abbrev HintView (p m : Nat) : Type := Fin p ⊕ Fin m ⊕ Fin m × Fin 2 × Fin m

/-- G takes public coins w and a seed x to m + 1 blocks. The coins, the block y₀, and the table that has the i-th block
at position (i, x i) and uniform strings elsewhere are together S-indistinguishable from a uniform string. -/
def Hinting {p m : Nat} (G : Bits (Fin p ⊕ Fin m) → Bits (Blocks m)) (S : Nat) : Prop :=
  let table := tuples (tuples (bits m) 2) m
  Indistinguishable (κ := HintView p m)
    (pairs (bits p) (pairs (bits m) table)) (fun (w, x, z) => Sum.elim w (Sum.elim (fun j => G (Sum.elim w x) (none, j))
      fun (i, b, j) => if b = x i then G (Sum.elim w x) (some i, j) else z i b j))
    (pairs (bits p) (pairs (bits m) table)) (fun (w, y, z) => Sum.elim w (Sum.elim y fun (i, b, j) => z i b j)) S

/-- Some hinting generator of polynomial size is secure against size 2^((log m)^(a/b)) for all large m. -/
def HintingPRG (a b : Nat) : Prop :=
  ∃ (p : Nat → Nat) (G : (m : Nat) → Bits (Fin (p m) ⊕ Fin m) → Bits (Blocks m)) (c N : Nat),
    (∀ m, p m ≤ m ^ c + c ∧ HasCircuit (G m) (m ^ c + c)) ∧ ∀ m ≥ N, ∀ k, k ^ b ≤ m.log2 ^ a → Hinting (G m) (2 ^ k)

/-! ## Key-dependent messages -/

/-- A secret-key encryption scheme with keys of m bits, messages of m + 1 blocks and perfect correctness. -/
structure Cipher (m : Nat) : Type where
  (coins ctLen : Nat)
  enc : Bits (Fin m) → Bits (Blocks m) → Bits (Fin coins) → Bits (Fin ctLen)
  dec : Bits (Fin ctLen ⊕ Fin m) → Bits (Blocks m)
  correct : ∀ x μ r, dec (Sum.elim (enc x μ r) x) = μ

/-- One encryption of a message each of whose bits depends on one bit of the key is S-indistinguishable from an
encryption of zeros. -/
def Cipher.KDM {m : Nat} (E : Cipher m) (S : Nat) : Prop :=
  ∀ (i : Blocks m → Fin m) (f : Blocks m → Fin 2 → Fin 2),
    Indistinguishable (pairs (bits m) (bits E.coins)) (fun (x, r) => E.enc x (fun j => f j (x (i j))) r)
      (pairs (bits m) (bits E.coins)) (fun (x, r) => E.enc x (fun _ => 0) r) S

/-- Some scheme is one-time projection-KDM secure against size 2^((log m)^(a/b)) for all large m. Its ciphertexts and its
decryption circuit have polynomial size, and the size of encryption is not bounded. -/
def ProjectionKDM (a b : Nat) : Prop :=
  ∃ (E : (m : Nat) → Cipher m) (c N : Nat), (∀ m, (E m).ctLen ≤ m ^ c + c ∧ HasCircuit (E m).dec (m ^ c + c)) ∧
    ∀ m ≥ N, ∀ k, k ^ b ≤ m.log2 ^ a → (E m).KDM (2 ^ k)

/-! ## 3-SAT -/

/-- The literal (i, b) is true if x i = b. -/
abbrev Lit (v : Nat) : Type := Fin v × Fin 2

/-- Satisfiability of a 3-CNF formula on v variables, which is given by one bit for each triple of literals. -/
noncomputable def sat3 (v : Nat) (φ : Bits (Lit v × Lit v × Lit v)) (_ : Unit) : Fin 2 :=
  if ∃ x : Bits (Fin v), ∀ p q r, φ (p, q, r) = 1 → x p.1 = p.2 ∨ x q.1 = q.2 ∨ x r.1 = r.2 then 1 else 0

/-- For all large v, no circuit of size 2^(v^(a/b)) decides 3-SAT on v variables. -/
def ThreeSatHard (a b : Nat) : Prop := ∃ N, ∀ v ≥ N, ∀ k, k ^ b ≤ v ^ a → ¬HasCircuit (sat3 v) (2 ^ k)

end ThreeXors
