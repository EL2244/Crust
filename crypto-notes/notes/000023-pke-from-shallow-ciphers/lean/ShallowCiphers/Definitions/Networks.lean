import ShallowCiphers.Definitions

/-! # Substitution-permutation networks

The typical shallow cipher. As in AES, a round adds a round key, applies an S-box to each word, mixes the words within
columns, and permutes them. Nothing is required of the S-box, the mixing or the wiring. -/

namespace ShallowCiphers
open Complexity Cryptography Filter

/-- The bits of a state with N columns of a words of w bits. -/
abbrev Position (N a w : ℕ) : Type := (Fin N × Fin a) × Fin w

/-- The parts of a round. Each word may have its own S-box and each column its own mixing. In the end the word at the
place p is replaced by the one at `wiring p`. -/
structure Round (N a w : ℕ) where
  sbox : Fin N × Fin a → Str w → Str w
  mix : Fin N → (Fin a → Str w) → Fin a → Str w
  wiring : Fin N × Fin a → Fin N × Fin a

/-- A round without its key. -/
def Round.apply {N a w : ℕ} (R : Round N a w) (x : Position N a w → F2) : Position N a w → F2 :=
  let substituted (p : Fin N × Fin a) : Str w := R.sbox p fun t => x (p, t)
  let mixed (p : Fin N × Fin a) : Str w := R.mix p.1 (fun i => substituted (p.1, i)) p.2
  fun (p, t) => mixed (R.wiring p) t

/-- A network of r rounds, with a round key added before each of them and after the last. -/
def network {N a w : ℕ} : {r : ℕ} → (Fin r → Round N a w) → (Fin (r + 1) → Position N a w → F2) →
    (Position N a w → F2) → Position N a w → F2
  | 0, _, keys, x => x + keys 0
  | _ + 1, rounds, keys, x => network (Fin.tail rounds) (Fin.tail keys) ((rounds 0).apply (x + keys 0))

/-- Every large member of the family is a network of O(log n) rounds, with columns of a words of w bits. The two
bijections number the bits of the block and of the round keys. -/
def CipherFamily.IsNetwork (E : CipherFamily) (a w : ℕ) : Prop := ∃ c, ∀ᶠ n in atTop, n ∈ E.lengths →
  ∃ (N r : ℕ) (rounds : Fin r → Round N a w) (block : Position N a w ≃ Fin n)
    (key : Fin (r + 1) × Position N a w ≃ Fin (E.keyLength n)),
    r ≤ c * n.log2 ∧ ∀ k x, E.encrypt n k x ∘ block = network rounds (fun i p => k (key (i, p))) (x ∘ block)

end ShallowCiphers
