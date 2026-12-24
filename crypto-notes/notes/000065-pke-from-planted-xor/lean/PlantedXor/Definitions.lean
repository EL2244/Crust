import Shared.Complexity.Definitions.Oracle
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Planted XOR, the encryption scheme, and MinRank

Circuits, Turing machines, probability and the security of encryption are those of the shared library. This file adds
what is particular to the paper. The side `λ` of the paper's matrices is called `n`, since `λ` is a keyword.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Matrix

/-! ## The problem (Section 9)

`fixedWeight M t` is a uniform vector with exactly `t` ones among `M` positions, for `t ≤ M`. -/

/-- An instance is a table `H`, whose columns are `M` strings of `L` bits, and one more string `y`. -/
abbrev Instance (L M : ℕ) : Type := Matrix (Fin L) (Fin M) F2 × Str L

/-- A uniform table `H` and the XOR `y = H z` of a uniform set of `t` of its strings, together with the solution `z`. -/
def withSolution (L M t : ℕ) : Law (Instance L M × Str M) := syndromeDecoding L (fixedWeight M t)

/-- The planted instance `(H, H z)` alone. -/
def planted (L M t : ℕ) : Law (Instance L M) := (withSolution L M t).map Prod.fst

/-- The homogeneous variant: a table that is uniform, except that a secret set of `t` strings sums to zero. -/
def zeroSum (L M t : ℕ) : Law (Matrix (Fin L) (Fin M) F2) :=
  (fixedWeight M t).bind fun z => (unif _).cond fun H => H *ᵥ z = 0

/-- No circuit of size `S` finds the `t` summands with probability above `ε`. -/
def SearchHard (L M t S : ℕ) (ε : ℝ) : Prop := Unpredictable (withSolution L M t) S ε

/-- No circuit of size `S` tells a planted instance from a uniform one with advantage above `ε` (Definition 9.1). -/
def DecisionHard (L M t S : ℕ) (ε : ℝ) : Prop := Pseudorandom (planted L M t) S ε

/-- The number `M` of strings that goes with the length `L = 2 ^ w`. It satisfies `M ^ δ / 2 < L ≤ M ^ δ`. -/
def tableSize (δ : ℝ) (w : ℕ) : ℕ := 2 ^ ⌈w / δ⌉₊

/-- At all large lengths, the decision problem is hard for circuits of size `M ^ j` with some number `t ≤ M ^ α` of
summands. -/
def AssumptionAt (δ α : ℝ) (j : ℕ) : Prop :=
  ∀ᶠ w in atTop, let M := tableSize δ w
    ∃ t : ℕ, t ≤ (M : ℝ) ^ α ∧ DecisionHard (2 ^ w) M t (M ^ j) (1 / (M : ℝ) ^ j)

/-- **Assumption 9.2.** This holds for each polynomial bound on the attacker. -/
def Assumption (δ α : ℝ) : Prop := ∀ j : ℕ, AssumptionAt δ α j

/-- **The hypothesis of Corollary 10.5,** for attackers without advice. The number of summands is computable in time
polynomial in `2 ^ w`. An attacker is allowed time polynomial in the length of its input, and hence in `M`. -/
def UniformAssumption (δ α : ℝ) : Prop :=
  let M := tableSize δ
  ∃ t : ℕ → ℕ, PolyTimeIn (2 ^ ·) t ∧ (∀ᶠ w in atTop, t w ≤ (M w : ℝ) ^ α) ∧
    ∀ A : ∀ w, Instance (2 ^ w) (M w) → Law F2, PPT A →
      ∀ j : ℕ, ∀ᶠ w in atTop, advantage (A w) (planted (2 ^ w) (M w) (t w)) (unif _) ≤ 1 / (M w : ℝ) ^ j

/-! ## The scheme (Section 2) -/

/-- Matrices of bits with `n` rows and `n` columns. -/
abbrev Square (n : ℕ) : Type := Matrix (Fin n) (Fin n) F2

/-- A noise matrix is the product of a uniform `n × r` matrix and a uniform `r × n` matrix. -/
def noise (n r : ℕ) : Law (Square n) :=
  law fun AB : Matrix (Fin n) (Fin r) F2 × Matrix (Fin r) (Fin n) F2 => AB.1 * AB.2

/-- The sum of the rows of the array `T` that `z` selects, with independent noise added to each of its `m` entries. -/
def noisySum {n J m : ℕ} (r : ℕ) (T : Fin J → Fin m → Square n) (z : Str J) : Law (Fin m → Square n) :=
  ((noise n r).iid (Fin m)).map fun E j => ∑ i, z i • T i j + E j

/-- A uniform array with `J` rows of `m` matrices, and the noisy sum of `t` secret rows. -/
def noisyRows (n J m t r : ℕ) : Law ((Fin J → Fin m → Square n) × (Fin m → Square n)) := do
  let T ← unif (Fin J → Fin m → Square n)
  let z ← fixedWeight J t
  let row ← noisySum r T z
  return (T, row)

/-- **The scheme.** Alice publishes a uniform `J × J` array, extended by a row number 0, the noisy sum of her secret
rows. Bob sends the noisy sum of his secret columns, and adds `μ` times the identity matrix in row 0. Alice cancels the
array and looks at the rank.

In the paper `secret` is `fixedWeight J t`. It is a parameter here because fair coins can only approximate that law. -/
def scheme (n r : ℕ) {J : ℕ} (secret : Law (Str J)) :
    Encryption (Fin (J + 1) → Fin J → Square n) (Str J) F2 (Fin (J + 1) → Square n) where
  gen := do
    let T ← unif (Fin J → Fin J → Square n)
    let z ← secret
    let row ← noisySum r T z
    return (Fin.cons row T, z)
  enc T μ := do
    let z' ← secret
    let column ← noisySum r (fun j i => T i j) z'
    return column + Pi.single 0 (μ • 1)
  dec z C := some (if 2 * (C 0 + ∑ i, z i • C i.succ).rank < n then 0 else 1)

/-- **MinRank:** `K` uniform matrices, and a uniform linear combination of them plus a noise matrix. -/
def minRank (n K r : ℕ) : Law ((Fin K → Square n) × Square n) := do
  let T ← unif (Fin K → Square n)
  let s ← unif (Str K)
  let E ← noise n r
  return (T, ∑ k, s k • T k + E)

/-! ## Chosen ciphertexts, for attackers without advice -/

/-- A list of bits, cut or padded to the length `k`. -/
def readStr (k : ℕ) (l : List F2) : Str k := fun i => l.getD i 0

/-- A decryption oracle that reads and writes lists of bits. -/
def onLists {c n : ℕ} (dec : Str c → Option (Str n)) (query : List F2) : Option (List F2) :=
  (dec (readStr c query)).map List.ofFn

/-- The library's chosen-ciphertext game `ccaGame`, played by two polynomial-time oracle algorithms. The first receives
the security parameter in unary, the public key and all the coins, and can hand any of them on in its state. -/
def UniformlyCCA {p s c : ℕ → ℕ} (E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str n) (Str (c n))) : Prop :=
  ∀ (coins : ℕ → ℕ)
    (choose : OracleAlgorithm (ℕ × List F2 × List F2) (List F2) (Option (List F2)) ((F2 → List F2) × List F2))
    (guess : OracleAlgorithm (List F2 × List F2) (List F2) (Option (List F2)) F2),
    PolyTime coins → choose.IsPolyTime → guess.IsPolyTime → Negligible fun n =>
      let game (b : F2) : Law F2 := (unif (Str (coins n))).bind fun ρ => (E n).ccaGame
        (fun dec pk => (choose.run (onLists dec) (n, List.ofFn pk, List.ofFn ρ)).map (fun m b => readStr n (m b)) id)
        (fun dec (state, challenge) => guess.run (onLists dec) (state, List.ofFn challenge)) b
      (game 0).pr (· = 1) - (game 1).pr (· = 1)

end PlantedXor
