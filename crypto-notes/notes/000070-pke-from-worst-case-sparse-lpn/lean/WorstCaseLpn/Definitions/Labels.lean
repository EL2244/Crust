import Shared.Cryptography.Definitions.Attackers
import ThreeXors.Paper.StatementsInFull

/-! # A key that is encrypted under itself (Sections 3, 5.3 and 8)

The statements of the main theorems do not depend on this file. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

variable {R V Y : Type}

/-- Each bit `v` of the key `c` has two labels. The one for its true value is active, and the other is inactive. -/
def labels (c : V → F2) (active inactive : V → Y) (v : V) (b : F2) : Y := if b = c v then active v else inactive v

/-- Draw a public string `ρ` and a key `c`. An instance shows `ρ` and all the labels, where `φ` computes the active labels and the
inactive ones are uniform. This is the law of the instance together with the key. -/
def planted [Finite V] [Finite Y] [Nonempty Y] (φ : R × (V → F2) → V → Y) (draw : Law (R × (V → F2))) :
    Law ((R × (V → F2 → Y)) × (V → F2)) :=
  draw.bind fun (ρ, c) => (unif (V → Y)).map fun inactive => ((ρ, labels c (φ (ρ, c)) inactive), c)

/-- There is an **`(n, l; T, S)`-hard planted distribution.** The key has `n` bits and a label has `l` bits. The public string and
the circuit for the active labels have size at most `T`, and circuits of size `S` find the key with probability at most 3/4. -/
def HardPlanted (n l T S : ℕ) : Prop :=
  ∃ r ≤ T, ∃ (φ : Str r × Str n → Fin n → Str l) (draw : Law (Str r × Str n)),
    HasCirc φ T ∧ Unpredictable (planted φ draw) S (3 / 4)

open ThreeXors.Paper (Description circuits hintInstance) in
/-- **The hint problem is `(y, L)`-hard.** Its instances and its probabilistic circuits are those of Three XORs. The key `c` and
each of its labels have `n = 2 ^ y` bits, and a public circuit `g` computes the active labels. Its format can express every circuit
with `n ^ 3` gates. No probabilistic circuit of size `2 ^ L` guesses the first bit of the key with probability `1 / 2 + 2 ^ -L`
for all `g` and `c`. -/
def HintIsHard (y L : ℕ) : Prop :=
  ¬∃ A, circuits.Computes A (2 ^ L) ∧ ∀ (g : Description (2 ^ y) ((2 ^ y) ^ 3) (2 ^ y * 2 ^ y)) (c : Str (2 ^ y)),
    1 / 2 + 1 / 2 ^ L ≤ ((law (hintInstance g c)).bind A).pr (· = c 0)

end WorstCaseLpn
