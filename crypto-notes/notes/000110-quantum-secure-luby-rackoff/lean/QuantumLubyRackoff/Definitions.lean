import Shared.Quantum.Definitions.Queries
import Shared.Probability.Definitions

/-! # The ciphers and the attacker

A `Law α` is a probability distribution, `unif α` is the uniform one, and `μ.ex` is the expectation under `μ`. -/

noncomputable section
namespace QuantumLubyRackoff
open Equiv Shared.Quantum

/-- A word of `n` bits. Addition of words is XOR. -/
abbrev Word (n : ℕ) : Type := Fin n → ZMod 2

/-- A block of a Feistel network consists of a left and a right half. -/
abbrev Block (n : ℕ) : Type := Word n × Word n

/-! ## The attacker

A *world* is a distribution of functions, of which one is drawn and given to the attacker as an oracle. -/

section Attacker
variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

variable (X Y) in
/-- A quantum algorithm that asks for the values of a function `O : X → Y` by queries |x, y⟩ ↦ |x, y + O x⟩. Between the
queries it applies any complex unitaries, with a finite workspace of any size. -/
abbrev Attacker : Type 1 := QueryAlgorithm (X × Y) Bool

/-- The probability that the attacker accepts in a world. -/
def accepts (A : Attacker X Y) (world : Law (X → Y)) : ℝ := world.ex fun O => A.acceptance (standardOracle O)

def advantage (A : Attacker X Y) (real ideal : Law (X → Y)) : ℝ := |accepts A real - accepts A ideal|

/-- The advantage in telling a cipher from a uniform permutation by forward queries. -/
def forwardAdvantage (A : Attacker Y Y) (cipher : Law (Perm Y)) : ℝ :=
  advantage A (cipher.map fun π => ⇑π) ((unif (Perm Y)).map fun π => ⇑π)

/-- The same with forward and inverse queries. The direction is part of the query, so it may be in superposition. -/
def twoWayAdvantage (A : Attacker (Bool × Y) Y) (cipher : Law (Perm Y)) : ℝ :=
  advantage A (cipher.map bothWays) ((unif (Perm Y)).map bothWays)

/-- The probability that the attacker accepts if its final measurement is replaced by the effect `M`. -/
def acceptsWith (A : Attacker X Y) (M : Op ((X × Y) × A.Work)) (world : Law (X → Y)) : ℝ :=
  world.ex fun O =>
    let ψ := A.state (standardOracle O) A.queries
    expectation M (ketbra ψ ψ)

/-- The advantage of an attacker who is told the key `k` after its last query and then measures `M k`. In the ideal world
the key is independent of the oracle. -/
def advantageGivenKey (A : Attacker X Y) (M : K → Op ((X × Y) × A.Work)) (keys : Law K) (real : K → Law (X → Y))
    (ideal : Law (X → Y)) : ℝ :=
  |keys.ex (fun k => acceptsWith A (M k) (real k)) - keys.ex fun k => acceptsWith A (M k) ideal|

end Attacker

variable {G : Type} [AddCommGroup G] {r : ℕ}

/-! ## Even–Mansour -/

/-- The Even–Mansour cipher with `r` rounds: add `k 0`, apply `P 0`, add `k 1`, and so on up to `k r`. -/
def evenMansour : {r : ℕ} → (P : Fin r → Perm G) → (k : Fin (r + 1) → G) → Perm G
  | 0, _, k => Equiv.addRight (k 0)
  | _ + 1, P, k => ((Equiv.addRight (k 0)).trans (P 0)).trans (evenMansour (Fin.tail P) (Fin.tail k))

/-- A query names the cipher (`none`) or a public permutation (`some i`), a direction, and an input. -/
abbrev Point (r : ℕ) (G : Type) : Type := Option (Fin r) × Bool × G

/-- Access to the cipher `E` and the public permutations `P i`, each in both directions. -/
def cipherAndRounds (E : Perm G) (P : Fin r → Perm G) : Point r G → G := fun z => bothWays (z.1.elim E P) z.2

/-- The real world for the key `k`. The public permutations are independent and uniform. -/
def evenMansourReal [Finite G] (k : Fin (r + 1) → G) : Law (Point r G → G) :=
  (unif (Fin r → Perm G)).map fun P => cipherAndRounds (evenMansour P k) P

/-- In the ideal world the cipher is one more independent uniform permutation. -/
def evenMansourIdeal [Finite G] : Law (Point r G → G) :=
  (unif (Perm G × (Fin r → Perm G))).map fun (E, P) => cipherAndRounds E P

/-! ## Feistel networks -/

/-- The round (ℓ, r) ↦ (ℓ + f r, r). -/
def leftRound (f : G → G) : Perm (G × G) := prodCongrLeft fun r => Equiv.addRight (f r)

/-- The round (ℓ, r) ↦ (ℓ, r + f ℓ). -/
def rightRound (f : G → G) : Perm (G × G) := prodCongrRight fun ℓ => Equiv.addRight (f ℓ)

/-- The Feistel network with the round functions `f 0`, …, `f (r - 1)`. The rounds update the two halves alternately,
beginning with the left one. -/
def feistel : {r : ℕ} → (f : Fin r → G → G) → Perm (G × G)
  | 0, _ => Equiv.refl _
  | r + 1, f => (feistel (Fin.init f)).trans (if r % 2 = 0 then leftRound (f (.last r)) else rightRound (f (.last r)))

/-- The network whose round functions are drawn independently from the distributions `f i`. -/
def network (f : Fin r → Law (G → G)) : Law (Perm (G × G)) := (Law.pi f).map feistel

/-- A uniformly random round function. -/
abbrev random [Finite G] : Law (G → G) := unif (G → G)

/-- A random function is XOR-universal if the XOR of its values at any two distinct points is uniform. -/
def XorUniversal [Finite G] (F : Law (G → G)) : Prop := ∀ w w', w ≠ w' → (F.map fun f => f w + f w') = unif G

end QuantumLubyRackoff
