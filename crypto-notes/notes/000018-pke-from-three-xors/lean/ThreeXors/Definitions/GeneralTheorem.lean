import ThreeXors.Definitions.Parities

/-! # Working definitions for the general theorem and for standard LPN

A lookup matrix, a shallow weak pseudorandom function, the hint problem, and pads. The statements in the folder
`Paper` depend on nothing in this file.

The scale is z, we write N = 2^z, and the paper's constant U is `U κ j`. So tables have n = U z coordinates and length
N^U. Hardness "at level L" means size 2^L and advantage 2^-L. -/
namespace ThreeXors
open Classical

/-- A table on n coordinates. -/
abbrev Table (n : Nat) : Type := Bits (Fin n) → Fin 2

/-- An affine form over F₂, whose last coefficient is the constant term. -/
def affine {m : Nat} (c : Bits (Fin (m + 1))) (x : Bits (Fin m)) : Fin 2 := sum (m + 1) fun j => c j * snoc x 1 j
/-- The layers of a quadratic circuit. Layer 0 consists of w affine forms in the input, and layer e + 1 of w quadratic
polynomials in layer e. -/
def level {m w : Nat} (base : Fin w → Bits (Fin (m + 1))) (c : Nat → Fin w → Fin (w + 1) → Bits (Fin (w + 1)))
    (x : Bits (Fin m)) : Nat → Bits (Fin w)
  | 0 => fun i => affine (base i) x
  | e + 1 => fun i => sum (w + 1) fun a => snoc (level base c x e) 1 a * affine (c e i a) (level base c x e)
/-- The nodes of an algebraic branching program. Node 0 has the value 1, and each further node is a sum of earlier
nodes, each multiplied by an affine form in the input. -/
def nodes {m : Nat} (A : Nat → Nat → Bits (Fin (m + 1))) (x : Bits (Fin m)) : (s : Nat) → Bits (Fin (s + 1))
  | 0 => fun _ => 1
  | s + 1 => snoc (nodes A x s) (sum (s + 1) fun u => nodes A x s u * affine (A u s) x)
def HasProgram {m : Nat} (f : Bits (Fin m) → Fin 2) (size : Nat) : Prop :=
  ∃ A, ∀ x, f x = nodes A x size (Fin.last size)

/-- The hint problem is solved at size Z. An instance consists of the description c of a circuit (n inputs, s inner
wires, n output strings of n bits) and of two labels for each of the n hidden bits x. The label that bit a selects is
output a of the circuit on x, and the other label is uniform. A random circuit of size Z finds the first hidden bit
with probability at least 1/2 + 1/Z, for every c and x. -/
def HintSolved (n s Z : Nat) : Prop :=
  ∃ (r : Nat) (S : Fin (r + 1) → Bits (Fin (4 * (n + s + n * n) ^ 2) ⊕ Fin n × Fin 2 × Fin n) → Bits Unit),
    (∀ ω, HasCircuit (S ω) Z) ∧ ∀ c x, 1 / 2 + 1 / (Z : Rat) ≤
      prob (pairs (List.finRange (r + 1)) (tuples (tuples (bits n) 2) n)) fun (ω, z) =>
        S ω (Sum.elim c fun (a, b, j) =>
          if b = x a then wire (n + s + n * n) c x (n + s + (a * n + j)) else z a b j) () = nth x 0

end ThreeXors

/-! ## Two further conclusions

Besides the conclusions of the main theorem, the general theorem gives perfectly correct obfuscators that are families
of circuits. -/
namespace CircuitObfuscation
open ThreeXors

def Size {a b : Nat} (f : Bits (Fin a) → Bits (Fin b)) (T : Nat) : Prop := a ≤ T ∧ b ≤ T ∧ HasCircuit f T
def Obfuscator.Fits {l t : Nat} (O : Obfuscator l t) (T : Nat) : Prop := Size O.obf T ∧ Size O.eval T
/-- Obfuscators of polynomial size for t inputs that are 2^t-secure. -/
def Obfuscation : Prop := ∃ (O : (t : Nat) → Obfuscator t t) (a N : Nat),
  (∀ t, (O t).Fits (t ^ a + a)) ∧ (∀ t, (O t).Keeps) ∧ ∀ t ≥ N, (O t).Hides (2 ^ t)
/-- Obfuscators for A log t inputs that are t^j-secure for every j, and whose size t^a does not depend on A. -/
def ShortObfuscation : Prop := ∃ a, ∀ A, ∃ O : (t : Nat) → Obfuscator (A * t.log2) t,
  (∀ t, (O t).Keeps) ∧ ∀ j, ∃ N, ∀ t ≥ N, (O t).Fits (t ^ a) ∧ (O t).Hides (t ^ j)

end CircuitObfuscation

namespace Generic
open ThreeXors CircuitObfuscation Classical

/-- The elements of a finite set, each listed once. It is used for finite sets only. -/
noncomputable def all {α : Type} (P : α → Prop) : List α :=
  if h : ∃ l : List α, l.Nodup ∧ ∀ a, a ∈ l ↔ P a then choose h else []
/-- No circuit of size s distinguishes X from Y with advantage above ε. -/
def Ind {Ω Ω' ι : Type} (l : List Ω) (X : Ω → Bits ι) (l' : List Ω') (Y : Ω' → Bits ι) (s : Nat) (ε : Rat) : Prop :=
  ∀ A : Bits ι → Bits Unit, HasCircuit A s →
    let d := prob l (fun ω => A (X ω) () = 1) - prob l' fun ω => A (Y ω) () = 1
    d ≤ ε ∧ -d ≤ ε
/-- The value of X at a uniform key is indistinguishable from a uniform string. -/
def Pseudorandom {r : Nat} {ι : Type} (X : Fin (r + 1) → Bits ι) (s : Nat) (ε : Rat) : Prop :=
  Ind (List.finRange _) X (all fun _ => True) id s ε
/-- 2^-L. -/
def inv (L : Nat) : Rat := 1 / ((2 ^ L : Nat) : Rat)
/-- An array of 2^v × 2^v tables, and the string of all their entries. -/
abbrev Tables (v n : Nat) : Type := Bits (Fin v) → Bits (Fin v) → Table n
def Tables.flat {v n : Nat} (F : Tables v n) : Bits (Bits (Fin v) × Bits (Fin v) × Bits (Fin n)) :=
  fun (α, β, x) => F α β x

/-! ## The three objects -/

/-- **(Matrix)** Some 2^(2n) × 2^n lookup matrix with K lookups is pseudorandom at level L. The entry in row (a, o) and
column x is a sum of at most 2^b' terms. In each term the lookup table S depends on the row, and the K pointers of b
bits depend on the column. The function Φ may also read b bits `lab` that depend on the column. -/
def LookupMatrix (n K b b' L : Nat) : Prop :=
  ∃ (r ν : Nat) (ptr : Fin (r + 1) → Fin ν → Bits (Fin n) → Fin K → Bits (Fin b))
    (lab : Fin (r + 1) → Fin ν → Bits (Fin n) → Bits (Fin b)) (S : Fin (r + 1) → Fin ν → Tables n b)
    (Φ : Bits (Fin b) → Bits (Fin K) → Fin 2),
  ν ≤ 2 ^ b' ∧ Pseudorandom
    (fun k => Tables.flat fun a o x => sum ν fun i => Φ (lab k i x) fun c => S k i a o (ptr k i x c)) (2 ^ L) (inv L)

/-- **(Function)** There is a weak pseudorandom function f for 2^(4n + 3) samples, at level L. Its keys and inputs have
at most 2^w bits, and it is computed both by D quadratic layers of width 2^w and by a branching program of size 2^w.
H lists the inputs. For fixed coins ρ each of their bits may depend on one bit of the key. -/
def ShallowWeakPrf (n w D L : Nat) : Prop :=
  ∃ (lam π : Nat) (f : Bits (Fin (lam + π)) → Fin 2), lam ≤ 2 ^ w ∧ π ≤ 2 ^ w ∧
    (∃ base c o, ∀ x, f x = level (w := 2 ^ w) base c x D o) ∧ HasProgram f (2 ^ w) ∧
    ∃ (r : Nat) (H : Fin (r + 1) → Bits (Fin lam) → Fin (2 ^ (4 * n + 3)) → Bits (Fin π)),
      (∀ ρ a i, ∃ (p : Nat) (g : Fin 2 → Fin 2), ∀ k, H ρ k a i = g (nth k p)) ∧
      Ind (ι := Fin (2 ^ (4 * n + 3)) × Fin π ⊕ Fin (2 ^ (4 * n + 3))) (pairs (List.finRange (r + 1)) (bits lam))
        (fun (ρ, k) => Sum.elim (fun (a, i) => H ρ k a i) fun a => f (append k (H ρ k a)))
        (pairs (pairs (List.finRange (r + 1)) (bits lam)) (bits _))
        (fun ((ρ, k), y) => Sum.elim (fun (a, i) => H ρ k a i) y) (2 ^ L) (inv L)

/-- **(Hint)** The hint problem with 2^y hidden bits is hard at level L. -/
def HintIsHard (y L : Nat) : Prop := ¬HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ L)

/-! ## Pads

The formal general theorem comes in two halves, which meet at the notion of pads. A reader who wants only their
composition may treat `PadsAt` as an unspecified proposition, and `segments κ` and `E κ` as unspecified constants. -/

abbrev Window (n : Nat) : Type := Fin n → Prop
/-- The table f does not depend on the coordinates in W. -/
def Blind {n : Nat} (W : Window n) (f : Table n) : Prop := ∀ x x', (∀ i, ¬W i → x i = x' i) → f x = f x'
inductive Span {n : Nat} (G : Table n → Prop) : Table n → Prop
  | zero : Span G fun _ => 0
  | add {g f : Table n} : G g → Span G f → Span G fun x => g x + f x

/-! The tree that makes the remainder thin. The coordinates are divided into segments, in `tiers` groups of `steps` + 5.
Segment r starts at the coordinate z · `start r`, and the last one takes all remaining coordinates. -/
section
variable (κ ω z : Nat)
def tiers : Nat := 2 * (κ + 1)
def steps : Nat := κ * (κ + 5) + 1
def segments : Nat := tiers κ * (steps κ + 5)
def tier (r : Nat) : Nat := r / (steps κ + 5)
def exponent : Nat → Nat
  | 0 => 6
  | r + 1 => κ * (exponent r + 2) + 8
def E : Nat := exponent κ (segments κ)
def start : Nat → Nat
  | 0 => 0
  | r + 1 => start r + 24 * ω ^ 2 * (ω * (10 * ω ^ 2 + start r)) ^ κ
/-- The number of groups, or columns, into which the coordinates of segment r are sorted. -/
def columns (r : Nat) : Nat := z * (ω * (10 * ω ^ 2 + start κ ω r))
/-- The coordinate x lies in segment r. -/
def In (r x : Nat) : Prop := r < segments κ ∧ z * start κ ω r ≤ x ∧ (x < z * start κ ω (r + 1) ∨ r + 1 = segments κ)
/-- A step chooses a segment and z of its columns, listed in increasing order. -/
abbrev Steps : Type := List (Nat × List Nat)
/-- A node is a list of steps on different segments, the last step first. It descends one tier every `steps` steps. -/
def IsNode (ν : Steps) : Prop := (ν.map Prod.fst).Nodup ∧ ∀ r T μ, (r, T) :: μ <:+ ν →
  T.Pairwise (· < ·) ∧ T.length = z ∧ (∀ c ∈ T, c < columns κ ω z r) ∧ tier κ r + μ.length / steps κ + 1 = tiers κ
variable {n : Nat} (col : Steps → Fin n → Nat) (ν : Steps)
/-- The window of the node ν: the coordinates in the columns that its steps have chosen. -/
def path : Window n := fun x => ∃ r T μ, (r, T) :: μ <:+ ν ∧ In κ ω z r x ∧ col μ x ∈ T
/-- The paper's set Ω of the node ν: its window, and the segments of the lower tiers. -/
def setOf : Window n := fun x =>
  path κ ω z col ν x ∨ ∃ r, In κ ω z r x ∧ tier κ r + ν.length / steps κ + 1 < tiers κ
end

/-- **Pads exist for all cuts.** Truncate the tree at any depth e. Each node of smaller depth has ω products η, and each
product has a cut S η. Then there are keyed tables P and Q that, within the set of the node, depend on opposite sides
of the cut, and such that a uniform thin table plus the sum of the products is indistinguishable from a uniform table.
The thin space `Mask` is spanned by the tables blind to the window of a node of depth e. All of this is required for
arrays of tables, and with every table blind to a further window D. -/
def Pads (κ ω z n s : Nat) (ε : Rat) : Prop :=
  ∀ col : Steps → Fin n → Nat, (∀ μ x r, In κ ω z r x.val → col μ x < columns κ ω z r) →
  ∀ e ≤ tiers κ * steps κ, ∀ (D : Window n) (S : Steps × Fin ω → Window n),
  let Y := all fun η : Steps × Fin ω => IsNode κ ω z η.1 ∧ η.1.length < e
  let Mask := Span fun g => ∃ ν, IsNode κ ω z ν ∧ ν.length = e ∧ Blind (fun x => D x ∨ path κ ω z col ν x) g
  ∃ (r : Nat) (P Q : Fin (r + 1) → Steps × Fin ω → Bits (Fin (4 * (ω * (ω * z)))) → Table n),
    (∀ k, ∀ η ∈ Y, ∀ α, Blind (fun x => D x ∨ setOf κ ω z col η.1 x ∧ ¬S η x) (P k η α) ∧
      Blind (fun x => D x ∨ setOf κ ω z col η.1 x ∧ S η x) (Q k η α)) ∧
    Ind (pairs (List.finRange (r + 1)) (all fun ζ : Tables _ n => ∀ α β, Mask (ζ α β)))
      (fun (k, ζ) => Tables.flat fun α β x => ζ α β x + (Y.map fun η => P k η α x * Q k η β x).sum)
      (all fun t : Tables _ n => ∀ α β, Blind D (t α β)) Tables.flat s ε

/-! ## Parameters, hypothesis and conclusions -/

/-- The absolute constants κ and c₀ are large enough. -/
def Large (κ c₀ : Nat) : Prop := 0 < κ ∧ 256 ≤ c₀ ∧ segments κ ≤ c₀ ∧ E κ ≤ c₀
/-- The number ω = 2^j is large compared with the depth W of the weak pseudorandom function. -/
def Setting (c₀ W j : Nat) : Prop := 0 < W ∧ 0 < j ∧ c₀ ^ 2 * (j + 2) ≤ 2 ^ j ∧ 4 * c₀ ^ 2 * (W + 12) ^ 2 ≤ 2 ^ j
/-- The paper's constant U, a fixed power of ω. -/
def U (κ j : Nat) : Nat := (2 ^ j) ^ E κ
def PadsAt (κ j z L : Nat) : Prop := Pads κ (2 ^ j) z (U κ j * z) (2 ^ L) (inv L)
/-- Pads, (Function) and (Hint), for N = 2^z and at level L. -/
def Hypothesis (κ W j z L : Nat) : Prop :=
  PadsAt κ j z L ∧ ShallowWeakPrf (U κ j * z) (W * z) W L ∧ HintIsHard ((W + 1) * z) L

/-- The conclusions in the polynomial case. -/
def Poly : Prop := EncryptionExists (fun j t => t ^ j) ∧ ShortObfuscation
/-- The conclusions in the subexponential case. -/
def Subexp : Prop := EncryptionExists (fun _ t => 2 ^ t) ∧ Obfuscation ∧ ObfuscatorWithSetupExists ∧ ObfuscatorExists
/-- `T z L` is a hypothesis for N = 2^z at level L. If it holds against every size N^q then `Poly` follows, and if it
holds against one size 2^(2^⌊z/r⌋) then `Subexp` follows. -/
def Gives (T : Nat → Nat → Prop) : Prop :=
  ((∀ q, ∃ N, ∀ z ≥ N, T z (q * z)) → Poly) ∧ ∀ r, 0 < r → (∃ N, ∀ z ≥ N, T z (2 ^ (z / r))) → Subexp

end Generic

/-! ## Standard LPN -/
namespace StandardLpn
open ThreeXors

/-- Q samples in dimension D, with noise of rate a/b, are pseudorandom at level L. -/
def Hard (D Q a b L : Nat) : Prop :=
  Indistinguishable (κ := Fin Q × Fin D ⊕ Fin Q)
    (pairs (tuples (bits D) Q) (pairs (bits D) (tuples (List.finRange b) Q)))
    (fun (A, σ, coin) =>
      Sum.elim (fun (i, l) => A i l) fun i => (sum D fun l => A i l * σ l) + NoisyParity.flip a (coin i))
    (pairs (tuples (bits D) Q) (bits Q)) (fun (A, y) => Sum.elim (fun (i, l) => A i l) y) (2 ^ L)

end StandardLpn
