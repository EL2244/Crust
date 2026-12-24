import Foundations.Notions.Tagged

/-! # Generators, parity branching programs, circuit descriptions, a cipher, the hint problem and sums of polynomials -/

noncomputable section
namespace Notions
open Crypto Fin Filter MvPolynomial

/-! ## Generators and branching programs -/

/-- Generators that stretch `n` bits to `n + n` bits. -/
abbrev Generator : Type := (n : ℕ) → Bits (Fin n) → Bits (Fin (n + n))

/-- For all large `n`, the advantage of any circuit with `2 ^ ⌊n ^ α⌋` gates is at most the inverse of that
size. -/
def Generator.Secure (G : Generator) (α : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Indistinguishable (G n) id (2 ^ ⌊(n : ℝ) ^ α⌋₊)

/-- The product of the edge labels `A u w` along a path, summed over all increasing paths from node 0 to
node `v`. -/
def pathSum (A : ℕ → ℕ → ZMod 2) (v : ℕ) : ZMod 2 := if v = 0 then 1 else ∑ u : Fin v, pathSum A u * A u v
termination_by v

/-- `f` has a parity branching program with nodes `0, …, S`, in which parallel edges are summed into one
affine label. -/
def HasProgram {ι : Type} [Fintype ι] (f : Bits ι → ZMod 2) (S : ℕ) : Prop :=
  ∃ a : ℕ → ℕ → Bits (Option ι), ∀ x, f x = pathSum (fun u w => ∑ i, a u w i * i.elim 1 x) S

/-! ## Descriptions of circuits -/

/-- The bit of a string at position `p`, taken as 0 past the end. -/
def Bits.nth {k : ℕ} (x : Bits (Fin k)) (p : ℕ) : ZMod 2 := if h : p < k then x ⟨p, h⟩ else 0

/-- The input lies on the first wires. Each further wire `i` is the output of a chain of gates
`(i, 0), …, (i, i - 1)`, which begins with the value 0 and reads the earlier wires one after another. -/
def wire {V : Type} [Zero V] {n : ℕ} (gate : (i j : ℕ) → V → V → V) (x : Fin n → V) (i : ℕ) : V :=
  if h : i < n then x ⟨i, h⟩ else Fin.foldl i (fun v j => gate i j v (wire gate x j)) 0
termination_by i

/-- For `W` wires, the position of the entry `(a, b)` of the truth table of gate `(i, j)`. -/
def row (W i j : ℕ) (a b : ZMod 2) : ℕ := 4 * (W * i + j) + 2 * a.val + b.val

/-- A description of a circuit with `n` inputs, `s` gates and `m` outputs lists the truth tables of all gates
in the chains. Since a chain can compute any function of two earlier wires, each circuit with `s` gates
has a description when `n ≥ 1`; the class described is larger than that. -/
abbrev Description (n s m : ℕ) : Type := Bits (Fin (4 * (n + s + m) ^ 2))

/-- The function that `c` describes, read off the last `m` wires. -/
def Description.run {n s m : ℕ} (c : Description n s m) (x : Bits (Fin n)) : Bits (Fin m) :=
  fun o => wire (fun i j a b => c.nth (row (n + s + m) i j a b)) x (n + s + o)

/-! ## A cipher from garbled evaluation: keys of `n` labels, size parameter `s`, messages of `m` bits -/

/-- The Goldreich–Goldwasser–Micali function, which returns the first bit of the leaf with address `α`. -/
def ggm (G : Generator) {n : ℕ} (k : Bits (Fin n)) (α : List (ZMod 2)) : ZMod 2 :=
  Bits.nth (α.foldl (fun k b j => G n k (if b = 0 then castAdd n j else natAdd n j)) k) 0

/-- The number of coins of an encryption: `n / 2` bits of nonce followed by one row of `n + 1` bits per table
entry. -/
abbrev coinLen (n s m : ℕ) : ℕ := n / 2 + 4 * (n + 4 * s + m) ^ 2 * (n + 1)

/-- Evaluation of the coins as a garbled circuit on the labels contained in the key. Each label consists of a
select bit and an `n`-bit key. At a gate, the two select bits determine the row to open, and one pad under
each of the two keys is added to it; a pad bit is addressed by the nonce and the position of the bit. The
output is formed by the select bits of the last `m` wires. -/
def evaluate (G : Generator) {n : ℕ} (s m : ℕ) (key : Bits (Fin (n * (n + 1)))) (ρ : Bits (Fin (coinLen n s m))) :
    Bits (Fin m) :=
  let pad (L : Bits (Fin (n + 1))) (p : ℕ) : ZMod 2 := ggm G (tail L)
    (List.ofFn fun t : Fin n => if t < n / 2 then ρ.nth t else if p.testBit (t - n / 2) then 1 else 0)
  let gate (i j : ℕ) (A B : Bits (Fin (n + 1))) : Bits (Fin (n + 1)) := fun l =>
    let p := row (n + 4 * s + m) i j (A 0) (B 0) * (n + 1) + l
    ρ.nth (n / 2 + p) + pad A (2 * p) + pad B (2 * p + 1)
  fun o => wire gate (fun (a : Fin n) l => key.nth (a * (n + 1) + l)) (n + 4 * s + o) 0

/-- A ciphertext consists of the coins followed by the masked message. -/
def encrypt (G : Generator) {n : ℕ} (s : ℕ) {m : ℕ} (key : Bits (Fin (n * (n + 1)))) (μ : Bits (Fin m))
    (ρ : Bits (Fin (coinLen n s m))) : Bits (Fin (coinLen n s m + m)) :=
  append ρ (evaluate G s m key ρ + μ)

/-! ## The hint problem -/

/-- The matrix that holds block `a` of `y` at position `(a, x a)` and agrees with `z` at all other positions. -/
def planted {n l k : ℕ} (y : Bits (Fin k)) (x : Bits (Fin n)) (z : Bits (Fin n × ZMod 2 × Fin l)) :
    Bits (Fin n × ZMod 2 × Fin l) :=
  fun (a, b, j) => if b = x a then y.nth (a * l + j) else z (a, b, j)

/-- There is a random circuit with `Z` gates that, for every description `g` (in particular one of a circuit
with `s` gates) and every `x`, given `g` and a matrix planted at `g x` and `x`, outputs the first bit of `x`
with probability at least `1 / 2 + 1 / Z`. -/
def HintSolved (n s Z : ℕ) : Prop :=
  ∃ (r : ℕ) (S : Fin (r + 1) → Bits (_ ⊕ Fin n × ZMod 2 × Fin n) → Bits Unit), (∀ ω, HasCircuit (S ω) Z) ∧
    ∀ (g : Description n s (n * n)) x,
      1 / 2 + 1 / Z ≤ prob fun (ω, z) => S ω (Sum.elim g (planted (g.run x) x z)) () = x.nth 0

/-! ## Sums of polynomials over the cube -/

/-- The polynomial computed at each gate, obtained by applying the bilinear polynomial of the gate's operation
(such as `+` or `*`). -/
noncomputable def Circuit.polys {ι : Type} : {s : ℕ} → Circuit ι s → Fin s → MvPolynomial ι (ZMod 2)
  | _, .nil => nofun
  | _, .gate c op a b => snoc c.polys (∑ u, ∑ w, C (op u w) *
      (a.elim X (Sum.elim C c.polys) + C (u + 1)) * (b.elim X (Sum.elim C c.polys) + C (w + 1)))

/-- Whenever `M(y; ι)` has `v` variables `ι`, degree at most `D` and an arithmetic circuit for which the
number of gates plus inputs `y` is small, a Boolean circuit with `S` gates computes its sum over all bit
assignments to `ι`. -/
def SumsEasy (v D : ℕ) (small : ℕ → Prop) (S : ℕ) : Prop :=
  ∀ (k s : ℕ) (c : Circuit (Fin k ⊕ Fin v) s) (o : Fin s), small (k + s) → (c.polys o).totalDegree ≤ D →
    HasCircuit (fun y (_ : Unit) => ∑ ι : Bits (Fin v), eval (Sum.elim y ι) (c.polys o)) S

/-- `f` has a perfect randomized encoding of degree 3; its coins, outputs and decoder gates number at most `E` each. -/
def HasEncoding {ι : Type} (f : Bits ι → ZMod 2) (E : ℕ) : Prop :=
  ∃ r ≤ E, ∃ o ≤ E, ∃ (Ψ : Fin o → MvPolynomial (ι ⊕ Fin r) (ZMod 2)) (dec : Bits (Fin o) → Bits Unit),
    (∀ j, (Ψ j).totalDegree ≤ 3) ∧ HasCircuit dec E ∧ (∀ x ρ, dec (fun j => eval (Sum.elim x ρ) (Ψ j)) () = f x) ∧
    ∀ x x' (y : Bits (Fin o)), f x = f x' → prob (fun ρ => ∀ j, eval (Sum.elim x ρ) (Ψ j) = y j) =
      prob fun ρ => ∀ j, eval (Sum.elim x' ρ) (Ψ j) = y j

/-! ## From a solver of the hint problem to sums of polynomials -/

/-- Let `G` stretch `l` bits to `l ^ 4` bits, pseudorandom at size `Z ^ C`, and let each output bit plus one further
input bit have a degree-3 encoding of size `E`. Then a solver of the hint problem yields small circuits for sums
of polynomials over `v` bits, when `v` times the displayed factor is at most `(log s) ^ 2 / C`. -/
def SumStatement : Prop :=
  ∀ d, ∃ C, ∀ᶠ n in atTop, ∀ s Z l E v D : ℕ, n ^ 3 ≤ s → s ≤ n ^ d → s ≤ Z → 2 ≤ l →
    ∀ G : Bits (Fin l) → Bits (Fin (l ^ 4)), Indistinguishable G id (Z ^ C) →
      (∀ i, HasEncoding (fun z : Bits (Option (Fin l)) => z none + G (z <| some ·) i) E) →
      C * v * (l.log2 * (l * E).log2 * (2 + s.log2 / l.log2 ^ 2).log2 + D.log2 ^ 2) ≤ s.log2 ^ 2 →
      HintSolved n s Z → SumsEasy v D (· ^ C ≤ s) (Z ^ 3 * s ^ C)

end Notions
