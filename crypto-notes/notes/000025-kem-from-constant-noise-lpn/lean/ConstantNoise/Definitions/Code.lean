import ConstantNoise.Definitions.Field

/-! # The parameters, the error-correcting code and the decoder -/

noncomputable section
namespace ConstantNoise
open Finset

namespace Parameters
/-- The rows of the public matrix A. -/
@[irreducible] def n : ℕ := 1371904
/-- The columns of A: the length of each of the sender's 64 secrets. -/
@[irreducible] def k : ℕ := 4032
/-- The rows in each of the recipient's secret sets. -/
@[irreducible] def w : ℕ := 27
/-- The secret sets for each of the six blocks of the code. -/
@[irreducible] def P : ℕ := 3456
/-- The secret sets in all. -/
abbrev L : ℕ := 6 * P
end Parameters
open Parameters

/-- A matrix with n + L rows and 64 columns. A ciphertext holds one in compressed form. -/
abbrev Body : Type := Fin (n + L) → Str 64

/-! ## Messages -/

/-- A message is given by its 130 free bits: the lower parts t₀, …, t₄ and the values φ(0), φ(1), φ(2). -/
abbrev Message : Type := (Fin 5 → Str 20) × (Fin 3 → Str 10)

abbrev Symbol : Type := Str 30

/-- The six symbols of a message. Their lower twenty bits add to zero, and their upper ten bits form a word of the
Reed–Solomon code. -/
def symbols (m : Message) (g : Fin 6) : Symbol :=
  let t : Fin 6 → Str 20 := Fin.snoc m.1 (∑ i, m.1 i)
  reread (t g, reedSolomon m.2 g)

abbrev InnerCode : Type := Fin L → Fin 64 → Symbol

/-- The codeword C_ℓ(m). The block of the index `j` is `j.divNat`, which is ⌊j / P⌋. -/
def codeword (ℓ : InnerCode) (m : Message) : Body := Fin.append 0 fun j r => ℓ j r ⬝ᵥ symbols m j.divNat

/-! ## Levels and ranks -/

/-- The score of the symbol `v` in the block `g`, for the received bits `z`. -/
def score (ℓ : InnerCode) (z : Fin L → Str 64) (g : Fin 6) (v : Symbol) : ℤ :=
  ∑ j ∈ univ.filter fun j : Fin L => j.divNat = g, ∑ r, if z j r = ℓ j r ⬝ᵥ v then 1 else -1

/-- The level is the score, rounded. -/
def level (score : ℤ) : ℕ := min 1023 (((3 * score + 24576) % 65536 - 24576) / 16).toNat

section Ranks
open Classical
variable (levels : Symbol → ℕ)

/-- The position of `v` among the symbols in `S`, counted from 1, by decreasing level and then by decreasing value.
The result `none` stands for ∞: either `v` is not in `S` or its position is beyond the limit. -/
def rankIn (S : Symbol → Prop) (limit : ℕ) (v : Symbol) : Option ℕ :=
  let position := Nat.card {u // S u ∧ (levels v < levels u ∨ levels u = levels v ∧ num v ≤ num u)}
  if S v ∧ position ≤ limit then some position else none

def SameCoset (v u : Symbol) : Prop := ∀ i : Fin 30, 20 ≤ i.val → u i = v i

def SameCell (v u : Symbol) : Prop := ∀ i : Fin 30, i.val < 14 ∨ 20 ≤ i.val → u i = v i

def Kept (v : Symbol) : Prop := rankIn levels (SameCell v) 4 v ≠ none

def deepRank (v : Symbol) : Option ℕ := rankIn levels (SameCoset v) (2 ^ 16) v

def cosetRank (v : Symbol) : Option ℕ := rankIn levels (fun u => SameCoset v u ∧ Kept levels u) (2 ^ 10) v

def globalRank (v : Symbol) : Option ℕ := rankIn levels (fun u => ∃ t ≤ 64, cosetRank levels u = some t) (2 ^ 12) v

end Ranks

/-! ## Candidates -/

/-- The sequence 1, 2, 3, 4, 6, 8, 12, 16, … -/
def classEnd : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | c + 3 => 2 * classEnd (c + 1)

/-- The class of a rank `t ≤ 2^16`: the least `c` with `t ≤ classEnd c`. -/
def classOf (t : ℕ) : ℕ := (List.range 32).countP fun c => classEnd c < t

/-- The tuple of classes (c_(a+1), …, c₃, c₄, c₅) is admissible. The list `c` holds its first 3 - a entries. -/
def Admissible (c : List ℕ) (c₄ c₅ : ℕ) : Prop :=
  let d := (c.map (max · 1)).foldr max 0
  let lift (cᵢ : ℕ) := if cᵢ = 0 then d else max d (cᵢ + 20)
  let ds := c.map (max · 1) ++ [lift c₄, lift c₅]
  let s := c₄ + c₅ + (c.filter (2 ≤ ·)).sum
  let W (d : ℕ) := if d < 2 then 0 else 38 + d + d ^ 3 / 4500
  s ≤ 5 ∨ s + [0, 37, 60, 86, 96, 96].getD (ds.count 1) 0 + W (lift (max c₄ c₅)) + (ds.map W).sum ≤
    [253, 263, 258, 253].getD (3 - c.length) 0

/-- The place of a block, from 1 to 6, by decreasing level of its first symbol and then by increasing index. -/
def place (levels : Fin 6 → Symbol → ℕ) (g : Fin 6) : ℕ :=
  let top (h : Fin 6) := univ.sup (levels h)
  Nat.card {h // top g < top h ∨ top h = top g ∧ h ≤ g}

/-- The message with the symbols `v` is a candidate. The list `rest` holds those of the first three chosen blocks that
come after the `a` leading ones. -/
def IsCandidate (levels : Fin 6 → Symbol → ℕ) (v : Fin 6 → Symbol) : Prop :=
  ∃ g : Fin 5 → Fin 6, g.Injective ∧ place levels (g 0) < place levels (g 1) ∧ place levels (g 1) < place levels (g 2) ∧
    let rest := [0, 1, 2].dropWhile fun i : Fin 5 =>
      place levels (g i) = i.val + 1 ∧ globalRank (levels (g i)) (v (g i)) = some 1
    let rank (i : Fin 5) := if i < 3 then globalRank else if rest = [] then deepRank else cosetRank
    ∃ t : Fin 5 → ℕ, (∀ i, rank i (levels (g i)) (v (g i)) = some (t i)) ∧
      Admissible (rest.map fun i => classOf (t i)) (classOf (t 3)) (classOf (t 4))

/-- The list of the decoder, for the inner code `ℓ` and the received bits `z`. -/
def decode (ℓ : InnerCode) (z : Fin L → Str 64) : Set Message :=
  {m | IsCandidate (fun g v => level (score ℓ z g v)) (symbols m)}

end ConstantNoise
