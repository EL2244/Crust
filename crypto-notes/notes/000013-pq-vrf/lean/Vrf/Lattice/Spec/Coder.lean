import Vrf.Lattice.Spec.Expand
import Mathlib.Analysis.SpecialFunctions.Exp
/-! # SPEC.md sections 5 to 7: tables, reading and writing symbols, hints, and the body -/
namespace Vrf.Lattice
open Common (Bytes)

/-- The frequencies of the symbols 0, 1, …, which sum to 2^16. -/
abbrev Table := List ℕ
/-- F(s). -/
def Table.below (f : Table) (s : ℕ) : ℕ := (f.take s).sum
/-- The s with F(s) ≤ r < F(s) + f(s). -/
def Table.find : Table → ℕ → ℕ
  | [], _ => 0
  | a :: f, r => if r < a then 0 else Table.find f (r - a) + 1
def Table.read (f : Table) : StateM ℕ ℕ := fun M =>
  let s := f.find (M % 2 ^ 16); (s, M / 2 ^ 16 * f.getD s 0 + M % 2 ^ 16 - f.below s)
def Table.write (f : Table) (s M : ℕ) : ℕ := M / f.getD s 0 * 2 ^ 16 + M % f.getD s 0 + f.below s
/-- The table for variance ν and bound C. Its symbol number i stands for i - C. -/
noncomputable def gaussTable (ν : ℝ) (C : ℕ) : Table :=
  let g (i : ℕ) : ℝ := Real.exp (-((i : ℝ) - C) ^ 2 / (2 * ν))
  let f (i : ℕ) : ℕ := 1 + ⌊(2 ^ 16 - 2 * C - 1) * g i / ∑ k ∈ Finset.range (2 * C + 1), g k⌋₊
  (List.range (2 * C + 1)).map fun i => if i = C then f i + (2 ^ 16 - ∑ k ∈ Finset.range (2 * C + 1), f k) else f i
def hintOnes : List ℕ := [31135, 27894, 24729, 21684, 18801, 16114, 13648, 11420, 9437, 7701, 6205, 4934, 3872, 2999, 2291,
  1726, 1283, 941, 680, 485, 341, 236, 161, 108, 72, 47, 30, 19, 12, 7, 5, 3]
def hintTable (bucket : ℕ) : Table := [2 ^ 16 - hintOnes.getD bucket 0, hintOnes.getD bucket 0]

/-- Runs `f` on each index in order. -/
def inOrder {σ α : Type} : (n : ℕ) → (Fin n → StateM σ α) → StateM σ (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do let a ← f 0; let v ← inOrder n fun i => f i.succ; pure (Fin.cons a v)
/-- Runs `f` on each coefficient of a vector, in the order of section 1. -/
def eachCoef {σ : Type} (n : ℕ) (f : Fin n → Fin 256 → StateM σ ℤ) : StateM σ (Vec n) := inOrder n fun i => inOrder 256 (f i)
def bucket (δ : ℕ) (W u : ℤ) : ℕ := (min (u % W) (W - 1 - u % W) / δ).toNat
/-- The direction in which a hint moves the floor. W is even. -/
def way (W u : ℤ) : ℤ := if u % W < W / 2 then -1 else 1
/-- Cut with hints, read from the integer M. -/
def hinted (δ : ℕ) {ℓ n : ℕ} : Cut ℕ ℓ n := fun _ W u => eachCoef n fun i k => do
  let h ← if bucket δ W (u i k) < 32 then (hintTable (bucket δ W (u i k))).read else pure 0
  pure (u i k / W + way W (u i k) * h)
/-- Symbols with their tables, the last first, or none if some hint does not exist. -/
abbrev Written := Option (List (Table × ℕ))
/-- Cut with masks, which also lists the hints that make the two forms agree. -/
def hinting (δ : ℕ) {ℓ n : ℕ} (m : Blocks (ℓ + 1) n) : Cut Written ℓ n := fun d W u => eachCoef n fun i k w =>
  let y := (u i k - m d i k) / W; let h := (y - u i k / W) * way W (u i k); let b := bucket δ W (u i k)
  (y, if b < 32 ∧ (h = 0 ∨ h = 1) then w.map ((hintTable b, h.toNat) :: ·) else if h = 0 then w else none)

variable (P : Params)
/-- The tables of c and of z. -/
structure Tables where (c z : Table)
noncomputable def Params.tables : Tables := ⟨gaussTable (P.var / P.κ) 8, gaussTable P.var P.Z⟩
variable {P} (F : Tables)
/-- Steps 3 and 4 of Verify: c, z, the result of Stretch, and the integer that is left. -/
def decode (K : Head P) (body : Bytes) : ((Fin P.T → ℤ) × Vec P.n0 × Vec P.n2) × ℕ := StateT.run (s := le body) do
  let c ← inOrder P.T fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> F.c.read
  let z ← eachCoef P.n0 fun _ _ => (fun s : ℕ => (s : ℤ) - P.Z) <$> F.z.read
  pure (c, z, ← stretch K (hinted P.L1.step) (hinted P.L2.step) (low c) z)
/-- Step 6 of Prove, on c, z and the masks. -/
def encode (K : Head P) (c : Fin P.T → ℤ) (z : Vec P.n0) (m1 : Blocks (P.L1.ℓ + 1) P.n1) (m2 : Blocks (P.L2.ℓ + 1) P.n2) :
    Option Bytes :=
  let first := (List.ofFn c).map (fun a : ℤ => (F.c, (a + 8).toNat)) ++ z.list.map fun a : ℤ => (F.z, (a + P.Z).toNat)
  ((stretch K (hinting P.L1.step m1) (hinting P.L2.step m2) (low c) z).run (some first.reverse)).2.bind fun l =>
    let M := l.foldl (fun M s => s.1.write s.2 M) 0
    if M < 256 ^ P.body then some (toLE P.body M) else none
end Vrf.Lattice
