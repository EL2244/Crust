import DepthHierarchy.Numbering.Listing
/-!
# A program that lists the lifted formula

This is Definition 12.1 once more, written with loops over numbers. The first letter of a word tells its kind:

* tables: 0 the root, 1 of a variable, 2 of a clause, 3 inner;
* variables: 0 `color`, 1 `value`, 2 `carried`, 3 `matched`, 4 `aux`;
* clauses: 0 `root`, 1 `somePartner`, 2 `onePartner`, 3 `sameColor`, 4 `sameValue`, 5 `row`.

The other letters are its indices.
-/
namespace DepthHierarchy.Listing
open ProofSystems List

section Program
variable (q K : ℕ) (L : Listing ℕ)

def bools : List Bool := [false, true]

def litAt (c : ℕ × Clause ℕ) (j : ℕ) : Literal ℕ := c.2.getD j (0, false)

/-- The name of each chain, with those of its first and last tables. -/
def chains : List (Word × Word × Word) :=
  (L.1.map fun y => ([y], [0], [1, y])) ++ L.2.flatMap fun c => (range 3).map fun j => ([c.1, j], [1, (litAt c j).1], [2, c.1])

def tables : List Word :=
  [[0]] ++ (L.1.map fun y => [1, y]) ++ (L.2.map fun c => [2, c.1]) ++
    (chains L).flatMap fun ch => (range (q + 1)).map fun i => 3 :: i :: ch.1

def tableAt (ch : Word × Word × Word) (i : ℕ) : Word := if i = 0 then ch.2.1 else if i = q then ch.2.2 else 3 :: i :: ch.1

def holdsAt (c : ℕ × Clause ℕ) (j i r : ℕ) (b : Bool) : Literal Word :=
  if i = 0 then ([1, (litAt c j).1, r], (litAt c j).2 == b) else ([2, c.1, j, i - 1, r], b)

def partnerAt (ch : Word) (i : ℕ) (forward : Bool) (r s : ℕ) : Word :=
  if forward then 3 :: i :: r :: s :: ch else 3 :: i :: s :: r :: ch

def liftedVars : List Word :=
  ((tables q L).flatMap fun X => (range K).flatMap fun r => (range q).map fun w => 0 :: r :: w :: X) ++
  (L.1.flatMap fun y => (range K).map fun r => [1, y, r]) ++
  (L.2.flatMap fun c => (range 3).flatMap fun j => (range q).flatMap fun i => (range K).map fun r => [2, c.1, j, i, r]) ++
  ((chains L).flatMap fun ch => (range q).flatMap fun i => (range K).flatMap fun r => (range K).map fun s =>
    3 :: i :: r :: s :: ch.1) ++
  ((chains L).flatMap fun ch => (range q).flatMap fun i => bools.flatMap fun f => (range K).flatMap fun r =>
    (range (K + 1)).map fun s => 4 :: i :: f.toNat :: r :: s :: ch.1)

def rootEntry (r w : ℕ) : Word × Clause Word :=
  let l := ([0, r, w, 0], decide (r ≠ 0 ∧ r % q = w))
  ([0, r, w], [l, l, l])

def somePartnerEntry (ch : Word × Word × Word) (i : ℕ) (f : Bool) (r p : ℕ) : Word × Clause Word :=
  (1 :: i :: f.toNat :: r :: p :: ch.1, pieceAt K (fun s => 4 :: i :: f.toNat :: r :: s :: ch.1) (fun s => partnerAt ch.1 i f r s) p)

def onePartnerEntry (ch : Word × Word × Word) (i : ℕ) (f : Bool) (r : ℕ) (s : ℕ × ℕ) : Word × Clause Word :=
  (2 :: i :: f.toNat :: r :: s.1 :: s.2 :: ch.1,
    [(partnerAt ch.1 i f r s.1, false), (partnerAt ch.1 i f r s.2, false), (partnerAt ch.1 i f r s.2, false)])

def sameColorEntry (ch : Word × Word × Word) (i r s w : ℕ) (b : Bool) : Word × Clause Word :=
  (3 :: i :: r :: s :: w :: b.toNat :: ch.1,
    [(3 :: i :: r :: s :: ch.1, false), (0 :: r :: w :: tableAt q ch i, !b), (0 :: s :: w :: tableAt q ch (i + 1), b)])

def sameValueEntry (c : ℕ × Clause ℕ) (j i r s : ℕ) (b : Bool) : Word × Clause Word :=
  ([4, c.1, j, i, r, s, b.toNat], [([3, i, r, s, c.1, j], false), holdsAt c j i r (!b), holdsAt c j (i + 1) s b])

def rowEntry (c : ℕ × Clause ℕ) (r : ℕ) : Word × Clause Word :=
  ([5, c.1, r], [holdsAt c 0 q r true, holdsAt c 1 q r true, holdsAt c 2 q r true])

def liftedClauses : List (Word × Clause Word) :=
  ((range K).flatMap fun r => (range q).map fun w => rootEntry q r w) ++
  ((chains L).flatMap fun ch => (range q).flatMap fun i => bools.flatMap fun f => (range K).flatMap fun r =>
    (pieces K).map fun p => somePartnerEntry K ch i f r p) ++
  ((chains L).flatMap fun ch => (range q).flatMap fun i => bools.flatMap fun f => (range K).flatMap fun r =>
    (range K).offDiag.map fun s => onePartnerEntry ch i f r s) ++
  ((chains L).flatMap fun ch => (range q).flatMap fun i => (range K).flatMap fun r => (range K).flatMap fun s =>
    (range q).flatMap fun w => bools.map fun b => sameColorEntry q ch i r s w b) ++
  (L.2.flatMap fun c => (range 3).flatMap fun j => (range q).flatMap fun i => (range K).flatMap fun r =>
    (range K).flatMap fun s => bools.map fun b => sameValueEntry c j i r s b) ++
  (L.2.flatMap fun c => (range K).map fun r => rowEntry q c r)

/-- From a listing of `τ` to a listing of its lift, with `q` colors and `K` rows. -/
def lifted : Listing ℕ := renumber (liftedVars q K L, liftedClauses q K L)

end Program

/-! ## The size of the lift, equation (12.3) -/

theorem le_length_lifted (q K : ℕ) (L : Listing ℕ) : L.2.length * K ≤ (lifted q K L).2.length := by
  rw [lifted, length_renumber, liftedClauses, length_append]
  exact le_add_left (by simp [length_flatMap])

theorem weight_lifted {q K : ℕ} (hq : q ≤ K) (hK : 9 ≤ K) (L : Listing ℕ) : (lifted q K L).weight ≤ L.weight * K ^ 6 := by
  have hV : L.1.length ≤ L.weight := by rw [weight]; omega
  have hC : L.2.length ≤ L.weight := by rw [weight]; omega
  have h1 : 1 ≤ L.weight := Nat.succ_pos _
  have hch : (chains L).length ≤ 3 * L.weight := by simp [chains, length_flatMap, weight]; omega
  have hd : K ^ 2 - K ≤ K * K := sq K ▸ Nat.sub_le _ _
  have h₁ := Nat.mul_le_mul_right K hK
  have h₂ := Nat.mul_le_mul_right K h₁
  have h₃ := Nat.mul_le_mul_right K h₂
  have h₄ := Nat.mul_le_mul_right K h₃
  have h₅ := Nat.mul_le_mul_right K h₄
  calc (lifted q K L).weight
      = 1 * (K * q + 1) + L.weight * (K * q) + L.1.length * K + L.2.length * (3 * q * K + 6 * q * K * K + K) +
          (chains L).length * (q * K * (q + 7 + 5 * K + 2 * (K ^ 2 - K) + 2 * K * q)) := by
        rw [lifted, weight_renumber]
        simp [weight, liftedVars, liftedClauses, tables, length_flatMap, pieces, Function.comp_def, show bools.length = 2 from rfl]
        ring
    _ ≤ L.weight * (K * K + 1) + L.weight * (K * K) + L.weight * K + L.weight * (3 * K * K + 6 * K * K * K + K) +
          3 * L.weight * (K * K * (K + 7 + 5 * K + 2 * (K * K) + 2 * K * K)) := by gcongr
    _ = L.weight * (12 * K ^ 4 + 24 * K ^ 3 + 26 * K ^ 2 + 2 * K + 1) := by ring
    _ ≤ L.weight * K ^ 6 := Nat.mul_le_mul_left _ (by linarith)

end DepthHierarchy.Listing
