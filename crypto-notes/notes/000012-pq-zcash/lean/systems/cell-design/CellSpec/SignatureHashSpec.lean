import CellSpec.CellRelation
/-! The hash half of the verifier of the preimage-proof signature in the standard hash mode (24 queries, 43 coefficients per polynomial), on the words σ of one signature check (columns as in Gd.Sat). Step lengths, key names and bit positions are those of the circuit. -/
namespace PreimageSigRows
open TowerField Leaf Cell
variable (P : Cell.Par)
/-- kind 0 leaf, 1 node level, 2 transcript step, 3 squeeze, after the number of queries -/
def key (kind n : Nat) : Dg := kd P s!"ap.24.{kind}.{n}"
/-- first 32 B of output block t of the keyed hash -/
def KHt (k : Dg) (len : Nat) (m : List K) (t : K) : Dg := cmp t (len - 64 * lastB len) (lastF len) (cv k m (lastB len)) (m.drop (8 * lastB len))
theorem KHt_xof (k len m t) : KHt k len m (n64 t) = ofL (xofB k len m t) := rfl
section
variable {α : Type} (σ : Nat → α)
def d4 (c : Nat) : D α := ⟨σ c, σ (c + 1), σ (c + 2), σ (c + 3)⟩
def out (k : Nat) := d4 σ (256 * (k + 1) + 184)
/-- message half h counted from call 0 -/
def half (h : Nat) := d4 σ (256 * (h / 2 + 1) + 168 + 4 * (h % 2))
def words (k n : Nat) : List α := (List.range n).map fun i => σ (256 * (k + i / 8 + 1) + 168 + i % 8)
def cap (j : Nat) := half σ (if j < 32 then j else j + 1)
/-- step n: first call, words (with the state), last call, counter. Steps 0-1 cap, ak, m; 2-4 R; 4 + i message i -/
def fst (n : Nat) : Nat := [0, 16, 27, 43, 59].getD n (62 + n)
def len (n : Nat) : Nat := [128, 76, 128, 128, 57].getD n (if n = 37 then 106 else if 26 ≤ n ∧ n < 32 then 6 else 8)
def lst (n : Nat) : Nat := fst n + (len n - 1) / 8
def nonce (n : Nat) := σ (256 * (lst n + 1) + 166)
end
def grind (n : Nat) : Nat := if n < 4 then 0 else if n = 4 then 10 else if n = 18 then 7 else if n = 37 then 8 else if 26 ≤ n ∧ n < 32 then 4 else 5
variable (ak m : Dg) (σ : Nat → K)
def qbit (n : Nat) : Bool := if n < 56 then (out σ 112).d.getLsbD (8 + n) else if n < 120 then (out σ 112).c.getLsbD (n - 56) else (out σ 113).d.getLsbD (n - 120)
def oct (n : Nat) : Nat := (qbit σ n).toNat + 2 * (qbit σ (n + 1)).toNat + 4 * (qbit σ (n + 2)).toNat
def StepOk (n : Nat) : Prop := out σ (lst n) = KHt (key P 2 n) (8 * len n) (words σ (fst n) (len n)) (nonce σ n) ∧ (0 < n → half σ (2 * fst n) = out σ (lst (n - 1))) ∧
  (nonce σ n).toNat < if n < 4 then 1 else 2 ^ 32
def NodeOk (k l : Nat) (b : Bool) : Prop := out σ (k + 1) = KH (key P 1 l) 64 ((half σ (2 * k + 2)).l ++ (half σ (2 * k + 3)).l) ∧ out σ k = half σ (2 * k + 2 + b.toNat)
def Query (j : Nat) : Prop := let k := 114 + 9 * j
  out σ (k + 3) = KH (key P 0 0) 208 (words σ k 25 ++ [n64 (64 * j + 8 * oct σ (6 * j + 3) + oct σ (6 * j))]) ∧
  (∀ l < 5, NodeOk P σ (k + 3 + l) l (qbit σ (6 * j + l))) ∧ out σ (k + 8) = cap σ (2 * j + (qbit σ (6 * j + 5)).toNat)
structure HashHalf (B : Nat) : Prop where
  chain : ∀ n < 38, StepOk P σ n ∧ (out σ (lst n)).d.toNat % 2 ^ grind n = 0
  bind : half σ 49 = ak ∧ half σ 50 = m
  sq : out σ 26 = KH (key P 3 1) 32 (out σ 25).l ∧ out σ 113 = KH (key P 3 37) 32 (out σ 112).l
  bits : ∀ n < 144, σ (2 ^ 24 + B + n) = RowChecker.bitK (qbit σ n)
  path : ∀ j < 24, Query P σ j
end PreimageSigRows
