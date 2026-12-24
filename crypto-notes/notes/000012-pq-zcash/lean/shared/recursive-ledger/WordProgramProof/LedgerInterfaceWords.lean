import LedgerRules.ByteBridge
import TowerProofs.KeccakPermutation
import Words.Sha3
/-! What the join hands to the ledger for a word y, and the profile's functions on words. -/
namespace TowerProofs.SlotPrograms
open Leaf LedgerRules.ChainCircuits
/-- the input of the one Keccak-f call of SHA3-256 on the 128 bytes l (16 lanes) -/
def shaIn (l : List TowerField.K) : KeccakPerm.S := fun i => if i.1 < 16 then l.getD i 0 else if i.1 = 16 then 0x8000000000000006#64 else 0
def Fast.sha (l : List TowerField.K) : Dg := let y := KeccakPerm.f (shaIn l); ⟨y 0, y 1, y 2, y 3⟩
/-- SHA3-256 of FIPS 202 on the first 16 lanes; missing lanes are zero -/
def sha (l : List TowerField.K) : Dg := let y := Words.sha3Sixteen (l.getD · 0); ⟨y.getD 0 0, y.getD 1 0, y.getD 2 0, y.getD 3 0⟩
@[csimp] theorem sha_eq_fast : @sha = @Fast.sha := funext fun l => by
  have e : Words.string ((List.ofFn (shaIn l)).getD · 0) = Words.string fun i => if i < 16 then l.getD i 0 else if i = 16 then 0x8000000000000006 else 0 :=
    by rw [Words.string_eq, Words.string_eq]; exact Agree.Lanes.str_congr fun j hj _ _ => by rw [← List.getElem_eq_getD (h := by simpa using hj), List.getElem_ofFn]; rfl
  simp only [sha, Fast.sha, KeccakPerm.f, KeccakPerm.fL, Words.sha3Sixteen_eq, Words.keccakP, e]
  generalize Standards.Fips202.KECCAK_p 1600 24 _ = S
  rfl
/-- chain words c 0..c r, txid hint, the link circuit's assignment, the rows' witness words -/
structure Ev where
  c : Nat → Dg
  tx : Dg
  w : Nat → TowerField.K
  x : Nat → Nat → TowerField.K
/-- lab = the 8 constant lanes; Cel y w: the link circuit holds on w and shows y; Row s c c' x: a row on (s, c, c') has the witness x -/
def Face (r : Nat) (lab : List TowerField.K) (Cel : Dg → (Nat → TowerField.K) → Prop) (Row : Dg → Dg → Dg → (Nat → TowerField.K) → Prop) (y : Dg) (e : Ev) : Prop :=
  y = sha (lab ++ (e.c 0).l ++ e.tx.l) ∧ Cel (e.c r) e.w ∧ ∀ n < r, Row y (e.c n) (e.c (n + 1)) (e.x n)
/-- public inputs of the row's word program -/
def pubR (c c' : Dg) (i : Nat) : TowerField.K := (c.l ++ c'.l).getD i 0
abbrev Ttk := 201
abbrev Tbl := 202
abbrev Ts := 204
/-- BLAKE3's inner compression -/
def step (c a b : W4) : W4 := ByteBridge.cmp 0 (ByteBridge.lf 64 0) c a b
/-- The row relation on words; k = the chaining value after tag 201's block -/
def RowRel (k c c' a0 a1 al : W4) : Prop := c' = step c al (ByteBridge.cmp 0 (ByteBridge.lf 64 10) k a0 a1)
def label (net : UInt64) (chid : W4) : List TowerField.K := (tagBlock net chid 0 Ts).flatMap fun x => (encW x).l
end TowerProofs.SlotPrograms
