import SlhCircuit.GlueText
/-! The header: blocks 511, 512 hash (id, rank, key, root); block 1023 makes the root; public words 1..7 of block 0; a, b (advice): the words of id and rank. -/
namespace SlhRows
open TowerField
def vs (b j n : Nat) : List Lk := (List.range' j n).map fun i => var (256 * b + i)
def hdr (E : Env) (ka : List K) (id : K) (a b : Nat) : G Unit := do
  need (E.blk = 1023)
  eqs E (vs 511 166 2 ++ vs 511 174 6) ([] :: ck E 0x100001100000040 :: (vs 1023 184 2 ++ ka.map (ck E)))
  eqs E (vs 512 166 14) ([] :: ck E 0x100001a00000010 :: (vs 1023 186 2 ++ (List.replicate 6 [] ++ vs 511 184 4)))
  eqs E (vs 0 169 7 ++ (var a :: vs 511 168 2)) (vs 512 184 4 ++ [var a, var b, [], ck E id, var a, var b])
def checkCut (E : Env) (ctx : B) (cv ka : List K) (id : K) (a b : Nat) : Option Out := match hdr E ka id a b (0, 0) with | some _ => check E ctx cv | none => none
end SlhRows
