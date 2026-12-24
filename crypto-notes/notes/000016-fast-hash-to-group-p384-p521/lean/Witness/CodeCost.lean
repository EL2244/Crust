import Spec.Cost

/-! # Counting operations: a small table -/
namespace HashToGroup.Code.Cases
open Isa

def priced : List String := ["fastp1_fe_mul_toy", "fastp1_fe_sqr_toy", "fastp1_fe_add_toy", "fastp1_fe_sub_toy", "p1_fe_inv",
  "p1_is_square", "p1_run_sqr", "p1_is_square2", "p1_pair_run_sqr", "p1_pair_mul", "p1_invert_is_square", "p1_fe_chain_mul",
  "p1_fe_mul_small", "p1_free"]

/-- The product (number 0) of the elements that begin at `a` and `b`, and the selection (number 14) between them. -/
def mul (a b : Atom) : Stmt := .app 0 [a, a, b, b] 2
def cmov (a b : Atom) : Stmt := .app 14 [a, a, b, b, .n 0] 2

/-- Functions with four inputs, from number 15 on. -/
def bodies : List (List Stmt) := [
  [mul (.n 0) (.n 2)],
  [mul (.c 7) (.n 2)],
  [mul (.n 0) (.c 0)],
  [.app 0 [.n 0, .c 7, .c 7, .n 2] 2],                            -- all words have to be constant
  [.app 15 [.c 7, .c 7, .n 0, .n 1] 2],                           -- a constant inside a callee
  [.app 15 [.n 0, .n 1, .c 7, .c 7] 2, .app 15 [.n 0, .n 1, .n 2, .n 3] 2],
  [cmov (.c 1) (.c 2), mul (.n 4) (.n 0), mul (.n 0) (.n 5)],     -- a chosen constant fills nodes 4 and 5
  [cmov (.c 1) (.c 2), mul (.n 3) (.n 0), mul (.n 6) (.n 0)],
  [.app 14 [.c 1, .c 1, .c 2, .n 2, .n 0] 2, mul (.n 4) (.n 0)],
  [.app 14 [.n 1, .c 1, .c 2, .c 2, .n 0] 2, mul (.n 4) (.n 0)],
  [mul (.c 1) (.c 2), mul (.n 4) (.n 0)],                         -- a product of constants is data
  [.op .add (.n 0) (.n 1) (.n 2), .assert (.n 0), .app 9 [] 3, cmov (.c 1) (.c 2), mul (.n 7) (.n 0), mul (.n 8) (.n 0),
    mul (.n 9) (.n 0), mul (.n 10) (.n 0)],
  [cmov (.c 1) (.c 2), cmov (.n 4) (.c 3), mul (.n 4) (.n 6), mul (.n 0) (.n 7)],
  [.app 6 [.n 0, .n 1, .c 5, .c 9] 2, .app 8 [.n 0, .n 1, .c 9, .c 11] 3],   -- the counts of runs
  [cmov (.c 1) (.c 2), .app 6 [.n 0, .n 1, .n 4] 2],
  [.app 6 [.c 1, .c 1, .n 0, .c 1] 2, .app 8 [.c 1, .c 1, .c 1, .n 0, .c 1] 3],
  (List.range 14).map (.app · [.n 0, .n 1, .n 2, .n 3] 0)]

def table : Build :=
  { B384 with
    code := .replicate 13 (some ⟨0, [.app 0 [] 2], []⟩) ++ [none, none] ++ bodies.map fun b => some ⟨4, b, [.n 0]⟩
    names := priced ++ ("fe_cmov" :: (List.range bodies.length).map toString).map ("p1_" ++ ·)
    curve := "1", suffix := "toy", n := 2, pair := 3 }

theorem zero : ({} : Cost) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by decide +kernel

theorem sum : (⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11⟩ : Cost) + ⟨100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100⟩ =
    ⟨101, 202, 303, 404, 505, 606, 707, 808, 909, 1010, 1111⟩ := by decide +kernel

/-- A price replaces the body. -/
theorem prices : (List.range 14).map (calls 2 14 (costs 2 14 table.prices table.code) [] [.app · [.n 0, .n 1, .n 2, .n 3] 0] 4 []) =
    [{ M := 1 }, { S := 1 }, { a := 1 }, { a := 1 }, { I := 1 }, { L := 1 }, { secret := 1 }, { L := 2 }, { secret := 1 }, { m := 2 },
      { G := 1 }, { m := 1 }, { k := 1 }, {}] := by decide +kernel

theorem sums : (List.range bodies.length).map (table.cost <| toString ·) =
    [{ M := 1 }, { C := 1 }, { C := 1 }, { M := 1 }, { C := 1 }, { M := 1, C := 1 }, { C := 2 }, { M := 2 }, { M := 1 }, { M := 1 },
      { M := 1, C := 1 }, { M := 2, C := 2, m := 2 }, { C := 2 }, { s := 5 + 2 * 11 }, { secret := 1 }, { secret := 2 },
      ⟨1, 1, 0, 1, 2, 0, 3, 3, 1, 1, 2⟩] := by decide +kernel

/-- With elements of three words, five constant words are no choice between constants. -/
theorem five_of_six : calls 3 14 (costs 3 14 table.prices table.code) []
    [.app 14 [.c 1, .c 1, .c 1, .c 2, .c 2, .n 0, .n 0] 3, mul (.n 4) (.n 0)] 4 [] = { M := 1 } := by decide +kernel

/-- An open function without a price and an unknown name cost nothing. -/
theorem free : table.cost "fe_cmov" = {} ∧ table.cost "absent" = {} := by decide +kernel

theorem lengths : table.lengths "0" = some (4, 1) ∧ table.lengths "fe_cmov" = none ∧ table.lengths "absent" = none := by
  decide +kernel

theorem straight_cases : let a := Atom.n 0
    [Stmt.sel a [a], .op .mux a a a, .op .tzcnt a a a, .op .lzcnt a a a].all (!straight ·) ∧
      [Stmt.op .add a a a, .op (.tern 202) a a a, .cat [], .app 0 [a] 1, .assert a].all straight := by decide +kernel

end HashToGroup.Code.Cases
