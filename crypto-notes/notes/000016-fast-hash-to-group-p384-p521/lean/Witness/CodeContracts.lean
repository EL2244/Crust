import Witness.CodeFormats

/-! # The contracts, clause by clause

Each clause is evaluated at an input x, for a routine that answers y. It has to hold if y is right or x is outside
what the routine takes, and to fail otherwise. The field has 23 elements, or 2⁶⁴ + 13 where a second word has to count. -/
namespace HashToGroup.Code.Cases
open Standards Isa
open NistP.Shell (word)

set_option synthInstance.maxSize 512

/-- The routine `f` answers y. -/
def lib (f : String) (y : List W) : Calls := routines [("fastp1_" ++ f ++ "_toy", fun _ => y)]
def own (f : String) (y : List W) : Calls := routines [("p1_" ++ f, fun _ => y)]

abbrev wide := 2 ^ 64 + 13
/-- An answer that no clause accepts. -/
abbrev junk : List W := [99, 0, 99, 0, 99]

/-! ## The field routines -/

theorem library_mul : Sorts (fun (x, y) => Clause fun h : Library toy (lib "fe_mul" y) 23 => h.mul x)
    [(el 8 5 ++ el 8 6, el 1 7), (el 9 5 ++ el 8 6, junk), (el 8 5 ++ el 9 6, junk)]
    [(el 8 5 ++ el 8 6, el 2 7), (el 8 5 ++ el 8 6, el 1 8)] := by decide +kernel

theorem library_sqr : Sorts (fun (x, y) => Clause fun h : Library toy (lib "fe_sqr" y) 23 => h.sqr x)
    [(el 8 5, el 1 2), (el 9 5, junk)] [(el 8 5, el 2 2), (el 8 5, el 1 3)] := by decide +kernel

theorem library_add : Sorts (fun (i, j, x, y) => Clause fun h : Library toy (lib "fe_add" y) 23 => h.add x i j)
    [(3, 5, el 3 5 ++ el 5 6, el 8 11), (3, 5, el 4 5 ++ el 5 6, junk), (3, 5, el 3 5 ++ el 6 6, junk), (31, 33, [], junk)]
    [(3, 5, el 3 5 ++ el 5 6, el 9 11), (3, 5, el 3 5 ++ el 5 6, el 8 12), (31, 32, [], junk), (32, 31, [], junk)] := by
  decide +kernel

theorem library_diff : Sorts (fun (i, x, y) => Clause fun h : Library toy (lib "fe_sub" y) 23 => h.diff x i)
    [(3, el 3 5 ++ el 1 6, el 5 22), (3, el 4 5 ++ el 1 6, junk), (3, el 3 5 ++ el 2 6, junk), (62, [], junk)]
    [(3, el 3 5 ++ el 1 6, el 6 22), (3, el 3 5 ++ el 1 6, el 5 1), (61, [], junk)] := by decide +kernel

theorem library_is_zero : Sorts (fun (x, y) => Clause fun h : Library toy (lib "fe_is_zero" y) 23 => h.is_zero x)
    [(el 8 0, [ones]), (el 8 5, [0]), (el 9 0, junk)] [(el 8 0, [0]), (el 8 5, [ones]), (el 8 0, [1])] := by decide +kernel

theorem library_to_words : Sorts (fun (r, f, x, y) => Clause fun h : Library (toy r) (lib f y) 23 => h.to_words x)
    [(3, "fe_to_words", el 8 5, [5]), (64, "fe_tighten", [5], [5]), (3, "fe_to_words", el 9 5, junk)]
    [(3, "fe_to_words", el 8 5, [28]), (3, "fe_tighten", el 8 5, [5]), (64, "fe_to_words", [5], [5])] := by decide +kernel

/-- The bits above those of p are dropped. -/
theorem library_from_words : Sorts (fun (x, y) => Clause fun h : Library toy (lib "fe_from_words" y) 23 => h.from_words x)
      [([98], el 1 2), ([100], junk)] [([98], el 2 2), ([98], el 1 6)] ∧
    Clause fun h : Library toy (lib "fe_from_words" [1, 2 ^ 61 + 1]) wide => h.from_words [9, 1] := by decide +kernel

theorem library_from_bytes :
    Sorts (fun (b, y) => Clause fun h : Library (toy 3 9) (lib "words_from_bytes" y) 23 => h.from_bytes [1, 0, 0, 0, 0, 0, 0, 0, 7, 9] b)
      [([1, 0, 0, 0, 0, 0, 0, 0, 7], [7, 1]), ([1, 0, 0, 0, 0, 0, 0, 0, 8], junk)]
      [([1, 0, 0, 0, 0, 0, 0, 0, 7], [7]), ([1, 0, 0, 0, 0, 0, 0, 0, 7], [1, 7])] := by decide +kernel

theorem library_to_bytes :
    Sorts (fun (x, y) => Clause fun h : Library (toy 3 9) (lib "words_to_bytes" y) 23 => h.to_bytes x #v[1, 0, 0, 0, 0, 0, 0, 0, 7])
      [([7, 1, ones], [1, 0, 0, 0, 0, 0, 0, 0, 7, 9]), ([7, 1, 0], junk), ([8, 1, ones], junk)]
      [([7, 1, ones], [7, 0, 0, 0, 0, 0, 0, 0, 1]), ([7, 1, ones], [1, 0, 0, 0, 0, 0, 0, 0, 0x107])] := by decide +kernel

/-! ## The symbol: 2 is a square and 5 is not -/

theorem symbols_one : Sorts (fun (x, y) => Clause fun h : Symbols toy (own "is_square" y) 23 => h.one x)
      [([2], [ones]), ([5], [0]), ([0], [0]), ([0], [ones]), ([23], junk)]
      [([2], [0]), ([5], [ones]), ([1], [0]), ([0], [1]), ([22], junk)] ∧
    Sorts (fun x => Clause fun h : Symbols toy (own "is_square" junk) wide => h.one x) [[13, 1]] [[12, 1]] := by decide +kernel

theorem symbols_two : Sorts (fun (x, y) => Clause fun h : Symbols toy (own "is_square2" y) 23 => h.two x)
      [([2, 0, 5], [ones, 0, 1]), ([0, 0, 0], [0, ones]), ([23, 0, 5], junk), ([2, 0, 23], junk)]
      [([2, 0, 5], [0, 0]), ([2, 0, 5], [ones, ones]), ([1, 0, 0], [0, 0]), ([0, 0, 0], [0, 1]), ([22, 0, 0], junk),
        ([0, 0, 22], junk)] ∧
    Sorts (fun x => Clause fun h : Symbols toy (own "is_square2" junk) wide => h.two x) [[13, 1], [0, 0, 13, 1]] [[12, 1, 12, 1]] := by
  decide +kernel

theorem symbols_two_at : Sorts (fun i => Clause fun (h : Symbols toy (own "is_square2" junk) 23) a b => h.two [] a b i) [1, 2, 4] [0] := by
  decide +kernel

theorem symbols_inv : Sorts (fun (x, y) => Clause fun h : Symbols toy (own "invert_is_square" y) 23 => h.inv x)
      [([2], [12, 0, ones]), ([5], [14, 0, 0]), ([0], [7, 0, 0]), ([0], [7, 0, ones]), ([23], junk)]
      [([2], [12, 0, 0]), ([2], [13, 0, ones]), ([2], [2, 0, ones]), ([2], [35, 0, ones]), ([1], [1, 0, 0]), ([0], [23, 0, 0]),
        ([0], [7, 0, 1]), ([22], junk)] ∧
    Sorts (fun x => Premise fun h : Symbols toy (own "" []) wide => h.inv x) [[12, 1]] [[13, 1]] := by decide +kernel

/-! ## Runs -/

/-- A pair is its magnitude and two values. -/
abbrev pairs : Pairs 23 where
  mag m x := (word x 0).toNat ≤ m
  mono := Nat.le_trans
  value x := (.ofNat 23 (word x 1).toNat, .ofNat 23 (word x 2).toNat)

theorem runs_sqr : Sorts (fun (x, k, y) => Clause fun h : Runs toy (own "run_sqr" y) pairs => h.sqr x k)
    [(el 1 10 ++ [2], 2, el 3 18), (el 2 5 ++ [2], 2, junk), (el 1 5 ++ [2], 3, junk), (el 1 5 ++ [0], 0, junk),
      (el 1 5 ++ [1025], 1025, junk)]
    [(el 1 10 ++ [2], 2, el 4 18), (el 1 10 ++ [2], 2, el 3 10), (el 1 5 ++ [1], 1, junk), (el 1 5 ++ [1024], 1024, junk)] := by
  decide +kernel

theorem runs_load : Sorts (fun (x, y) => Clause fun h : Runs toy (own "pair_load" y) pairs => h.load x)
    [(el 8 5 ++ el 8 6, [1, 5, 6]), (el 9 5 ++ el 8 6, junk), (el 8 5 ++ el 9 6, junk)]
    [(el 8 5 ++ el 8 6, [2, 5, 6]), (el 8 5 ++ el 8 6, [1, 6, 5])] := by decide +kernel

theorem runs_store : Sorts (fun (x, y) => Clause fun h : Runs toy (own "pair_store" y) pairs => h.store x)
    [([3, 5, 6], el 3 5 ++ el 3 6), ([4, 5, 6], junk)]
    [([3, 5, 6], el 4 5 ++ el 3 6), ([3, 5, 6], el 3 5 ++ el 4 6), ([3, 5, 6], el 3 6 ++ el 3 6), ([3, 5, 6], el 3 5 ++ el 3 5)] := by
  decide +kernel

theorem runs_mul : Sorts (fun (x, y) => Clause fun h : Runs toy (own "pair_mul" y) pairs => h.mul x)
    [([3, 5, 6, 3, 8, 9], [1, 17, 8]), ([4, 5, 6, 3, 8, 9], junk), ([3, 5, 6, 4, 8, 9], junk)]
    [([3, 5, 6, 3, 8, 9], [2, 17, 8]), ([3, 5, 6, 3, 8, 9], [1, 8, 17])] := by decide +kernel

theorem runs_sqr2 : Sorts (fun (x, y) => Clause fun h : Runs toy (own "pair_run_sqr" y) pairs => h.sqr2 x 2)
    [([1, 10, 7, 2], [3, 18, 9]), ([2, 5, 7, 2], junk), ([1, 5, 7, 3], junk)]
    [([1, 10, 7, 2], [4, 18, 9]), ([1, 10, 7, 2], [3, 9, 18])] := by decide +kernel

theorem runs_sqr2_counts : Sorts (fun k => Clause fun h : Runs toy (own "pair_run_sqr" junk) pairs => h.sqr2 [1, 5, 7, .ofNat 64 k] k)
    [0, 1025] [1, 1024] := by decide +kernel

/-! ## Each clause, for all inputs, refuses routines that answer `junk` -/

abbrev broken : Calls := ⟨fun _ _ => junk, fun _ _ => True⟩

macro "refuse " x:term:max* : term => `(fun h => absurd (h $x*) (by decide +kernel))

theorem library_refuses :
    (¬Clause fun h : Library toy broken 23 => h.mul) ∧ (¬Clause fun h : Library toy broken 23 => h.sqr) ∧
    (¬Clause fun h : Library toy broken 23 => h.add) ∧ (¬Clause fun h : Library toy broken 23 => h.diff) ∧
    (¬Clause fun h : Library toy broken 23 => h.is_zero) ∧ (¬Clause fun h : Library toy broken 23 => h.to_words) ∧
    (¬Clause fun h : Library toy broken 23 => h.from_words) ∧
    (¬Clause fun h : Library toy broken 23 => h.from_bytes) ∧ ¬Clause fun h : Library toy broken 23 => h.to_bytes :=
  ⟨refuse [], refuse [], refuse [] 0 0, refuse [] 0, refuse [], refuse [], refuse [],
    refuse [] [0], refuse [0, 0, ones] #v[0]⟩

theorem symbols_refuses : (¬Clause fun h : Symbols toy broken 23 => h.one) ∧ (¬Clause fun h : Symbols toy broken 23 => h.two) ∧
    ¬Clause fun h : Symbols toy broken 23 => h.inv :=
  ⟨refuse [], refuse [], refuse []⟩

theorem runs_refuses : (¬Clause fun h : Runs toy broken pairs => h.sqr) ∧ (¬Clause fun h : Runs toy broken pairs => h.load) ∧
    (¬Clause fun h : Runs toy broken pairs => h.store) ∧ (¬Clause fun h : Runs toy broken pairs => h.mul) ∧
    ¬Clause fun h : Runs toy broken pairs => h.sqr2 :=
  ⟨refuse [0, 0, 1] 1, refuse [], refuse [], refuse [], refuse [0, 0, 0, 1] 1⟩

end HashToGroup.Code.Cases
