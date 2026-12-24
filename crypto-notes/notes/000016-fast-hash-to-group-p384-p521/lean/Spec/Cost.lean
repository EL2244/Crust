import Spec.Program

/-! # Counting operations in the text -/
namespace HashToGroup.Code
open Isa

/-- Products, squares, products by constants and by small integers, sums and differences; squares and products inside
powers; symbols, inversions, inversions with a symbol; runs of squarings whose length depends on the input. -/
structure Cost where (M S C k a s m L I G secret : ℕ := 0)
  deriving DecidableEq, Repr

instance : Add Cost :=
  ⟨fun x y => ⟨x.M + y.M, x.S + y.S, x.C + y.C, x.k + y.k, x.a + y.a, x.s + y.s, x.m + y.m, x.L + y.L, x.I + y.I, x.G + y.G,
    x.secret + y.secret⟩⟩

/-- A word of a constant, of a selection between constants, or one that depends on the input otherwise. -/
inductive Operand | known (n : ℕ) | chosen | data
  deriving DecidableEq

abbrev Operands := List Operand

variable (B : Build)

def fixed (x : Operands) (o n : ℕ) : Bool := ((x.drop o).take n).all (· ≠ .data)

def squarings (each : ℕ) : Operand → Cost
  | .known n => { s := each * n }
  | _ => { secret := 1 }

def Build.id (f : String) : ℕ := B.names.idxOf s!"p{B.curve}_{f}"
def Build.libId (f : String) : ℕ := B.names.idxOf s!"fastp{B.curve}_{f}_{B.suffix}"

/-- The price of the open routines, and of three functions of field.h that are counted apart. -/
def Build.prices : List (ℕ × (Operands → Cost)) := [
  (B.libId "fe_mul", fun x => if fixed x 0 B.n || fixed x B.n B.n then { C := 1 } else { M := 1 }),
  (B.libId "fe_sqr", fun _ => { S := 1 }), (B.libId "fe_add", fun _ => { a := 1 }), (B.libId "fe_sub", fun _ => { a := 1 }),
  (B.id "is_square", fun _ => { L := 1 }), (B.id "is_square2", fun _ => { L := 2 }),
  (B.id "invert_is_square", fun _ => { G := 1 }), (B.id "run_sqr", fun x => squarings 1 (x.getD B.n .data)),
  (B.id "pair_run_sqr", fun x => squarings 2 (x.getD B.pair .data)), (B.id "pair_mul", fun _ => { m := 2 }),
  (B.id "fe_chain_mul", fun _ => { m := 1 }), (B.id "fe_mul_small", fun _ => { k := 1 }),
  (B.id "fe_inv", fun _ => { I := 1 })]

/-- The sum over the calls of a body whose nodes begin at i. A selection between two constants counts as a constant;
`chosen` lists where such selections begin. -/
def calls (n cmov : ℕ) (cost : List (Operands → Cost)) (x : Operands) : List Stmt → ℕ → List ℕ → Cost
  | [], _, _ => {}
  | .app g args k :: r, i, chosen =>
    let v : Operands := args.map fun
      | .c w => .known w.toNat
      | .n j => if chosen.any fun s => s ≤ j ∧ j < s + n then .chosen else x.getD j .data
    cost.getD g (fun _ => {}) v +
      calls n cmov cost x r (i + k) (if g = cmov ∧ fixed v 0 (2 * n) then i :: chosen else chosen)
  | s :: r, i, chosen => calls n cmov cost x r (i + s.width) chosen

/-- The cost of each function of a table, in order: its price, or the sum over its calls. -/
def costs (n cmov : ℕ) (price : List (ℕ × (Operands → Cost))) (t : List (Option Fn)) : List (Operands → Cost) :=
  t.zipIdx.foldl (fun cost (f, i) => cost ++ [(price.lookup i).getD fun x => f.elim {} fun f => calls n cmov cost x f.body f.nIn []]) []

def Build.cost (f : String) : Cost :=
  (costs B.n (B.id "fe_cmov") B.prices B.code).getD (B.id f) (fun _ => {}) []

/-- The numbers of words that a function takes and gives. -/
def Build.lengths (f : String) : Option (ℕ × ℕ) := (B.code[B.id f]?).join.map fun g => (g.nIn, g.outs.length)

/-- No statement chooses by data: no merged branch, no look-up at an index from data, no count of zeros. -/
def straight : Stmt → Bool
  | .sel .. | .op .mux .. | .op .tzcnt .. | .op .lzcnt .. => false
  | _ => true

end HashToGroup.Code
