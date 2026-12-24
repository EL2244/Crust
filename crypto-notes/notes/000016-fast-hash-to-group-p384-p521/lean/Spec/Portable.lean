import Spec.Program
import Spec.Symbol
import Spec.SymbolText
import Gen.P384Runs
import Gen.P521Runs
import Gen.Field

/-! # The portable build

`Field.code` is code/c/field/portable.c as read. -/
namespace HashToGroup.Code
open Isa NistP.Word Isa.Word

/-- The field routines with their numbers in this table. -/
def portable384 : List (String × ℕ) :=
  open Field.code in
  [("fe_mul", fastp384_fe_mul_portable.id), ("fe_sqr", fastp384_fe_sqr_portable.id),
   ("fe_add", fastp384_fe_add_portable.id), ("fe_sub", fastp384_fe_sub_portable.id),
   ("fe_is_zero", fastp384_fe_is_zero_portable.id), ("fe_tighten", fastp384_fe_tighten_portable.id),
   ("fe_from_words", fastp384_fe_from_words_portable.id),
   ("words_from_bytes", fastp384_words_from_bytes_portable.id), ("words_to_bytes", fastp384_words_to_bytes_portable.id)]
def portable521 : List (String × ℕ) :=
  open Field.code in
  [("fe_mul", fastp521_fe_mul_portable.id), ("fe_sqr", fastp521_fe_sqr_portable.id),
   ("fe_add", fastp521_fe_add_portable.id), ("fe_sub", fastp521_fe_sub_portable.id),
   ("fe_is_zero", fastp521_fe_is_zero_portable.id), ("fe_to_words", fastp521_fe_to_words_portable.id),
   ("fe_from_words", fastp521_fe_from_words_portable.id),
   ("words_from_bytes", fastp521_words_from_bytes_portable.id), ("words_to_bytes", fastp521_words_to_bytes_portable.id)]

/-- `F` takes the field routines from `G`. -/
def Takes (B : Build) (F G : Calls) (ids : List (String × ℕ)) : Prop := ∀ e ∈ ids, B.lib F e.1 = G.fn e.2

/-- The text of code/c/runs.c, and the field routines that it calls. -/
def R384 : Build := { B384 with code := C384Runs.code, names := C384Runs.code.names }
def R521 : Build := { B521 with code := C521Runs.code, names := C521Runs.code.names }
def inRuns384 : List (String × ℕ) :=
  open Field.code in
  [("fe_mul", fastp384_fe_mul_portable.id), ("fe_sqr", fastp384_fe_sqr_portable.id), ("fe_tighten", fastp384_fe_tighten_portable.id)]
def inRuns521 : List (String × ℕ) :=
  open Field.code in
  [("fe_mul", fastp521_fe_mul_portable.id), ("fe_sqr", fastp521_fe_sqr_portable.id), ("fe_tighten", fastp521_fe_tighten_portable.id)]

/-- The routines of symbol.c are those of its model. -/
def Models (B : Build) (F : Calls) (S : Symbol.Field) : Prop := ∀ x,
  B.own F "is_square" x = [Symbol.isSquare (B.at x 0) S] ∧
  B.own F "is_square2" x = [(Symbol.isSquare2 (B.at x 0) (B.at x 1) S).1, (Symbol.isSquare2 (B.at x 0) (B.at x 1) S).2] ∧
  B.own F "invert_is_square" x = (Symbol.invertIsSquare (B.at x 0) S).2 ++ [(Symbol.invertIsSquare (B.at x 0) S).1]

/-- They give what calls of the text of symbol.c return. -/
def Returned (B : Build) (F : Calls) : Prop := ∀ x,
  Symbol.Returns (Symbol.one s!"p{B.curve}_is_square" B.n) (B.at x 0) (B.own F "is_square" x) ∧
  Symbol.Returns (Symbol.two s!"p{B.curve}_is_square2" B.n) (B.at x 0 ++ B.at x 1) (B.own F "is_square2" x) ∧
  Symbol.Returns (Symbol.inverse s!"p{B.curve}_invert_is_square" B.n) (B.at x 0) (B.own F "invert_is_square" x)

def runs : List String := ["run_sqr", "pair_load", "pair_store", "pair_mul", "pair_run_sqr"]

/-- `F` is a meaning of the text in which the field routines and the runs are their portable C, and the symbol is its model. -/
def Portable (B R : Build) (library : Table) (ids inRuns : List (String × ℕ)) (S : Symbol.Field) (F : Calls) : Prop :=
  Implements F B.code ∧ Models B F S ∧
    ∃ G H, Implements G library ∧ Implements H R.code ∧ Takes B F G ids ∧ Takes R H G inRuns ∧
      ∀ f ∈ runs, B.own F f = R.own H f

def Portable384 : Calls → Prop := Portable B384 R384 Field.code portable384 inRuns384 Symbol.P384
def Portable521 : Calls → Prop := Portable B521 R521 Field.code portable521 inRuns521 Symbol.P521

/-- Function j of `t` exists, and each call of the routine `f` passes as many words as it reads and takes as many as it writes. -/
def Build.fits (B : Build) (f : String) (t : Table) (j : ℕ) : Bool :=
  t[j]?.join.any fun g => B.code.all (·.all (·.body.all fun
    | .app i x k => i != B.names.idxOf f || x.length == g.nIn && k == g.outs.length
    | _ => true))

/-- The functions that `Portable` joins fit their calls. -/
def Fit (B R : Build) (library : Table) (ids inRuns : List (String × ℕ)) : Prop :=
  (∀ e ∈ ids, B.fits (B.libName e.1) library e.2) ∧ (∀ e ∈ inRuns, R.fits (R.libName e.1) library e.2) ∧
    ∀ f ∈ runs, B.fits s!"p{B.curve}_{f}" R.code (R.names.idxOf s!"p{R.curve}_{f}")

end HashToGroup.Code
