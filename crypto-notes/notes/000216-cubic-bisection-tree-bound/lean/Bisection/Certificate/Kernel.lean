import Lean.Elab.Command
import Lean.Meta.Eval

/-! # Computing in the kernel

Lean's kernel evaluates lazily, and it remembers every value until it has finished a declaration. So it needs no arrays,
but a long computation has to be cut into many declarations, with stored tables between them. The tables are too large
to ship, so Lean's interpreter computes them when the project is built. Nothing that the interpreter does is trusted. -/

namespace Bisection.Certificate

variable {α β : Type}

/-- `List.foldr`, in the form that the kernel runs fastest. -/
noncomputable def fold (f : α → β → β) (b : β) (l : List α) : β := List.rec b (fun a _ rest => f a rest) l

def foldCompiled (f : α → β → β) (b : β) (l : List α) : β := l.foldr f b

@[csimp] theorem fold_eq_foldCompiled : @fold = @foldCompiled := by
  funext α β f b l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a) ih

/-- The sum of `f` over a list. -/
def sumOver (l : List α) (f : α → Nat) : Nat := fold (fun a rest => (f a).add rest) 0 l

/-- The entry `n` of a list. Since the kernel remembers the way to the entry before it, this takes one step. -/
noncomputable def nth (l : List α) (n : Nat) (default : α) : α :=
  (Nat.rec l (fun _ rest => rest.tail) n : List α).headD default

def nthCompiled (l : List α) (n : Nat) (default : α) : α := l.getD n default

@[csimp] theorem nth_eq_nthCompiled : @nth = @nthCompiled := by
  funext α l n default
  have drop : (Nat.rec l (fun _ rest => rest.tail) n : List α) = l.drop n := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg List.tail ih).trans List.tail_drop
  simp [nth, nthCompiled, drop]

/-- This is `f n`. The kernel first finds the numeral for `n`, and so recognizes a value that it has seen before. -/
@[inline] def force (n : Nat) (f : Nat → α) : α := Nat.casesOn n.succ (f 0) f

/-- A sequence of large numbers, each of which is computed at most once, when it is needed. -/
structure Rows where
  row : Nat → Nat
  /-- Without a second field the compiler would take this for a function, and compute it anew for each row. -/
  unit : Unit := ()

def Rows.of (f : Nat → Nat) : Rows := { row := f }

/-- The interpreter has to be told to remember the rows. -/
@[noinline] def Rows.ofCompiled (f : Nat → Nat) : Rows :=
  let rows := Array.ofFn fun i : Fin 1024 => Thunk.mk fun _ => f i
  { row i := if h : i < rows.size then rows[i].get else f i }

@[csimp] theorem Rows.of_eq_ofCompiled : @Rows.of = @Rows.ofCompiled := by
  funext f
  simp [Rows.of, Rows.ofCompiled, Thunk.get]

/-! ## Stored tables -/

/-- Lists of numerals. -/
abbrev Stored : Type := List (List Nat)

open Lean Elab Command Meta

private partial def entries (e : Expr) : List Expr :=
  if e.isAppOfArity ``List.cons 3 then e.appFn!.appArg! :: entries e.appArg! else []

private def listOf (type : Expr) (entries : List Expr) : Expr :=
  entries.foldr (mkApp3 (.const ``List.cons [0]) type) (mkApp (.const ``List.nil [0]) type)

/-- The kernel hashes a numeral by its lowest bits, which are zero in most rows. So we put a tag there. -/
private def tagged (n : Nat) : Expr :=
  if n < 2 ^ 64 then mkRawNatLit n
  else mkApp2 (.const ``Nat.shiftRight []) (mkRawNatLit (n <<< 64 + n % (2 ^ 61 - 1))) (mkRawNatLit 64)

private def untagged (e : Expr) : Nat := e.rawNatLit?.getD (e.appFn!.appArg!.rawNatLit?.get! >>> 64)

/-- Runs a term in the interpreter. The stored tables in it have no compiled form, so they are passed as data. -/
private unsafe def interpret (α : Type) (e : Expr) : MetaM α := do
  let data ← IO.mkRef ([] : List Stored)
  withLocalDeclD `data (toTypeExpr (List Stored)) fun x => do
    let e ← Core.transform e fun e => do
      let .const name _ := e | return .continue
      unless isNoncomputable (← getEnv) name do return .done e
      let info ← getConstInfo name
      unless info.type.isConstOf ``Stored do return .visit info.value!
      let table := (entries info.value!).map fun list => (entries list).map untagged
      let index ← data.modifyGet fun l => (l.length, l ++ [table])
      return .done (mkApp4 (.const ``nth []) info.type x (toExpr index) (toExpr ([] : Stored)))
    let f ← mkLambdaFVars #[x] e
    return (← evalExpr (List Stored → α) (← inferType f) f) (← data.get)

/-- `store t := e` defines `t : Stored` as the numerals that the interpreter finds for `e`. It proves nothing. -/
elab doc:(docComment)? "store " name:ident " := " e:term : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ name.getId
  let type := Expr.const ``Stored []
  let table ← unsafe interpret Stored (← Term.elabTermAndSynthesize e type)
  let value := listOf (toTypeExpr (List Nat)) (table.map fun list => listOf (toTypeExpr Nat) (list.map tagged))
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .opaque, safety := .safe })
  modifyEnv (addNoncomputable · name)
  setIrreducibleAttribute name
  doc.forM fun doc => do addDocStringCore name (← getDocStringText doc)

end Bisection.Certificate
