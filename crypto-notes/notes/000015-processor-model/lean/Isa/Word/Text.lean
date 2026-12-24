import Lean
import Isa.Source
import Isa.Word.Encode
/-!
# A text form of word functions

`fn_table name from "file"` reads a file of functions (path relative to the including source file) and
defines `name.<function> : Fn`, `name.<function>.id : Nat` and `name : List (Option Fn)`.
-/
namespace Isa.Word
open Isa Lean Elab Command

def hexDigits (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def atomText : Atom → String
  | .c v => "0x" ++ hexDigits v.toNat
  | .n i => s!"n{i}"

def opNames : List (String × Op) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("umulh", .umulh), ("smulh", .smulh), ("adc", .adc), ("sbb", .sbb),
   ("and", .and), ("or", .or), ("xor", .xor), ("shl", .shl), ("shr", .shr), ("sar", .sar), ("rol", .rol),
   ("eqz", .eqz), ("ltu", .ltu), ("lts", .lts), ("mux", .mux), ("mul52lo", .mul52lo), ("mul52hi", .mul52hi),
   ("mul32u", .mul32u), ("mul32s", .mul32s), ("pdep", .pdep), ("pext", .pext), ("lzcnt", .lzcnt),
   ("tzcnt", .tzcnt), ("popcnt", .popcnt), ("fma00", .fma false false), ("fma01", .fma false true),
   ("fma10", .fma true false), ("fma11", .fma true true), ("fmaOk00", .fmaOk false false),
   ("fmaOk01", .fmaOk false true), ("fmaOk10", .fmaOk true false), ("fmaOk11", .fmaOk true true),
   ("cvtI2F", .cvtI2F), ("cvtF2I", .cvtF2I), ("cvtF2IOk", .cvtF2IOk), ("div2", .div2), ("rem2", .rem2),
   ("clmulLo", .clmulLo), ("clmulHi", .clmulHi), ("sbox", .sbox false), ("sboxInv", .sbox true), ("mixColumn", .mixColumn false), ("mixColumnInv", .mixColumn true)]

def opText : Op → String
  | .carry w => s!"carry:{w}" | .borrow w => s!"borrow:{w}"
  | .ovfAdd w => s!"ovfAdd:{w}" | .ovfSub w => s!"ovfSub:{w}"
  | .tern i => s!"tern:{i}" | .ext l n => s!"ext:{l}:{n}" | .sext w => s!"sext:{w}" | .freduce m => s!"freduce:{m}" | .freduceOk m => s!"freduceOk:{m}"
  | o => match opNames.find? (·.2 == o) with
    | some p => p.1
    | none => s!"?{repr o}"

def stmtText : Stmt → String
  | .op o a b c => s!"op {opText o} {atomText a} {atomText b} {atomText c}"
  | .cat l => "cat" ++ String.join (l.map fun s => s!" {atomText s.src}:{s.lo}:{s.len}")
  | .sel x alts => s!"sel {atomText x}" ++ String.join (alts.map fun a => " " ++ atomText a)
  | .app f args k => s!"app {f} {k}" ++ String.join (args.map fun a => " " ++ atomText a)
  | .assert a => s!"assert {atomText a}"

def fnText (id : Nat) (name : String) (f : Fn) : String :=
  s!"fn {id} {name} {f.nIn}\n" ++ String.join (f.body.map fun s => stmtText s ++ "\n") ++
    "outs" ++ String.join (f.outs.map fun a => " " ++ atomText a) ++ "\nend\n"

def parseHex (s : String) : Option Nat :=
  s.toList.foldlM (fun acc ch =>
    if ch.isDigit then some (16 * acc + (ch.toNat - 48))
    else if 'a' ≤ ch ∧ ch ≤ 'f' then some (16 * acc + (ch.toNat - 87)) else none) 0

def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"number expected: {s}"

def parseAtom (s : String) : Except String Atom :=
  if s.startsWith "0x" then
    match parseHex (s.drop 2).toString with
    | some v => if v < 2 ^ 64 then pure (.c (BitVec.ofNat 64 v)) else throw s!"constant too large: {s}"
    | none => throw s!"bad constant: {s}"
  else if s.startsWith "n" then .n <$> parseNat (s.drop 1).toString
  else throw s!"bad atom: {s}"

def parseOp (s : String) : Except String Op := do
  match s.splitOn ":" with
  | [n] => match opNames.lookup n with
    | some o => pure o
    | none => throw s!"unknown operation {s}"
  | ["carry", w] => .carry <$> parseNat w
  | ["borrow", w] => .borrow <$> parseNat w
  | ["ovfAdd", w] => .ovfAdd <$> parseNat w
  | ["ovfSub", w] => .ovfSub <$> parseNat w
  | ["tern", w] => .tern <$> parseNat w
  | ["sext", w] => .sext <$> parseNat w
  | ["freduceOk", w] => .freduceOk <$> parseNat w
  | ["freduce", w] => .freduce <$> parseNat w
  | ["ext", l, n] => pure (.ext (← parseNat l) (← parseNat n))
  | _ => throw s!"unknown operation {s}"

def parseSlice (s : String) : Except String Slice := do
  match s.splitOn ":" with
  | [a, l, n] => pure ⟨← parseAtom a, ← parseNat l, ← parseNat n⟩
  | _ => throw s!"bad slice: {s}"

def parseStmt : List String → Except String Stmt
  | "op" :: o :: as => do
      let as ← as.mapM parseAtom
      if as.length > 3 then throw "too many arguments"
      pure (.op (← parseOp o) (as.getD 0 (.c 0)) (as.getD 1 (.c 0)) (as.getD 2 (.c 0)))
  | "cat" :: l => .cat <$> l.mapM parseSlice
  | "sel" :: x :: alts => do pure (.sel (← parseAtom x) (← alts.mapM parseAtom))
  | "app" :: f :: k :: as => do pure (.app (← parseNat f) (← as.mapM parseAtom) (← parseNat k))
  | ["assert", a] => .assert <$> parseAtom a
  | l => throw s!"bad statement: {l}"

/-- The functions of a file in order of their numbers; `none` for one that is defined elsewhere. -/
def parseTable (text : String) : Except String (Array (String × Option Fn)) := do
  let mut res : Array (String × Option Fn) := #[]
  let mut cur : Option (String × Nat) := none
  let mut body : Array Stmt := #[]
  let mut outs : List Atom := []
  for line in text.splitOn "\n" do
    let ws := (line.splitOn " ").filter (· ≠ "")
    match ws, cur with
    | [], _ => pure ()
    | "#" :: _, _ => pure ()
    | ["extern", id, name], none =>
        if (← parseNat id) ≠ res.size then throw s!"{name}: number out of order"
        res := res.push (name, none)
    | ["fn", id, name, k], none =>
        if (← parseNat id) ≠ res.size then throw s!"{name}: number out of order"
        cur := some (name, ← parseNat k); body := #[]; outs := []
    | "outs" :: as, some _ => outs ← as.mapM parseAtom
    | ["end"], some (name, k) =>
        res := res.push (name, some ⟨k, body.toList, outs⟩); cur := none
    | ws, some _ => body := body.push (← parseStmt ws)
    | ws, none => throw s!"unexpected line: {ws}"
  if cur.isSome then throw "missing end"
  pure res

deriving instance ToExpr for Op

def wordExpr (v : W) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit v.toNat)

def atomExpr : Atom → Expr
  | .c v => mkApp (mkConst ``Atom.c) (wordExpr v)
  | .n i => mkApp (mkConst ``Atom.n) (mkRawNatLit i)

def listExpr (ty : Expr) (l : List Expr) (tail : Expr := mkApp (mkConst ``List.nil [0]) ty) : Expr :=
  l.foldr (fun e r => mkApp3 (mkConst ``List.cons [0]) ty e r) tail

def atomsExpr (l : List Atom) : Expr := listExpr (mkConst ``Atom) (l.map atomExpr)

def stmtExpr : Stmt → Expr
  | .op o a b c => mkApp4 (mkConst ``Stmt.op) (toExpr o) (atomExpr a) (atomExpr b) (atomExpr c)
  | .cat l => mkApp (mkConst ``Stmt.cat) (listExpr (mkConst ``Slice) (l.map fun s =>
      mkApp3 (mkConst ``Slice.mk) (atomExpr s.src) (mkRawNatLit s.lo) (mkRawNatLit s.len)))
  | .sel x alts => mkApp2 (mkConst ``Stmt.sel) (atomExpr x) (atomsExpr alts)
  | .app f args k => mkApp3 (mkConst ``Stmt.app) (mkRawNatLit f) (atomsExpr args) (mkRawNatLit k)
  | .assert a => mkApp (mkConst ``Stmt.assert) (atomExpr a)

def addDef (name : Name) (ty val : Expr) : CoreM Unit :=
  withOptions (maxRecDepth.set · 100000) <| withTheReader Core.Context ({ · with maxRecDepth := 100000 }) <|
  addAndCompile <| .defnDecl
    { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

/-- Defines `name := val` and has compiled code use `fast`, which the kernel finds equal to it. -/
def addDefVia (name : Name) (ty val fast : Expr) : CoreM Unit := do
  addDecl <| .defnDecl { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }
  addDef (name ++ `packed) ty fast
  addDecl <| .thmDecl
    { name := name ++ `eq_packed, levelParams := [],
      type := mkApp3 (mkConst ``Eq [1]) ty (mkConst name) (mkConst (name ++ `packed)),
      value := mkApp2 (mkConst ``Eq.refl [1]) ty (mkConst name) }
  Compiler.CSimp.add (name ++ `eq_packed) .global

def packedStmts (l : List Stmt) (tail : Expr) : Expr :=
  let ops := (l.filterMap fun | .op o .. => some o | _ => none).eraseDups
  mkApp5 (mkConst ``unpackStmtsR) (toExpr ops) (mkRawNatLit (packFields (l.flatMap (packStmt ops)))) tail
    (mkRawNatLit l.length) (mkRawNatLit 0)

def packedAtoms (l : List Atom) : Expr :=
  mkApp3 (mkConst ``unpackAtomsR) (mkRawNatLit (packFields (l.map packAtom))) (mkRawNatLit l.length) (mkRawNatLit 0)

/-- Pieces of at most 128 statements and, unless one statement is longer, 1500 atoms. -/
def pieces (l : List Stmt) : Array (List Stmt) := Id.run do
  let mut res := #[]
  let mut cur := #[]
  let mut size := 0
  for s in l do
    let n := s.atoms.length
    if cur.size = 128 ∨ (cur.size > 0 ∧ size + n > 1500) then
      res := res.push cur.toList; cur := #[]; size := 0
    cur := cur.push s; size := size + n
  pure (res.push cur.toList)

/-- Defines `name : Fn`; a long body is cut into pieces, each of which continues with the next. -/
def addFn (name : Name) (f : Fn) : CoreM Unit := do
  let ty := mkConst ``Stmt
  let lty := mkApp (mkConst ``List [0]) ty
  let ps := pieces f.body
  let mut tail := mkApp (mkConst ``List.nil [0]) ty
  let mut fast := tail
  for j in [0:ps.size] do
    let i := ps.size - 1 - j
    let e := listExpr ty (ps[i]!.map stmtExpr) tail
    if ps.size = 1 then
      fast := packedStmts ps[i]! tail
      tail := e
    else
      let nm := name ++ Name.mkSimple s!"part{i}"
      addDefVia nm lty e (packedStmts ps[i]! tail)
      tail := mkConst nm
      fast := tail
  let fn := mkApp3 (mkConst ``Fn.mk) (mkRawNatLit f.nIn)
  addDefVia name (mkConst ``Fn) (fn tail (atomsExpr f.outs)) (fn fast (packedAtoms f.outs))

/-- Defines the functions of a table, their numbers, and the table. -/
def addTable (base : Name) (t : Array (String × Option Fn)) : CoreM Unit := do
  let fty := mkConst ``Fn
  let mut es : Array Expr := #[]
  for h : i in [0:t.size] do
    let nm := base ++ Name.mkSimple t[i].1
    match t[i].2 with
    | some f =>
        addFn nm f
        es := es.push (mkApp2 (mkConst ``Option.some [0]) fty (mkConst nm))
    | none => es := es.push (mkApp (mkConst ``Option.none [0]) fty)
    addDef (nm ++ `id) (mkConst ``Nat) (mkRawNatLit i)
  let oty := mkApp (mkConst ``Option [0]) fty
  addDef base (mkApp (mkConst ``List [0]) oty) (listExpr oty es.toList)

elab "fn_table " name:ident " from " file:str : command => do
  let text ← Isa.readSource file.getString
  let base := (← getCurrNamespace) ++ name.getId
  match parseTable text with
  | .error e => throwError e
  | .ok t => liftCoreM do
    let fty := mkConst ``Fn
    let mut es : Array Expr := #[]
    for h : i in [0:t.size] do
      let nm := base ++ Name.mkSimple t[i].1
      match t[i].2 with
      | some f =>
          addFn nm f
          es := es.push (mkApp2 (mkConst ``Option.some [0]) fty (mkConst nm))
      | none => es := es.push (mkApp (mkConst ``Option.none [0]) fty)
      addDef (nm ++ `id) (mkConst ``Nat) (mkRawNatLit i)
    let oty := mkApp (mkConst ``Option [0]) fty
    addDef base (mkApp (mkConst ``List [0]) oty) (listExpr oty es.toList)

end Isa.Word
