import Lean.Elab.Command
import Lean.Meta.Eval
import ConcreteGap.Cut.Certificate.Program

/-!
# Making the tables

Nothing here is trusted. The interpreter plans the routes and computes the tables, which are too large to print. They enter
the environment as numerals, and the kernel then checks a few rows at a time.
-/

namespace ConcreteGap.Certificate

/-! ## Planning a route -/

/-- The slots at which some entries now lie, and the moves that brought them there. -/
structure Plan where
  places : Array Nat
  route : Table := []

namespace Plan
variable (F : Format)

/-- The mask of the slots of the selected entries. -/
def mask (P : Plan) (selected : Nat → Bool) : Nat := Id.run do
  let mut words := Array.replicate (P.places.foldl max 0 / 32 + 1) 0
  let full := (Array.range 32).map fun i => F.bothLanes <<< (F.width * i)
  for i in [0:P.places.size] do
    if selected i then words := words.modify (P.places[i]! / 32) (· ||| full[P.places[i]! % 32]!)
  return join (32 * F.width) words.size (words[·]!)

/-- The selected entries go down by `distance`, relative to the others. -/
def lower (P : Plan) (distance : Nat) (selected : Nat → Bool) : Plan :=
  let room := Nat.fold P.places.size (fun i _ r => if selected i then min r P.places[i]! else r) distance
  let down := if room < distance ∧ (2 * room < distance ∨ 16 * distance < P.places.size) then 0 else room
  { places := P.places.mapIdx fun i p => if selected i then p - down else p + (distance - down)
    route := P.route ++ [[P.mask F (!selected ·), P.mask F selected, distance - down, down]] }

/-- Each entry goes down by its own multiple of `unit`, one binary digit at a time. If the entries move closer together, then
starting with the lowest digit no two meet by mistake. If they move apart, we start with the highest. -/
def shift (P : Plan) (unit : Nat) (amounts : Array Int) (apart := false) : Plan :=
  let least := amounts.foldl min amounts[0]!
  let amounts := amounts.map fun a => (a - least).toNat
  let largest := amounts.foldl max 0
  let digits := if unit * largest = 0 then [] else List.range (largest.log2 + 1)
  (if apart then digits.reverse else digits).foldl (fun P k => P.lower F (unit * 2 ^ k) (amounts[·]!.testBit k)) P

/-- Finally all entries move together, so that the first one reaches its place. -/
def finish (P : Plan) (place : Nat) : Table :=
  if place = P.places[0]! then P.route
  else
    let up := decide (P.places[0]! < place)
    P.route ++ [[P.mask F fun _ => up, P.mask F fun _ => !up, place - P.places[0]!, P.places[0]! - place]]

end Plan

/-- A route that reverses a block whose older messages have size at most `top`. -/
def planMirror (F : Format) (s : Stage) (top : Nat) : Table :=
  let places := (Array.range (2 * s.radius + 1)).filter fun i : Nat => (s.older (i - s.radius)).natAbs ≤ top
  (Plan.shift F { places } 2 (places.map Int.ofNat)).finish F (2 * s.radius - places[0]!)

/-- A route that applies the rule to both messages of a pair. It adjusts first their difference, then the older message, and
then the stride. -/
def planRound (F : Format) (s prev : Stage) : Table :=
  let center := s.sumRadius prev + s.offsetRadius prev
  let codes := ((Array.range (2 * center + 1)).map fun i : Nat => (i - center : Int)).filter fun n =>
    (s.pairSend prev n).natAbs ≤ s.radius && (prev.newer n).natAbs ≤ 2 * prev.top + s.topOffset
  let difference n := s.difference (s.pairSend prev n)
  let P : Plan := { places := codes.map fun n => (n + center : Int).toNat }
  let P := P.shift F prev.stride (codes.map fun n => prev.difference n - difference n)
  let P := P.shift F 1 (codes.map fun n => prev.older n - prev.send (prev.older n))
  let P := P.shift F (prev.stride - s.stride) (codes.map difference)
  let P := P.shift F (s.stride - prev.stride) (codes.map (-difference ·)) (apart := true)
  P.finish F (s.pairSend prev codes[0]! + s.radius).toNat

/-- The mask of the slots whose older message has size at most `top`. -/
def Stage.comb (F : Format) (s : Stage) (top : Nat) : Nat :=
  join (F.width * s.stride) (2 * s.band + 1) fun _ => (1 <<< (F.width * (2 * top + 1)) - 1) <<< (F.width * (s.half - top))

/-! ## Commands -/

/-- The kernel's caches tell numerals apart by their lowest bits, and in a block these are zero. So a stored block is tagged
with its position. -/
def tagged (_tag x : Nat) : Nat := x

open Lean Elab Command Meta

private partial def entries (e : Expr) : List Expr :=
  if e.isAppOfArity ``List.cons 3 then e.appFn!.appArg! :: entries e.appArg! else []

private def listOf (type : Expr) (l : List Expr) : Expr :=
  l.foldr (mkApp3 (.const ``List.cons [0]) type) (mkApp (.const ``List.nil [0]) type)

/-- Runs a term in the interpreter. The stored tables have no compiled form, so the definitions that mention them are unfolded,
and they are passed as data. -/
private unsafe def interpret (α : Type) (type e : Expr) : TermElabM α := do
  let tables ← IO.mkRef ([] : List Table)
  let tableType := Expr.const ``Table []
  let listType := mkApp (.const ``List [0]) tableType
  withLocalDeclD `tables listType fun x => do
    let e ← Core.transform e fun e => do
      let .const name _ := e | return .continue
      unless isNoncomputable (← getEnv) name do return .done e
      let info ← getConstInfo name
      unless info.type == tableType do return .visit info.value!
      let table := (entries info.value!).map fun row => (entries row).map fun e => (e.getRevArgD 0 e).rawNatLit?.get!
      let index ← tables.modifyGet fun l => (l.length, l ++ [table])
      return .done (mkApp4 (.const ``nth []) tableType (toExpr ([] : Table)) x (mkNatLit index))
    let f ← evalExpr (List Table → α) (← mkArrow listType type) (← mkLambdaFVars #[x] e)
    return f (← tables.get)

private def store (name : Name) (table : Table) : TermElabM Expr := do
  let name := (← getCurrNamespace) ++ name
  let numeral (tag x : Nat) :=
    if x % 2 ^ 32 = 0 then mkApp2 (.const ``tagged []) (mkRawNatLit tag) (mkRawNatLit x) else mkRawNatLit x
  let value := listOf (toTypeExpr (List Nat)) <| table.mapIdx fun i row =>
    listOf (.const ``Nat []) (row.mapIdx fun j => numeral (1000 * i + j))
  addDecl (.defnDecl { name, levelParams := [], type := .const ``Table [], value, hints := .opaque, safety := .safe })
  modifyEnv (addNoncomputable · name)
  return .const name []

/-- `hint t := e` stores the value of `e` as the table `t`, and proves nothing about it. -/
elab "hint " name:ident " := " e:term : command => liftTermElabM do
  let type := Expr.const ``Table []
  let e ← Term.elabTermAndSynthesize e type
  discard (store name.getId (← unsafe interpret Table type e))

/-- `tabulated t[n, g] := f` stores the first `n` values of `f` as the table `t`, and proves `t.correct : Tabulates t f`. The
kernel checks `g` rows in each declaration. -/
elab "tabulated " name:ident "[" count:num ", " group:num "]" " := " f:term : command => liftTermElabM do
  let type ← mkArrow (.const ``Nat []) (toTypeExpr (List Nat))
  let f ← Term.elabTermAndSynthesize f type
  let n := count.getNat
  let table ← store name.getId ((List.range n).map (← unsafe interpret (Nat → List Nat) type f))
  let prove (name : Name) (type value : Expr) : TermElabM Expr := do
    withOptions (Elab.async.set · false) <|
      addDecl (.thmDecl { name := table.constName! ++ name, levelParams := [], type, value })
    return .const (table.constName! ++ name) []
  let mut checked := mkApp2 (.const ``RowsChecked.zero []) table f
  for start in (List.range n).filter (· % group.getNat == 0) do
    let rows := #[table, f, mkRawNatLit start, mkRawNatLit (min group.getNat (n - start))]
    let claim ← mkEq (mkAppN (.const ``checkRows []) rows) (toExpr true)
    checked := mkApp2 (mkAppN (.const ``RowsChecked.more []) rows) checked (← prove (.mkSimple s!"from{start}") claim reflBoolTrue)
  discard <| prove `correct (mkApp2 (.const ``Tabulates []) table f)
    (mkApp5 (.const ``RowsChecked.tabulates []) table f (mkRawNatLit n) checked reflBoolTrue)

end ConcreteGap.Certificate
