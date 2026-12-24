import Lean
import Validator.ValidatorParts.Validator
/-! A scan of the code that a validator reaches (prints only; outside the theorems). -/
open Lean Elab Command Meta
namespace ByteValidator.ScanKit.Scan
def modOf (env : Environment) (n : Name) : Name := ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
def ours (env : Environment) (n : Name) : Bool := ![`Init, `Std, `Lean, `Mathlib, `Batteries, .anonymous].contains (modOf env n).getRoot
def cs (env : Environment) (n : Name) : Option Name := ((Compiler.CSimp.ext.getState env).map.find? n).map (·.toDeclName)
/-- Constants reached through values (not through theorems), types, and csimp replacements. -/
partial def closure (env : Environment) (roots : List Name) : NameSet := go roots {}
where go : List Name → NameSet → NameSet
  | [], s => s
  | n :: l, s => if s.contains n then go l s else match env.find? n with
    | none => go l s
    | some (.thmInfo _) => go l s
    | some c => let k := match c with
        | .inductInfo i => i.ctors
        | _ => []
      go (c.type.getUsedConstants.toList ++ ((c.value? true).map (·.getUsedConstants.toList)).getD [] ++ k ++ (cs env n).toList ++
        (Compiler.getImplementedBy? env n).toList ++ l) (s.insert n)
partial def lits (e : Expr) : StateM (Array Literal × ExprSet) Unit := do
  if (← getThe (Array Literal × ExprSet)).2.contains e then return
  modify fun s => (s.1, s.2.insert e)
  match e with
  | .lit l => modify fun s => (s.1.push l, s.2)
  | .app a b => lits a; lits b
  | .lam _ a b _ | .forallE _ a b _ => lits a; lits b
  | .letE _ a b c _ => lits a; lits b; lits c
  | .mdata _ a | .proj _ _ a => lits a
  | _ => return
def flags (env : Environment) (n : Name) : List String := let c := (env.find? n).get!
  [(c.isUnsafe, "unsafe"), (c.isPartial, "partial"), (c matches .opaqueInfo _, "opaque"), (c matches .axiomInfo _, "axiom"), (isExtern env n, "extern"),
   ((Compiler.getImplementedBy? env n).isSome, "implemented_by"), (isNoncomputable env n, "noncomputable"), (isIOUnitInitFn env n || hasInitAttr env n, "init"),
   (isExport env n, "export")].filterMap fun z => if z.1 then some z.2 else none
/-- Fields of a structure, down to functions (none allowed). -/
partial def firstOrder (t : Expr) (seen : IO.Ref NameSet) : MetaM Bool := do
  let t ← whnfR t
  if t.isForall then return false
  let .const n us := t.getAppFn | return true
  let args := t.getAppArgs
  let a ← args.allM fun a => do if ← isType a then firstOrder a seen else pure true
  if !ours (← getEnv) n || (← seen.get).contains n then return a
  seen.modify (·.insert n)
  match ← getConstInfo n with
  | .inductInfo i => i.ctors.allM fun c => do
      forallTelescope (← instantiateForall ((← getConstInfo c).instantiateTypeLevelParams us) (args.extract 0 i.numParams)) fun xs _ =>
        xs.allM fun x => do firstOrder (← inferType x) seen
  | _ => firstOrder (← whnf t) seen
/-- The compiled closure: declarations that the code generator's output calls. -/
partial def irClosure (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: l, s => if s.contains n then irClosure env l s else
    irClosure env (((IR.findEnvDecl env n).map fun d => (IR.collectUsedDecls env [d]).toList).getD [] ++ l) (s.insert n)
/-- The compiled twin of a recursive definition is its proved unfolding equation. -/
def twin (n : Name) : MetaM Bool := do
  let some q ← getUnfoldEqnFor? n true | return false
  let v := (← getConstInfo (n ++ `_unsafe_rec)).value!.replace fun | .const (.str p "_unsafe_rec") us => some (.const p us) | _ => none
  forallTelescope (← getConstInfo q).type fun _ t => do
    let some (_, l, r) := t.eq? | return false
    withReducible (isDefEq (v.beta l.getAppArgs) r)
/-- The closure of top; for each of parts, the members of bad and the constants of note 000014 and of the shared adapters that it meets. -/
def scan (top : Name) (bad parts : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let all := closure env [top]
  let (a, b) := all.toList.partition (ours env)
  IO.println s!"1. closure of {top}: {a.length} own constants, {b.length} of {(b.map fun n => (modOf env n).getRoot).eraseDups}"
  IO.println s!"modules: {(a.map (modOf env)).eraseDups.toArray.qsort Name.lt}"
  IO.println s!"own flags: {a.filterMap fun n => let f := flags env n; if f.isEmpty then none else some (n, f)}"
  let rc := a.filter fun n => env.contains (n ++ `_unsafe_rec)
  IO.println s!"recursive: {rc.length}; twin differs from the equation: {← rc.filterM fun n => liftTermElabM do return !(← twin n)}; by well-founded recursion: {a.filter fun n => (((env.find? n).get!.value? true).map fun v => v.getUsedConstants.any (`WellFounded).isPrefixOf).getD false}"
  let ir := (irClosure env [top] {}).toList
  let root := fun (n : Name) => (n.components.foldl (fun (s : Name × Name) c => let p := s.1 ++ c; (p, if env.contains p then p else s.2)) (.anonymous, .anonymous)).2
  IO.println s!"compiled closure: {ir.length}; own constants in it and not in the logical closure: {((ir.map root).filter fun n => ours env n && !all.contains n && n.getString! != "_unsafe_rec").eraseDups}; extern: {(ir.filter fun n => (IR.findEnvDecl env n).any (· matches .extern ..)).toArray.qsort Name.lt}"
  for w in ["unsafe", "partial", "opaque", "axiom", "extern", "implemented_by", "noncomputable", "init"] do
    IO.println s!"core {w}: {(b.filter fun n => (flags env n).contains w).toArray.qsort Name.lt}"
  for (f, e) in (Compiler.CSimp.ext.getState env).map.toList do
    if ours env e.thmName then IO.println s!"csimp {f} -> {e.toDeclName} by {e.thmName}: {← collectAxioms e.thmName} in closure {all.contains f}"
  for n in a.toArray.qsort Name.lt do
    let l := (((env.find? n).get!.value? true).map fun v => ((lits v).run (#[], {})).2.1).getD #[]
    let big := l.filterMap fun | .natVal k => if k ≥ 2 ^ 32 then some k else none | _ => none
    let st := l.filterMap fun | .strVal s => some s | _ => none
    if big.size > 0 then IO.println s!"big {n} ({modOf env n}): {big.size}, e.g. {String.ofList (Nat.toDigits 16 big[0]!)}"
    if st.size > 0 then IO.println s!"str {n}: {st}"
  for r in parts do
    let s := closure env [r]
    let ir := (irClosure env [r] {}).toList
    let std := ((s.toList ++ ir.map root).filter fun n => [`Standards, `Forms, `Words].contains (modOf env n).getRoot).eraseDups
    IO.println s!"2. {r}: compiled {ir.length}, outside its logical closure (shared closed terms) {ir.filter fun m => let n := root m; ours env n && !s.contains n && n.getString! != "_unsafe_rec"}; meets {bad.filter fun n => s.contains n || (ir.map root).contains n} {std}; own constants {(s.toList.filter fun n => ours env n && !n.isInternalDetail && (env.find? n).get!.isDefinition && !(isAuxRecursor env n || Meta.isMatcherCore env n || (env.isProjectionFn n))).toArray.qsort Name.lt}"
  let tk := fun (k : Name) => (a.filter fun n => !n.isInternalDetail && (env.find? n).get!.isDefinition && (env.find? n).get!.type.getUsedConstants.contains k).toArray.qsort Name.lt
  IO.println s!"3. take Log: {tk ``ByteValidator.Log}"
  IO.println s!"take Ans: {tk ``ByteValidator.Ans}"
  IO.println s!"take Coin: {tk ``ByteValidator.Coin}"
  let direct ← a.filterM fun n => liftTermElabM do
    let some v := (env.find? n).get!.value? true | return false
    let r ← IO.mkRef false
    Meta.forEachExpr v fun e => do if e.isApp && e.getAppFn.isFVar && (← inferType e.getAppFn).isConstOf ``ByteValidator.Log then r.set true
    r.get
  IO.println s!"apply the log: {direct}"
  -- every way to branch on a field element or on bytes: tests of equality, membership, and readings as bits or numbers
  for n in a.toArray.qsort Name.lt do
    let some v := (env.find? n).get!.value? true | continue
    let r ← IO.mkRef (#[] : Array String)
    liftTermElabM <| Meta.forEachExpr' v fun e => do
      if ← isProof e then return false
      let t? := if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 || e.isAppOfArity ``BEq.beq 4 || e.isAppOfArity ``bne 4 then some (e.getArg! 0) else none
      if let some t := t? then
        let t ← whnfR t
        if ![``Nat, ``Bool, ``Int, ``Unit, ``PUnit].any t.isConstOf && !t.isFVar && !t.isSort then
          let s := ((toString (← ppExpr e)).replace "\n" " ").take 110 |>.toString
          r.modify fun a => if a.contains s then a else a.push s
      return true
    if (← r.get).size > 0 && !(isNoConfusion env n || n.getString! == "noConfusionType" || n.components.any fun c => (toString c).startsWith "match_" || (toString c).startsWith "instDecidableEq") then IO.println s!"eq {n}: {← r.get}"
  for k in [``ByteValidator.val, ``ByteValidator.F.toNat, ``ByteValidator.F.bit, ``ByteValidator.ubit, ``ByteValidator.F.lo, ``ByteValidator.F.hi, ``Fin.val, ``UInt8.ofFin, ``List.idxOf, ``List.eraseDups, ``Std.HashMap.insert, ``Std.HashSet.insert,
      ``ByteValidator.F.casesOn, ``Fin.casesOn, ``UInt64.toNat, ``UInt64.toUInt8, ``instLTFin, ``instLEFin, ``instLTUInt64, ``instLEUInt64, ``List.contains, ``List.elem, ``List.isPerm, ``List.lookup,
      ``List.isPrefixOf, ``List.count, ``List.erase, ``List.instDecidableMemOfLawfulBEq, ``Array.contains, ``Hashable.hash, ``Ord.compare, ``ByteValidator.instDecidableEqF, ``instDecidableEqFin] do
    IO.println s!"read by {k}: {((a.filter fun n => (((env.find? n).get!.value? true).map (·.getUsedConstants.contains k)).getD false).map root).toArray.qsort Name.lt}"
  IO.println s!"read by projection: {a.filter fun n => (((env.find? n).get!.value? true).bind (·.find? fun | .proj s _ _ => [``ByteValidator.F, ``Fin, ``UInt64, ``BitVec].contains s | _ => false)).isSome}"
  let seen ← IO.mkRef {}
  IO.println s!"Files first-order: {← liftTermElabM (firstOrder (mkApp (mkConst ``ByteValidator.Files) (mkConst ``ByteValidator.Lib)) seen)} through {(← seen.get).toList}"
  let seen ← IO.mkRef {}
  IO.println s!"Report first-order: {← liftTermElabM (firstOrder (mkConst ``ByteValidator.Report) seen)}"
/-- The tables named below are fixed by a stated rule (duals and inverses DB, THS, ZI, DUa, TI: checked by the kernel). -/
def rules : List (String × Bool) := let all := fun n (p : Nat → Bool) => (List.range n).all p
  let chain := fun (c : V) (b : F → Bool) => c[0]! == 1 && all (c.size - 1) fun i => c[i + 1]! * c[i + 1]! + c[i + 1]! == c[i]! && !b c[i + 1]!
  let g := om 65; let y := fun n => ByteValidator.IO[8 * 2 ^ n]!
  let lf := fun t => (t.repeat (fun s => if s ≥ 128 then (2 * s ^^^ 0x71) % 256 else 2 * s) 1 : Nat) % 2
  let xy := fun (t : Nat) => t.repeat (fun z : Nat × Nat => (z.2, (2 * z.1 + 3 * z.2) % 5)) (1, 0)
  [("CB", chain CB (·.bit 0)), ("WC", chain WC fun x => (phiInv x).bit 0),
   ("TF", all 128 fun i => TF[i]! == CB[i % 8]! * (if i.testBit 3 then CB[8]! else 1) * (if i.testBit 4 then CB[16]! else 1) * F.xb (i / 32)),
   ("IO", all 4 (fun n => y n * y n + (if n = 0 then g.pow 5 + 1 else y (n - 1)) * y n == 1 && (y n).toNat % 256 == [0xcd, 4, 0x17, 0xaa][n]!) &&
     all 128 fun i => ByteValidator.IO[i]! == g.pow (i % 8) * prod 4 fun n => if i.testBit (3 + n) then y n else 1),
   ("ZE", (List.range 128).any fun k => ZE[64]! == ByteValidator.IO[64]!.frob k && all 128 fun i => ZE[i]! == ByteValidator.IO[i]!.frob k),
   ("RC", all 12 fun r => RC[r]!.toNat == ((List.range 7).map fun j => lf (7 * (12 + r) + j) * 2 ^ (2 ^ j - 1)).sum),
   ("RO", RO[0]! == 0 && all 24 fun t => RO[(xy t).1 + 5 * (xy t).2]! == (t + 1) * (t + 2) / 2 % 64),
   ("squares", all 8 fun i => ZE[i]! * ZE[i]! == sy (0x9aab6c1b40100401 >>> (8 * i) % 256)), ("pad 12", padw 12 0 == 0x9f60000000000000)]
#guard rules.all (·.2)
end ByteValidator.ScanKit.Scan
