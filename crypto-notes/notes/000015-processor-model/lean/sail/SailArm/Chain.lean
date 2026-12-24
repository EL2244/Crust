import SailArm.Ours
/-! # Decoders as tables -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

inductive Pat | leaf (hi lo v : Nat) | and (a b : Pat) | whole (v : Nat)
def Pat.test (w : BitVec 32) : Pat → Bool
  | .leaf hi lo v => Sail.BitVec.extractLsb w hi lo == BitVec.ofNat _ v
  | .and a b => a.test w && b.test w
  | .whole v => w == BitVec.ofNat _ v
def Pat.no (M V : Nat) : Pat → Bool
  | .leaf hi lo v => !Nat.beq ((((V >>> lo) ^^^ (v % 2 ^ (hi - lo + 1))) &&& (M >>> lo)) % 2 ^ (hi - lo + 1)) 0
  | .and a b => a.no M V || b.no M V
  | .whole v => !Nat.beq ((((V >>> 0) ^^^ (v % 2 ^ 32)) &&& (M >>> 0)) % 2 ^ 32) 0
def Pat.yes (M V : Nat) : Pat → Bool
  | .leaf hi lo v => Nat.beq ((M >>> lo) % 2 ^ (hi - lo + 1)) (2 ^ (hi - lo + 1) - 1) && Nat.beq ((V >>> lo) % 2 ^ (hi - lo + 1)) (v % 2 ^ (hi - lo + 1))
  | .and a b => a.yes M V && b.yes M V
  | .whole v => Nat.beq ((M >>> 0) % 2 ^ 32) (2 ^ 32 - 1) && Nat.beq ((V >>> 0) % 2 ^ 32) (v % 2 ^ 32)
theorem Pat.test_no {w M V : BitVec 32} (h : w &&& M = V) : ∀ p : Pat, p.no M.toNat V.toNat = true → p.test w = false
  | .leaf hi lo v, e => slice_differs h lo _ _ (by simpa [Pat.no] using e)
  | .and a b, e => by
    simp only [Pat.no, Bool.or_eq_true] at e
    rcases e with e | e <;> simp [Pat.test, Pat.test_no h _ e]
  | .whole v, e => by have := slice_differs h 0 32 (BitVec.ofNat _ v) (by simpa [Pat.no] using e); simpa [Pat.test] using this
theorem Pat.test_yes {w M V : BitVec 32} (h : w &&& M = V) : ∀ p : Pat, p.yes M.toNat V.toNat = true → p.test w = true
  | .leaf hi lo v, e => by
    simp only [Pat.yes, Bool.and_eq_true, Nat.beq_eq] at e
    refine beq_iff_eq.2 ((slice_known h lo _ e.1).trans (BitVec.eq_of_toNat_eq e.2))
  | .and a b, e => by
    simp only [Pat.yes, Bool.and_eq_true] at e
    simp [Pat.test, Pat.test_yes h _ e.1, Pat.test_yes h _ e.2]
  | .whole v, e => by
    simp only [Pat.yes, Bool.and_eq_true, Nat.beq_eq] at e
    have := (slice_known h 0 32 e.1).trans (BitVec.eq_of_toNat_eq (y := BitVec.ofNat _ v) e.2); simpa [Pat.test] using this

def chain (w : BitVec 32) (e : SailM Unit) : List Pat → List (SailM Bool × SailM Unit) → SailM Unit
  | p :: ps, (r, m) :: ms => (pure (p.test w) <&&> r) >>= fun b => if b = true then m else chain w e ps ms
  | _, _ => e
theorem chain_cons (w : BitVec 32) (e : SailM Unit) (p : Pat) (r : SailM Bool) (m rest : SailM Unit) (ps ms) (h : rest = chain w e ps ms) :
    ((pure (p.test w) <&&> r) >>= fun b => if b = true then m else rest) = chain w e (p :: ps) ((r, m) :: ms) := by subst h; rfl
/-- the number of the first clause that fits, if none before it can -/
def first (M V : Nat) : List Pat → Option Nat
  | [] => none
  | p :: ps => if p.no M V then (first M V ps).map (· + 1) else if p.yes M V then some 0 else none
theorem chain_first {w M V : BitVec 32} (h : w &&& M = V) (ps ms i) (f : first M.toNat V.toNat ps = some i) (g : ms[i]? = some (r, m))
    (q : WP r σ (fun b τ => b = true ∧ τ = σ) never) (q' : WP m σ Q F) : WP (chain w e ps ms) σ Q F := by
  induction ps generalizing ms i with
  | nil => cases f
  | cons p ps ih =>
    cases ms with
    | nil => cases g
    | cons m' ms =>
      obtain ⟨r', m'⟩ := m'
      unfold first at f; unfold chain; split at f
      · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 f
        exact WP.skip (Pat.test_no h p ‹_›) (ih ms j hj g)
      · split at f
        · cases f; cases g
          rw [Pat.test_yes h p ‹_›]
          exact .bind (.andM (.pure' (.ite_pos rfl (.of_eq q.eq (.ite_pos rfl q')))))
        · cases f

open Lean Meta Elab Command in
/-- decoder_table D defines D.pats, D.bodies and proves D.eq : D pc w = chain w _ D.pats (D.bodies w) -/
elab "decoder_table " d:ident : command => liftTermElabM do
  let D ← realizeGlobalConstNoOverloadWithInfo d
  let .defnInfo info ← getConstInfo D | throwError "no definition"
  let ns := (← getCurrNamespace) ++ .mkSimple D.getString!
  lambdaTelescope info.value fun xs body => do
    let w := xs[1]!
    let rec pat (c : Expr) (fuel : Nat) : MetaM Expr := do
      let fuel + 1 := fuel | throwError "deep"
      match_expr c.consumeMData with
      | and a b => return mkApp2 (mkConst ``Pat.and) (← pat a fuel) (← pat b fuel)
      | BEq.beq _ _ x lit =>
        let some ⟨_, v⟩ ← getBitVecValue? lit.consumeMData | throwError "literal {lit}"
        if x.consumeMData == w then return mkApp (mkConst ``Pat.whole) (mkRawNatLit v.toNat)
        let_expr Sail.BitVec.extractLsb _ _ hi lo := x.consumeMData | throwError "slice {x}"
        return mkApp3 (mkConst ``Pat.leaf) (mkRawNatLit (← evalNat? hi).get!) (mkRawNatLit (← evalNat? lo).get!) (mkRawNatLit v.toNat)
      | _ => throwError "pattern {c}"
    let mut e := body.consumeMData; let mut ps := #[]; let mut ms := #[]; let mut es := #[]
    while e.isAppOfArity ``Bind.bind 6 do
      let x := (e.getArg! 4).consumeMData
      ps := ps.push (← pat (x.getArg! 4).consumeMData.appArg! 64)
      let i := (e.getArg! 5).bindingBody!.consumeMData
      ms := ms.push (← mkAppM ``Prod.mk #[x.getArg! 5, i.getArg! 3]); e := (i.getArg! 4).consumeMData; es := es.push e
    let tP := mkConst ``Pat
    let tM ← inferType e
    let tB ← inferType ms[0]!
    let P ← mkListLit tP ps.toList
    addDecl <| .defnDecl { name := ns ++ `pats, levelParams := [], type := ← inferType P, value := P, hints := .abbrev, safety := .safe }
    let B ← mkLambdaFVars #[w] (← mkListLit tB ms.toList)
    addDecl <| .defnDecl { name := ns ++ `bodies, levelParams := [], type := ← inferType B, value := B, hints := .abbrev, safety := .safe }
    let l := mkAppN (mkConst D) xs
    let r := mkApp4 (mkConst ``chain) w e (mkConst (ns ++ `pats)) (mkApp (mkConst (ns ++ `bodies)) w)
    let mut pf ← mkEqRefl e; let mut pl := mkApp (mkConst ``List.nil [0]) tP; let mut ml := mkApp (mkConst ``List.nil [0]) tB
    for j in [0:ps.size] do
      let j := ps.size - 1 - j
      pf := mkAppN (mkConst ``chain_cons) #[w, e, ps[j]!, ms[j]!.getArg! 2, ms[j]!.getArg! 3, es[j]!, pl, ml, pf]
      pl := mkApp3 (mkConst ``List.cons [0]) tP ps[j]! pl; ml := mkApp3 (mkConst ``List.cons [0]) tB ms[j]! ml
    let u ← getLevel tM
    let tr := mkApp6 (mkConst ``Eq.trans [u]) tM l body r (mkApp2 (mkConst ``Eq.refl [u]) tM l) pf
    addDecl <| .thmDecl { name := ns ++ `eq, levelParams := [], type := ← mkForallFVars xs (← mkEq l r), value := ← mkLambdaFVars xs tr }

open Lean Meta Elab Tactic in
/-- At WP (D pc w) σ Q F with h : w &&& M = V and s : get σ SEE = -1: goes to the clause that fits. -/
elab "clause " h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let m := ty.getArg! 1
  let ns := `SailArm ++ .mkSimple m.getAppFn.constName!.getString!
  let h ← elabTerm h none
  let some (_, l, V) := (← instantiateMVars (← inferType h)).eq? | throwError "mask"
  let n (x : Expr) := mkApp2 (mkConst ``BitVec.toNat) (toExpr 32) x
  let f := mkApp3 (mkConst ``first) (n l.appArg!) (n V) (mkConst (ns ++ `pats))
  let .ok r := Kernel.whnf (← getEnv) {} f | throwError "kernel"
  unless r.isAppOf ``Option.some do throwError "no single clause"
  let i := (← evalNat? r.appArg!).get!
  let w := m.appArg!
  let mut b := ((← getConstInfo (ns ++ `bodies)).value!.beta #[w])
  for _ in [0:i] do b := b.appArg!
  let both := b.appFn!.appArg!; let body := both.appArg!
  let eq := mkAppN (mkConst (ns ++ `eq)) m.getAppArgs
  let q ← mkFreshExprSyntheticOpaqueMVar (mkAppN ty.getAppFn (ty.getAppArgs.set! 1 body))
  let c := (← instantiateForall (← getConstInfo (ns ++ `eq)).type m.getAppArgs).appArg!
  let sm (x : Expr) : MetaM Expr := mkAppM ``Option.some #[x]
  let ms := c.appArg!
  let hf ← mkExpectedTypeHint (← mkEqRefl (← sm (toExpr i))) (← mkEq f (← sm (toExpr i)))
  let hg ← mkExpectedTypeHint (← mkEqRefl (← sm both)) (← mkEq (← mkAppM ``getElem? #[ms, toExpr i]) (← sm both))
  let k ← mkConstWithFreshMVarLevels ``chain_first
  let (as, _, r) ← forallMetaTelescope (← inferType k)
  let a := as.size
  unless ← isDefEq r (mkAppN ty.getAppFn (ty.getAppArgs.set! 1 c)) <&&> isDefEq as[a - 8]! h <&&> isDefEq as[a - 4]! hf <&&> isDefEq as[a - 3]! hg <&&> isDefEq as[a - 1]! q do throwError "clause"
  let p ← instantiateMVars (mkAppN k as)
  as[a - 2]!.mvarId!.setKind .syntheticOpaque
  g.assign (← mkAppM ``WP.congr #[eq, p])
  replaceMainGoal [as[a - 2]!.mvarId!, q.mvarId!]

end SailArm
