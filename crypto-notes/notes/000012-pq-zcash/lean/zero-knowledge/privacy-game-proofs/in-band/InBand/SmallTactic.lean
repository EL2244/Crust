import Ledger.SimulationTheorem
import Ledger.LeakOffBadTerms
/-! A tactic that builds proofs of Small, checked by the kernel -/
namespace PrivacyGame.Logged.Run
open PrunedLedger Hide
theorem sm_mono : ∀ {p : Play Tag} {c c'}, c ≤ c' → Small p c → Small p c'
  | .ret _, _, _, _, h => h
  | .ask .., _, _, l, h | .shw .., _, _, l, h | .dec .., _, _, l, h | .test .., _, _, l, h =>
    ⟨h.1.trans l, fun v => sm_mono (Nat.sub_le_sub_right l _) (h.2 v)⟩
theorem sm_ask {t a k} (c) (g : ∀ v, Small (k v) c) : Small (τ := Tag) (.ask t a k) (c + (a.length + 2)) :=
  ⟨by omega, fun v => by simpa using g v⟩
theorem sm_shw {x k} (c n) (h : Tm.szs [x] ≤ n) (g : ∀ v, Small (k v) c) : Small (τ := Tag) (.shw x k) (c + n) :=
  ⟨by simp [Tm.szs] at h; omega, fun v => sm_mono (by simp [Tm.szs] at h; omega) (g v)⟩
theorem sm_test {x y k} (c n) (h : Tm.szs [x, y] ≤ n) (g : ∀ v, Small (k v) c) : Small (τ := Tag) (.test x y k) (c + n) :=
  ⟨by simp [Tm.szs] at h; omega, fun v => sm_mono (by simp [Tm.szs] at h; omega) (g v)⟩
theorem sz_h {t a l m n} (h : Tm.szs a ≤ m) (g : Tm.szs l ≤ n) : Tm.szs (τ := Tag) (.h t a :: l) ≤ m + n + 4 := by
  simp [Tm.szs, Tm.sz]; omega
theorem sz_w {v l n} (g : Tm.szs l ≤ n) : Tm.szs (τ := Tag) (.w v :: l) ≤ n + 4 := by simp [Tm.szs, Tm.sz]; omega
theorem sz_a {v l n} (g : Tm.szs l ≤ n) : Tm.szs (τ := Tag) (.atom v :: l) ≤ n + 4 := by simp [Tm.szs, Tm.sz]; omega
theorem dec_eq (p : Prop) (a b : Decidable p) : a = b := Subsingleton.elim a b
theorem not_true (a : Bool) (h : false = a) : ¬ a = true := by simp [← h]
section
open Lean Meta
def kw (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
/-- the outermost bit on which e waits: its context, the bit, its type -/
partial def stuck (e : Expr) : MetaM ((Expr → Expr) × Expr × Expr) := do
  let a := e.getAppArgs
  match e.getAppFn with
  | .proj s i x => let r ← stuck (← kw x); return (fun y => mkAppN (.proj s i (r.1 y)) a, r.2)
  | f@(.const c _) =>
    let i ← match ← getConstInfo c with | .recInfo r => pure r.getMajorIdx | .quotInfo _ => pure 5 | _ => throwError "stuck"
    let t ← kw (← inferType a[i]!)
    if t.isConstOf ``Bool || t.isAppOf ``Decidable then return (fun y => mkAppN f (a.set! i y), a[i]!, t)
    let r ← stuck (← kw a[i]!); return (fun y => mkAppN f (a.set! i (r.1 y)), r.2)
  | _ => throwError "stuck"
/-- the value v of a bit m that only compares words with themselves, and a proof of v = m -/
partial def known (m t : Expr) : MetaM (Expr × Expr) := do
  if t.isConstOf ``Bool then
    let w ← kw m
    if w.isConst then return (w, ← mkEqRefl w)
    let (k, m', t') ← stuck w; let (v', h') ← known m' t'; let (v, h) ← known (k v') t
    let mot ← withLocalDeclD `b t' fun b => do mkLambdaFVars #[b] (← mkEq v (k b))
    return (v, mkApp6 (mkConst ``Eq.ndrec [0, 1]) t' v' mot h m' h')
  let p ← kw t.appArg!
  let done (v : Expr) := (v, mkApp3 (mkConst ``dec_eq) t.appArg! v m)
  if let some (ty, a, b) := p.eq? then
    let ty ← kw ty
    if ty.isConstOf ``Nat then
      if (← kw a) == (← kw b) then return done (mkApp2 (mkConst ``isTrue) t.appArg! (← mkEqRefl a))
      throwError "unknown"
    if ty.isConstOf ``Bool && b.isConstOf ``true then
      let (v, h) ← known a ty
      return done (if v.isConstOf ``true then mkApp2 (mkConst ``isTrue) t.appArg! (mkApp4 (mkConst ``Eq.symm [1]) ty v a h)
        else mkApp2 (mkConst ``isFalse) t.appArg! (mkApp2 (mkConst ``not_true) a h))
  let w ← kw m
  if w.isAppOf ``isTrue || w.isAppOf ``isFalse then return done w
  let (k, m', t') ← stuck w
  if t'.isConstOf ``Bool then throwError "unknown"
  return done (← known (k (← known m' t').1) t).1
def viaBit (e : Expr) (mot : Expr → Expr) (go : Expr → MetaM Expr) : MetaM Expr := do
  let (k, m, t) ← stuck e
  let mot ← withLocalDeclD `b t fun b => mkLambdaFVars #[b] (mot (k b))
  if let some (v, h) ← (try pure (some (← known m t)) catch _ => pure none) then
    return mkApp6 (mkConst ``Eq.ndrec [0, 1]) t v mot (← go (k v)) m h
  if t.isConstOf ``Bool then
    return mkApp4 (mkConst ``Bool.rec [0]) mot (← go (k (mkConst ``false))) (← go (k (mkConst ``true))) m
  let br (n : Name) (h : Expr) := withLocalDeclD `h h fun h => do
    mkLambdaFVars #[h] (← go (k (mkApp2 (mkConst n) t.appArg! h)))
  return mkApp5 (mkConst ``Decidable.rec [0]) t.appArg! mot (← br ``isFalse (mkNot t.appArg!)) (← br ``isTrue t.appArg!) m
/-- n and a proof of szs l ≤ n -/
partial def size (l : Expr) : MetaM (Nat × Expr) := do
  let szs := mkApp2 (mkConst ``Tm.szs) (mkConst ``Tag)
  if let some n := (← kw (szs l)).rawNatLit? then return (n, mkApp (mkConst ``Nat.le_refl) (mkRawNatLit n))
  let via (e : Expr) (c : Expr → Expr) : MetaM (Nat × Expr) := do
    let (k, m, t) ← stuck e; let (v, h) ← known m t; let (n, g) ← size (c (k v))
    let mot ← withLocalDeclD `b t fun b => mkLambdaFVars #[b] (mkNatLE (szs (c (k b))) (mkRawNatLit n))
    return (n, mkApp6 (mkConst ``Eq.ndrec [0, 1]) t v mot g m h)
  let l ← kw l
  unless l.isAppOf ``List.cons do return ← via l id
  let x ← kw l.appFn!.appArg!; let r := l.appArg!
  unless x.isAppOf ``Tm.h || x.isAppOf ``Tm.w || x.isAppOf ``Tm.atom do return ← via x (mkApp2 l.appFn!.appFn! · r)
  let (n, g) ← size r
  if x.isAppOf ``Tm.h then
    let (m, h) ← size x.appArg!
    return (m + n + 4, mkAppN (mkConst ``sz_h) #[x.appFn!.appArg!, x.appArg!, r, mkRawNatLit m, mkRawNatLit n, h, g])
  return (n + 4, mkApp4 (mkConst (if x.isAppOf ``Tm.w then ``sz_w else ``sz_a)) x.appArg! r (mkRawNatLit n) g)
/-- a list written out, and a proof that it is l -/
partial def spell (l : Expr) : MetaM (Expr × Expr) := do
  let w ← kw l
  if w.isAppOf ``List.nil then return (w, ← mkEqRefl w)
  if w.isAppOf ``List.cons then
    let (r, h) ← spell w.appArg!; let ty ← inferType w
    return (mkApp w.appFn! r, mkApp6 (mkConst ``congrArg [1, 1]) ty ty r w.appArg! w.appFn! h)
  let (k, m, t) ← stuck w; let (v, h) ← known m t; let (r, g) ← spell (k v)
  return (r, mkApp6 (mkConst ``Eq.ndrec [0, 1]) t v (← withLocalDeclD `b t fun b => do mkLambdaFVars #[b] (← mkEq r (k b))) g m h)
/-- builds a proof of Small p c, splitting on every unknown bit; the kernel checks it at the end -/
partial def small (p : Expr) (c : Nat) : MetaM Expr := do
  let p ← kw p; let a := p.getAppArgs
  let rest (n : Nat) (ty : Name) : MetaM Expr :=
    withLocalDeclD `v (mkConst ty) fun v => do mkLambdaFVars #[v] (← small (mkApp a.back! v) (c - n))
  if p.isAppOf ``Play.ret then return mkConst ``True.intro
  if p.isAppOf ``Play.ask then
    let n := (← kw (mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) a[2]!)).rawNatLit?.get! + 2
    return mkAppN (mkConst ``sm_ask) (a.extract 1 ++ #[mkRawNatLit (c - n), ← rest n ``Nat])
  if p.isAppOf ``Play.shw || p.isAppOf ``Play.dec || p.isAppOf ``Play.test then
    let (n, h) ← size (← mkListLit (mkConst ``T) (a.extract 1 (a.size - 1)).toList)
    let (l, ty) := if a.size = 3 then (``sm_shw, ``Nat) else (``sm_test, ``Bool)
    return mkAppN (mkConst l) (a.extract 1 ++ #[mkRawNatLit (c - n), mkRawNatLit n, h, ← rest n ty])
  viaBit p (mkApp3 (mkConst ``Small) (mkConst ``Tag) · (mkRawNatLit c)) (small · c)
end
open Lean Elab Tactic in
elab "tsmall" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  (← getMainGoal).assign (← small t.appFn!.appArg! t.appArg!.nat?.get!)
end PrivacyGame.Logged.Run
