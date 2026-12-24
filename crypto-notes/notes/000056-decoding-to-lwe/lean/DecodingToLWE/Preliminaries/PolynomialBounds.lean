import Mathlib

/-! # A tactic for polynomial bounds

"The reduction has polynomial size" becomes an inequality `x ≤ K ^ b`, where `K` bounds every parameter. The tactic `poly` proves
it by computing the degree of `x`. It only builds proof terms, which the kernel checks. -/

namespace DecodingToLWE

/-- `x ≤ K ^ a`, provided that `2 ≤ K`. -/
structure Degree (K x a : ℕ) : Prop where
  le : 2 ≤ K → x ≤ K ^ a

namespace Degree
variable {K x y a b n : ℕ}

theorem done (h : Degree K x a) (k : 2 ≤ K) (e : a ≤ b) : x ≤ K ^ b := (h.le k).trans (Nat.pow_le_pow_right (by omega) e)

theorem hyp (h : x ≤ K ^ a) : Degree K x a := ⟨fun _ => h⟩

theorem atom (h : x ≤ K) : Degree K x 1 := ⟨fun _ => by simpa using h⟩

theorem self : Degree K K 1 := atom le_rfl

theorem selfPow : Degree K (K ^ a) a := hyp le_rfl

theorem lit (h : x ≤ 2 ^ a) : Degree K x a := ⟨fun k => h.trans (Nat.pow_le_pow_left k a)⟩

theorem const : Degree K x x := lit Nat.lt_two_pow_self.le

theorem add (h : Degree K x a) (g : Degree K y b) : Degree K (x + y) (max a b + 1) := ⟨fun k => by
  have := h.done k (le_max_left a b); have := g.done k (le_max_right a b); have := Nat.mul_le_mul_left (K ^ max a b) k
  rw [pow_succ]; omega⟩

theorem sup (h : Degree K x a) (g : Degree K y b) : Degree K (max x y) (max a b) :=
  ⟨fun k => max_le (h.done k (le_max_left a b)) (g.done k (le_max_right a b))⟩

theorem mul (h : Degree K x a) (g : Degree K y b) : Degree K (x * y) (a + b) :=
  ⟨fun k => (Nat.mul_le_mul (h.le k) (g.le k)).trans (pow_add ..).ge⟩

theorem pow (h : Degree K x a) : Degree K (x ^ n) (a * n) :=
  ⟨fun k => (Nat.pow_le_pow_left (h.le k) n).trans (pow_mul ..).ge⟩

theorem sub (h : Degree K x a) : Degree K (x - y) a := ⟨fun k => (Nat.sub_le ..).trans (h.le k)⟩

theorem div (h : Degree K x a) : Degree K (x / y) a := ⟨fun k => (Nat.div_le_self ..).trans (h.le k)⟩

open Lean Meta in
/-- Bounds the degree of `x` in `K` by recursion on `x`. The array `hs` has the bounds that come from hypotheses. -/
partial def build (K : Expr) (hs : Array (Expr × Expr)) (x : Expr) : MetaM Expr := do
  let x := x.consumeMData
  if x == K then return mkApp (mkConst ``self) K
  if let some n := x.nat? then
    let a := mkNatLit (if n ≤ 1 then 0 else (n - 1).log2 + 1)
    let p := mkApp3 (mkConst ``lit) K x a
    return mkApp p (← mkDecideProof (← inferType p).bindingDomain!)
  for (y, p) in hs do
    if y == x then return p
  let as := x.getAppArgs
  let two (n : Name) : MetaM Expr := do mkAppM n #[← build K hs as[as.size - 2]!, ← build K hs as.back!]
  match x.getAppFn.constName? with
  | some ``HAdd.hAdd => two ``add
  | some ``HMul.hMul => two ``mul
  | some ``Max.max => two ``sup
  | some ``HSub.hSub => mkAppOptM ``sub #[K, none, as[5]!, none, ← build K hs as[4]!]
  | some ``HDiv.hDiv => mkAppOptM ``div #[K, none, as[5]!, none, ← build K hs as[4]!]
  | h =>
    for (y, p) in hs do
      if y.getAppFn == x.getAppFn then
        if ← withReducibleAndInstances (isDefEq y x) then return p
    if h == some ``HPow.hPow then
      if as[4]! == K then return mkApp2 (mkConst ``selfPow) K as[5]!
      mkAppOptM ``pow #[K, none, none, as[5]!, ← build K hs as[4]!]
    else return mkApp2 (mkConst ``const) K x

open Lean Meta Elab Tactic in
elab "poly_core" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let r := t.appArg!
  unless t.isAppOfArity ``LE.le 4 && r.isAppOfArity ``HPow.hPow 6 do throwError "expected x ≤ K ^ b"
  let K := r.getArg! 4
  let mut hs := #[]
  for d in ← getLCtx do
    let e := (← instantiateMVars d.type).consumeMData
    if !d.isImplementationDetail && e.isAppOfArity ``LE.le 4 then
      let s := e.appArg!
      if s == K then hs := hs.push (e.getArg! 2, mkApp3 (mkConst ``atom) K (e.getArg! 2) d.toExpr)
      else if s.isAppOfArity ``HPow.hPow 6 && s.getArg! 4 == K then
        hs := hs.push (e.getArg! 2, mkApp4 (mkConst ``hyp) K (e.getArg! 2) s.appArg! d.toExpr)
  let bound ← build K hs.reverse (t.getArg! 2)
  replaceMainGoal (← (← getMainGoal).apply (← mkAppOptM ``done #[K, none, none, r.appArg!, bound]))

end Degree

/-- Proves `x ≤ K ^ b` for a polynomial `x` in quantities that the hypotheses bound by powers of `K`, where `2 ≤ K`. -/
macro "poly" : tactic => `(tactic| (
  try simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool,
    Fintype.card_unit, ZMod.card]
  poly_core
  (first | with_reducible assumption | omega)
  try first | (with_reducible exact le_rfl) | decide +kernel | omega))

end DecodingToLWE
