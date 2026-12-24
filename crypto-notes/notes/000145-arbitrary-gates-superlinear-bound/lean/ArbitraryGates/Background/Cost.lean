import Superlinear.Gates.Rules

/-! # A tactic for the paper's O(·)

A cost is stated as a product such as `1000 * (2 ^ b * u)`: an absolute constant, a number of places and a cost for each
place. The tactic `cost` proves that an expression is at most such a product. It bounds sums, products and maxima by
multiples of products of the same factors, and any other subterm `a` by a hypothesis `a ≤ b`, `a < b` or `a = b`. More
of these can be given as `cost [h₁, h₂]`. The constants are generous, and none of them matters.

Nothing in this file has to be trusted, or read: the tactic only puts lemmas together, and the kernel checks them. -/

namespace ArbitraryGates.Cost

/-! ## The rules -/

/-- The product of the factors, with the exponents `e`. -/
def monomial : List ℕ → (ℕ → ℕ) → ℕ
  | [], _ => 1
  | a :: rest, e => a ^ e 0 * monomial rest fun k => e (k + 1)

/-- All factors are positive. -/
def Positive : List ℕ → Prop
  | [] => True
  | a :: rest => 0 < a ∧ Positive rest

theorem monomial_zero (factors : List ℕ) : monomial factors (fun _ => 0) = 1 := by
  induction factors <;> simp [monomial, *]

theorem monomial_add (factors : List ℕ) (e e' : ℕ → ℕ) :
    monomial factors (fun k => e k + e' k) = monomial factors e * monomial factors e' := by
  induction factors generalizing e e' with
  | nil => rfl
  | cons a rest ih => simp only [monomial, ih]; ring

theorem monomial_mono {factors : List ℕ} {e e' : ℕ → ℕ} (pos : Positive factors)
    (le : ∀ k < factors.length, e k ≤ e' k) : monomial factors e ≤ monomial factors e' := by
  induction factors generalizing e e' with
  | nil => exact le_rfl
  | cons a rest ih =>
    exact Nat.mul_le_mul (Nat.pow_le_pow_right pos.1 (le 0 (by simp))) (ih pos.2 fun k hk => le _ (by simpa using hk))

/-- `x` is the constant `C` times a monomial. -/
def Equal (factors : List ℕ) (x C : ℕ) (e : ℕ → ℕ) : Prop := x = C * monomial factors e

/-- If the factors are positive, `x` is at most the constant `C` times a monomial. -/
def Below (factors : List ℕ) (x C : ℕ) (e : ℕ → ℕ) : Prop := Positive factors → x ≤ C * monomial factors e

variable {factors : List ℕ} {x y C C' : ℕ} {e e' : ℕ → ℕ}

theorem Equal.const (factors : List ℕ) (C : ℕ) : Equal factors C C fun _ => 0 := by simp [Equal, monomial_zero]

theorem Equal.factor (factors : List ℕ) (i x : ℕ) (h : factors.getD i 1 = x) :
    Equal factors x 1 fun k => if k = i then 1 else 0 := by
  subst h
  unfold Equal
  induction factors generalizing i with
  | nil => rfl
  | cons a rest ih =>
    rcases i with _ | i
    · simp [monomial, monomial_zero]
    · simpa [monomial] using ih i

theorem Equal.mul (hx : Equal factors x C e) (hy : Equal factors y C' e') :
    Equal factors (x * y) (C * C') fun k => e k + e' k := by
  unfold Equal at *
  rw [hx, hy, monomial_add]
  ring

theorem Equal.below (h : Equal factors x C e) : Below factors x C e := fun _ => Nat.le_of_eq h

theorem Below.of_le (le : x ≤ y) (h : Below factors y C e) : Below factors x C e := fun pos => le.trans (h pos)

theorem Below.mul (hx : Below factors x C e) (hy : Below factors y C' e') :
    Below factors (x * y) (C * C') fun k => e k + e' k :=
  fun pos => (Nat.mul_le_mul (hx pos) (hy pos)).trans (Nat.le_of_eq (Equal.mul rfl rfl))

theorem Below.raise (h : Below factors x C e) (le : ∀ k, e k ≤ e' k) : Below factors x C e' := fun pos =>
  (h pos).trans (Nat.mul_le_mul_left _ (monomial_mono pos fun k _ => le k))

theorem Below.add (hx : Below factors x C e) (hy : Below factors y C' e') :
    Below factors (x + y) (C + C') fun k => Nat.max (e k) (e' k) := fun pos => by
  rw [Nat.add_mul]
  exact Nat.add_le_add (hx.raise (fun _ => Nat.le_max_left _ _) pos) (hy.raise (fun _ => Nat.le_max_right _ _) pos)

/-- In the end the constants and the exponents are compared, by computation. -/
theorem Below.le (hx : Below factors x C e) (hy : Equal factors y C' e') (pos : Positive factors)
    (small : (Nat.ble C C' && (List.range factors.length).all fun k => Nat.ble (e k) (e' k)) = true) : x ≤ y := by
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range] at small
  exact ((hx pos).trans (Nat.mul_le_mul small.1 (monomial_mono pos small.2))).trans (Nat.le_of_eq hy.symm)

theorem max_le_add (x y : ℕ) : max x y ≤ x + y := by omega

/-! ## The search -/

open Lean Meta Elab Tactic

/-- A proof of `Equal` or `Below`, with its constant and its exponents. -/
structure Estimate where
  proof : Expr
  constant : Nat
  exponents : List Nat
deriving Inhabited

/-- A lower degree is better, and at the same degree a smaller constant. -/
def Estimate.beats (r s : Estimate) : Bool :=
  r.exponents.sum < s.exponents.sum || r.exponents.sum == s.exponents.sum && r.constant < s.constant

/-- The two terms differ at most in their instances. -/
def same (a b : Expr) : MetaM Bool := withNewMCtxDepth (withTransparency .instances (isDefEq a b))

/-- The value of a numeral, or of a power or product of numerals. -/
partial def numeral? (x : Expr) : Option Nat :=
  match_expr x with
  | HPow.hPow _ _ _ _ a b => return (← numeral? a) ^ (← numeral? b)
  | HMul.hMul _ _ _ _ a b => return (← numeral? a) * (← numeral? b)
  | _ => x.consumeMData.nat?

/-- Adds to the list `found` the factors of a product, other than numerals. -/
partial def factorsOf (x : Expr) (found : List Expr) : MetaM (List Expr) := do
  let x := x.consumeMData
  if (numeral? x).isSome || (← found.anyM (same x)) then return found
  if x.isAppOfArity ``HMul.hMul 6 then factorsOf x.appArg! (← factorsOf x.appFn!.appArg! found) else return found ++ [x]

/-- The estimate for a sum or a product, from those for its two parts. -/
def combine (rule : Name) (onConstants onExponents : Nat → Nat → Nat) (a b : Estimate) : MetaM Estimate :=
  return {
    proof := ← mkAppM rule #[a.proof, b.proof]
    constant := onConstants a.constant b.constant
    exponents := List.zipWith onExponents a.exponents b.exponents }

/-- Recognizes a product of numerals and factors. -/
partial def exactly (factors : List Expr) (x : Expr) : OptionT MetaM Estimate := do
  let x := x.consumeMData
  let list ← mkListLit (mkConst ``Nat) factors
  if let some C := numeral? x then return ⟨mkApp2 (mkConst ``Equal.const) list x, C, factors.map fun _ => 0⟩
  for (a, i) in factors.zipIdx do
    if ← same x a then
      let proof := mkApp4 (mkConst ``Equal.factor) list (mkNatLit i) x (← mkEqRefl x)
      return ⟨proof, 1, factors.mapIdx fun k _ => if k = i then 1 else 0⟩
  guard (x.isAppOfArity ``HMul.hMul 6)
  combine ``Equal.mul (· * ·) (· + ·) (← exactly factors x.appFn!.appArg!) (← exactly factors x.appArg!)

/-- The best bound that the facts give. Each fact is a proof of `a ≤ b` together with `a` and `b`. -/
partial def estimate (factors : List Expr) (facts : List (Expr × Expr × Expr)) (x : Expr) : MetaM Estimate := do
  let x := x.consumeMData
  if let some r ← (exactly factors x).run then return { r with proof := ← mkAppM ``Equal.below #[r.proof] }
  let through (le y : Expr) (facts) : MetaM Estimate := do
    let r ← estimate factors facts y
    return { r with proof := ← mkAppOptM ``Below.of_le #[none, x, y, none, none, le, r.proof] }
  let mut ways : List (MetaM Estimate) := []
  if x.getAppNumArgs ≥ 4 then
    let (a, b) := (x.appFn!.appArg!, x.appArg!)
    let both (rule f g) : MetaM Estimate := do
      combine rule f g (← estimate factors facts a) (← estimate factors facts b)
    if x.isAppOf ``HAdd.hAdd then ways := [both ``Below.add (· + ·) max]
    if x.isAppOf ``HMul.hMul then ways := [both ``Below.mul (· * ·) (· + ·)]
    if x.isAppOf ``Max.max then ways := [through (mkApp2 (mkConst ``max_le_add) a b) (mkNatAdd a b) facts]
    if x.isAppOf ``HSub.hSub then ways := [through (mkApp2 (mkConst ``Nat.sub_le) a b) a facts]
    if x.isAppOf ``HDiv.hDiv then ways := [through (mkApp2 (mkConst ``Nat.div_le_self) a b) a facts]
  for ((le, a, b), i) in facts.zipIdx do
    if ← same x a then ways := through le b (facts.eraseIdx i) :: ways
  let mut best : Option Estimate := none
  let mut failure := Exception.error (← getRef) (← addMessageContext m!"cost: no bound for {x}")
  for way in ways do
    try
      let r ← way
      if best.all r.beats then best := some r
    catch error => failure := error
  best.getDM (throw failure)

/-- Proves the inequality, and leaves the goals that the factors are positive. -/
elab "compare_costs" : tactic => withMainContext do
  let goal ← getMainGoal
  let_expr LE.le _ _ x y := (← instantiateMVars (← goal.getType)).consumeMData
    | throwError "cost: the goal is not an inequality"
  let mut facts := []
  for h in ← getLCtx do
    let T := (← instantiateMVars h.type).consumeMData
    if h.isImplementationDetail || T.getAppNumArgs < 3 || !(T.getArg! 0).isConstOf ``Nat then continue
    let (a, b) := (T.appFn!.appArg!, T.appArg!)
    if T.isAppOf ``LE.le then facts := (h.toExpr, a, b) :: facts
    if T.isAppOf ``LT.lt then facts := (mkApp3 (mkConst ``Nat.le_of_lt) a b h.toExpr, a, b) :: facts
    if T.isAppOf ``Eq then facts := (mkApp3 (mkConst ``Nat.le_of_eq) a b h.toExpr, a, b) :: facts
  let factors ← factorsOf y []
  let some budget ← (exactly factors y).run | throwError "cost: the bound is not a product"
  let need ← estimate factors facts x
  unless need.constant ≤ budget.constant && (List.zipWith Nat.ble need.exponents budget.exponents).and do
    throwError "cost: the estimate is {need.constant} times the factors {factors} with the exponents \
      {need.exponents}, for{indentExpr x}"
  let positive ← factors.mapM fun a => do mkFreshExprSyntheticOpaqueMVar (← mkLt (mkNatLit 0) a)
  let allPositive ← positive.foldrM (fun h rest => mkAppM ``And.intro #[h, rest]) (mkConst ``True.intro)
  goal.assign (mkApp2 (← mkAppM ``Below.le #[need.proof, budget.proof]) allPositive (← mkEqRefl (mkConst ``true)))
  replaceMainGoal (positive.map Expr.mvarId!)

end Cost

/-- Proves that a cost is at most a constant times a product of positive factors. -/
syntax "cost" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| cost [$facts,*]) => `(tactic| (($[have := $facts];*); cost))
  | `(tactic| cost) => `(tactic| focus
      lengths
      all_goals compare_costs
      all_goals first
        | assumption
        | with_reducible exact Nat.two_pow_pos _
        | with_reducible exact Fintype.card_pos
        | omega
        | positivity)

example (a b u k : ℕ) (le : a ≤ 3 * b) (lt : b < u) (pos : 0 < k) :
    2 ^ b * (k * max a 7 + 5) + 2 * u + 1 ≤ 18 * (2 ^ b * (k * u)) := by cost

example (a b u : ℕ) (h : a ≤ 3 * b ∧ b < u) : 2 ^ (b + 1) * a ≤ 6 * (2 ^ b * u) := by cost [h.1, h.2, Nat.pow_succ 2 b]

end ArbitraryGates
