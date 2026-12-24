import Shared.Complexity.Bits.Basic

/-!
# The tactic `polynomial`

The sizes in the paper have the form `B ^ d · poly(m)`. The tactic bounds an explicit count of gates by `B ^ d * m ^ c`, and
finds the exponent `c` itself.
-/

namespace NumberPartitioning

/-- `n` is at most `B ^ d * m ^ c`. -/
def AtMost (B m d c n : ℕ) : Prop := 1 ≤ B → 2 ≤ m → n ≤ B ^ d * m ^ c

namespace AtMost
variable {B m d d' c c' x y : ℕ}

theorem small (B m : ℕ) : AtMost B m 0 1 m := fun _ _ => by simp
theorem large (B m : ℕ) : AtMost B m 1 0 B := fun _ _ => by simp

theorem const (B m n : ℕ) : AtMost B m 0 n n := fun _ hm => by
  simpa using (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hm n)

theorem of_le (le : x ≤ y) (h : AtMost B m d c y) : AtMost B m d c x := fun hB hm => le.trans (h hB hm)

theorem raise (h : AtMost B m d c x) (d' : ℕ) (le : Nat.ble d d' = true) : AtMost B m d' c x := fun hB hm =>
  (h hB hm).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB (Nat.le_of_ble_eq_true le)))

protected theorem add (h : AtMost B m d c x) (h' : AtMost B m d c' y) : AtMost B m d (c + c' + 1) (x + y) := fun hB hm => by
  have left : B ^ d * m ^ c ≤ B ^ d * m ^ (c + c') := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have right : B ^ d * m ^ c' ≤ B ^ d * m ^ (c + c') := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have twice := Nat.mul_le_mul_left (B ^ d * m ^ (c + c')) hm
  have hx := h hB hm
  have hy := h' hB hm
  rw [pow_succ, ← mul_assoc]
  omega

protected theorem max (h : AtMost B m d c x) (h' : AtMost B m d c' y) : AtMost B m d (c + c' + 1) (max x y) :=
  (h.add h').of_le (by omega)

protected theorem mul (h : AtMost B m d c x) (h' : AtMost B m d' c' y) : AtMost B m (d + d') (c + c') (x * y) := fun hB hm =>
  (Nat.mul_le_mul (h hB hm) (h' hB hm)).trans (le_of_eq (by ring))

protected theorem pow (h : AtMost B m d c x) (k : ℕ) : AtMost B m (d * k) (c * k) (x ^ k) := fun hB hm =>
  (Nat.pow_le_pow_left (h hB hm) k).trans (le_of_eq (by rw [mul_pow, pow_mul, pow_mul]))

theorem pow_small (h : AtMost B m 0 c x) (k : ℕ) : AtMost B m 0 (c * k) (x ^ k) := by simpa using h.pow k

theorem le (h : AtMost B m d c x) (hB : 1 ≤ B) (hm : 2 ≤ m) : x ≤ B ^ d * m ^ c := h hB hm
theorem le_linear (h : AtMost B m 1 c x) (hB : 1 ≤ B) (hm : 2 ≤ m) : x ≤ B * m ^ c := by simpa using h hB hm
theorem le_small (h : AtMost B m 0 c x) (hB : 1 ≤ B) (hm : 2 ≤ m) : x ≤ m ^ c := by simpa using h hB hm

end AtMost

section
open Lean Meta Elab Tactic

/-- Weakens a proof of `AtMost` to the degree `d`. -/
def raiseDegree (proof : Expr) (d : ℕ) : MetaM Expr :=
  return mkApp (← mkAppM ``AtMost.raise #[proof, mkNatLit d]) (← mkEqRefl (mkConst ``Bool.true))

/-- The degree `d` of the expression `n` in `B`, with a proof of `AtMost B m d c n` for some `c`. A fact `(x, y, h)` with
`h : x ≤ y` lets `x` be replaced by `y`. Whatever is not understood counts as a constant. -/
partial def boundPolynomial (B m : Expr) (facts : Array (Expr × Expr × Expr)) (n : Expr) : MetaM (ℕ × Expr) := do
  let n := n.consumeMData.headBeta
  if n.nat?.isSome then return (0, mkApp3 (mkConst ``AtMost.const) B m n)
  if ← withReducible (isDefEq n m) then return (0, mkApp2 (mkConst ``AtMost.small) B m)
  if ← withReducible (isDefEq n B) then return (1, mkApp2 (mkConst ``AtMost.large) B m)
  for (x, y, h) in facts do
    if ← withReducible (isDefEq n x) then
      let (d, proof) ← boundPolynomial B m (facts.filter (·.2.2 != h)) y
      return (d, ← mkAppM ``AtMost.of_le #[h, proof])
  let go := boundPolynomial B m facts
  if n.isAppOfArity ``HAdd.hAdd 6 || n.isAppOfArity ``Max.max 4 then
    let (d, left) ← go n.appFn!.appArg!
    let (d', right) ← go n.appArg!
    let rule := if n.isAppOf ``Max.max then ``AtMost.max else ``AtMost.add
    return (max d d', ← mkAppM rule #[← raiseDegree left (max d d'), ← raiseDegree right (max d d')])
  if n.isAppOfArity ``HMul.hMul 6 then
    let (d, left) ← go n.appFn!.appArg!
    let (d', right) ← go n.appArg!
    return (d + d', ← raiseDegree (← mkAppM ``AtMost.mul #[left, right]) (d + d'))
  if n.isAppOfArity ``HPow.hPow 6 then
    let (d, base) ← go n.appFn!.appArg!
    if d == 0 then return (0, ← mkAppM ``AtMost.pow_small #[base, n.appArg!])
    let some k := n.appArg!.nat? | throwError "polynomial: the exponent of {n} is not a numeral"
    return (d * k, ← raiseDegree (← mkAppM ``AtMost.pow #[base, n.appArg!]) (d * k))
  if let some n' ← withReducible (unfoldDefinition? n) then return ← go n'
  return (0, mkApp3 (mkConst ``AtMost.const) B m n)

/-- `polynomial [h₁, …]` proves `n ≤ B ^ d * m ^ ?c`, `n ≤ B * m ^ ?c` or `n ≤ m ^ ?c`, where `?c` was left open by
`apply Exists.intro`. The expression `n` is made of sums, products, maxima, powers and lengths of data, and each `hᵢ : x ≤ y`
bounds one of its parts. The facts `1 ≤ B` and `2 ≤ m` have to follow from the hypotheses by `omega`. -/
elab "polynomial" " [" hs:term,* "]" : tactic => focus do
  evalTactic (← `(tactic| try simp only [Complexity.len_prod, Complexity.len_fun, Complexity.len_F2, Complexity.len_bool,
    Complexity.len_unit, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_option,
    Finset.card_univ]))
  withMainContext do
  let mut facts : Array (Expr × Expr × Expr) := #[]
  for h in hs.getElems do
    let h ← elabTerm h.raw none
    let some (_, _, x, y) := (← instantiateMVars (← inferType h)).consumeMData.app4? ``LE.le
      | throwError "polynomial: {h} is not a bound"
    facts := facts.push (x, y, h)
  let some (_, _, n, bound) := (← getMainTarget).consumeMData.app4? ``LE.le
    | throwError "polynomial: the goal is not a bound"
  let isProduct := bound.isAppOfArity ``HMul.hMul 6
  let power := if isProduct then bound.appArg! else bound
  let m := power.appFn!.appArg!
  let factor := bound.appFn!.appArg!
  let (B, d, rule) := if !isProduct then (m, 0, ``AtMost.le_small)
    else if factor.isAppOfArity ``HPow.hPow 6 then (factor.appFn!.appArg!, factor.appArg!.nat?.getD 0, ``AtMost.le)
    else (factor, 1, ``AtMost.le_linear)
  let (d', proof) ← boundPolynomial B m facts n
  unless d' ≤ d do throwError "polynomial: the degree in {B} is {d'} in{indentExpr n}"
  let c := (← instantiateMVars (← inferType proof)).getArg! 3
  unless ← withReducible (isDefEq power.appArg! c) do throwError "polynomial: the exponent is not a constant:{indentExpr c}"
  let proof ← mkAppM rule #[← raiseDegree proof d]
  liftMetaTactic fun g => g.apply proof
  evalTactic (← `(tactic| all_goals first | assumption | omega))

end

example (a : ℕ) : ∃ c : ℕ, ∀ B m n s : ℕ, 1 ≤ B → 2 ≤ m → n ≤ m ^ 2 → s ≤ B * m ^ a →
    2 * m * B ^ 18 * (s + 4 * n + max n 7) ≤ B ^ 19 * m ^ c := by
  apply Exists.intro
  intro B m n s _ _ hn hs
  polynomial [hn, hs]

end NumberPartitioning
