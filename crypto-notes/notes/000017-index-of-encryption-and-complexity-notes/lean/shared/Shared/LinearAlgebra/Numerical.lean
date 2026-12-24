import Shared.LinearAlgebra.Enclosures
import Shared.LinearAlgebra.Logb

/-! # The tactic `numerical`

It proves inequalities between explicit real numbers by interval arithmetic, which the kernel carries out:

    example : (1 - 1 / 2 ^ 20 : ℝ) ^ 100000000 ≤ 2 ^ (-128 : ℝ) := by numerical
    example (x : ℝ) (h : x ∈ Set.Icc (0.1 : ℝ) 2) : -0.4 < x * Real.log x := by numerical [h]
-/

namespace Shared.Numerical

open Real

variable {x y : ℝ} {A B : Enclosure} (p : ℕ)

/-! ## Operations that reduce to the basic ones -/

def sub (A B : Enclosure) : Enclosure := add p A (neg B)

theorem encloses_sub (hA : Encloses A x) (hB : Encloses B y) : Encloses (sub p A B) (x - y) :=
  sub_eq_add_neg x y ▸ encloses_add p hA (encloses_neg hB)

def div (A B : Enclosure) : Enclosure := mul p A (inv p B)

theorem encloses_div (hA : Encloses A x) (hB : Encloses B y) : Encloses (div p A B) (x / y) :=
  div_eq_mul_inv x y ▸ encloses_mul p hA (encloses_inv p hB)

theorem encloses_min (hA : Encloses A x) (hB : Encloses B y) :
    Encloses (neg (endwise p max (neg A) (neg B))) (min x y) := by
  simpa only [max_neg_neg, neg_neg] using encloses_neg (encloses_max p (encloses_neg hA) (encloses_neg hB))

theorem encloses_rat (q : ℚ) : Encloses (div p (ofInt q.num) (ofInt (.ofNat q.den))) q := by
  rw [Rat.cast_def]; exact encloses_div p (encloses_int _) (encloses_nat _)

def decimal (m : ℕ) (s : Bool) (k : ℕ) : Enclosure :=
  (bif s then div p else mul p) (ofInt (.ofNat m)) (pow p (ofInt (.ofNat 10)) k)

theorem encloses_decimal (m : ℕ) (s : Bool) (k : ℕ) : Encloses (decimal p m s k) (OfScientific.ofScientific m s k) := by
  have h := encloses_pow p (encloses_nat 10) k
  have e : (OfScientific.ofScientific m s k : ℝ) = bif s then (m : ℝ) / 10 ^ k else (m : ℝ) * 10 ^ k := by
    rw [Lean.Grind.LawfulOfScientific.ofScientific_def]; cases s <;> rfl
  rw [Nat.cast_ofNat] at h
  rw [e, decimal]
  cases s <;> simp only [Bool.cond_false, Bool.cond_true]
  · exact encloses_mul p (encloses_nat m) h
  · exact encloses_div p (encloses_nat m) h

def intPow (A : Enclosure) : ℤ → Enclosure
  | .ofNat n => pow p A n
  | .negSucc n => inv p (pow p A (n + 1))

theorem encloses_zpow (h : Encloses A x) : ∀ n : ℤ, Encloses (intPow p A n) (x ^ n)
  | (n : ℕ) => zpow_natCast x n ▸ encloses_pow p h n
  | .negSucc n => zpow_negSucc x n ▸ encloses_inv p (encloses_pow p h (n + 1))

def logBase (A B : Enclosure) : Enclosure := div p (logTwo p B) (logTwo p A)

theorem encloses_logb (hA : Encloses A x) (hB : Encloses B y) : Encloses (logBase p A B) (logb x y) := by
  have := encloses_div p (encloses_logTwo p hB) (encloses_logTwo p hA)
  rwa [logb, logb, div_div_div_cancel_right₀ (log_pos one_lt_two).ne'] at this

def logarithm (A : Enclosure) : Enclosure := logBase p (exponential p (ofInt 1)) A

theorem encloses_log (h : Encloses A x) : Encloses (logarithm p A) (log x) := by
  have := encloses_logb p (encloses_exp p encloses_one) h
  rwa [logb, log_exp, div_one] at this

def realPow (A B : Enclosure) : Enclosure := eval A fun a =>
  if 0 < a.lo then exponential p (mul p (logarithm p (some a)) B) else none

theorem encloses_rpow (hA : Encloses A x) (hB : Encloses B y) : Encloses (realPow p A B) (x ^ y) :=
  hA.eval fun _ ha => encloses_guard fun h0 => by
    rw [rpow_def_of_pos (ha.pos h0)]; exact encloses_exp p (encloses_mul p (encloses_log p (encloses_some ha)) hB)

theorem encloses_pi :
    Encloses (between p (decimal p 314159265358979323846 true 20) (decimal p 314159265358979323847 true 20)) π :=
  encloses_between p (encloses_decimal p _ _ _) (encloses_decimal p _ _ _) pi_gt_d20.le pi_lt_d20.le

/-! ## Factorials, sums and products -/

/-- `n * (n - 1) * ⋯ * (n - k + 1)`, with the product split in halves up to `d` times. -/
def falling : (d n k : ℕ) → ℕ
  | 0, n, k => n.descFactorial k
  | d + 1, n, k => strictNat n fun n => strictNat k fun k =>
    if k ≤ 16 then n.descFactorial k else falling d (n - k / 2) (k - k / 2) * falling d n (k / 2)

theorem falling_eq (d n k : ℕ) : falling d n k = n.descFactorial k := by
  induction d generalizing n k with
  | zero => rfl
  | succ d ih => simp only [falling, strictNat_eq, ih, Nat.descFactorial_mul_descFactorial (Nat.div_le_self k 2), ite_self]

def ofFalling (n k : ℕ) : Enclosure := strictNat n fun n => trim p (ofInt (.ofNat (falling 30 n k)))

theorem encloses_descFactorial (n k : ℕ) : Encloses (ofFalling p n k) (n.descFactorial k) := by
  rw [ofFalling, strictNat_eq, falling_eq]; exact encloses_trim p (encloses_nat _)

theorem encloses_factorial (n : ℕ) : Encloses (ofFalling p n n) n.factorial :=
  n.descFactorial_self ▸ encloses_descFactorial p n n

def ofChoose (n k : ℕ) : Enclosure :=
  strictNat n fun n => strictNat k fun k => trim p (ofInt (.ofNat (falling 30 n k / falling 30 k k)))

theorem encloses_choose (n k : ℕ) : Encloses (ofChoose p n k) (n.choose k) := by
  simp only [ofChoose, strictNat_eq, falling_eq, Nat.descFactorial_self,
    ← Nat.choose_eq_descFactorial_div_factorial]
  exact encloses_trim p (encloses_nat _)

/-- Combines `C` with `F (n - 1), …, F 0`. -/
def fold (op : Enclosure → Enclosure → Enclosure) (F : ℕ → Enclosure) : ℕ → Enclosure → Enclosure
  | 0, C => C
  | n + 1, C => eval (op C (F n)) fun c => fold op F n (some c)

variable {F : ℕ → Enclosure} {f : ℕ → ℝ}

open Finset

theorem encloses_sum_range (h : ∀ i, Encloses (F i) (f i)) (n : ℕ) :
    Encloses (fold (add p) F n (ofInt 0)) (∑ i ∈ range n, f i) := by
  suffices ∀ C c, Encloses C c → Encloses (fold (add p) F n C) (c + ∑ i ∈ range n, f i) by
    simpa only [zero_add] using this _ _ encloses_zero
  induction n with
  | zero => intro C c hC; rwa [sum_range_zero, add_zero]
  | succ n ih =>
    intro C c hC
    rw [sum_range_succ_comm, ← add_assoc]
    exact (encloses_add p hC (h n)).eval fun _ hc => ih _ _ (encloses_some hc)

theorem encloses_prod_range (h : ∀ i, Encloses (F i) (f i)) (n : ℕ) :
    Encloses (fold (mul p) F n (ofInt 1)) (∏ i ∈ range n, f i) := by
  suffices ∀ C c, Encloses C c → Encloses (fold (mul p) F n C) (c * ∏ i ∈ range n, f i) by
    simpa only [one_mul] using this _ _ encloses_one
  induction n with
  | zero => intro C c hC; rwa [prod_range_zero, mul_one]
  | succ n ih =>
    intro C c hC
    rw [prod_range_succ_comm, ← mul_assoc]
    exact (encloses_mul p hC (h n)).eval fun _ hc => ih _ _ (encloses_some hc)

theorem encloses_sum_Ico (h : ∀ i, Encloses (F i) (f i)) (m n : ℕ) :
    Encloses (fold (add p) (fun i => F (m + i)) (n - m) (ofInt 0)) (∑ i ∈ Ico m n, f i) := by
  rw [sum_Ico_eq_sum_range]; exact encloses_sum_range p (fun _ => h _) _

theorem encloses_prod_Ico (h : ∀ i, Encloses (F i) (f i)) (m n : ℕ) :
    Encloses (fold (mul p) (fun i => F (m + i)) (n - m) (ofInt 1)) (∏ i ∈ Ico m n, f i) := by
  rw [prod_Ico_eq_prod_range]; exact encloses_prod_range p (fun _ => h _) _

theorem encloses_sum_Icc (h : ∀ i, Encloses (F i) (f i)) (m n : ℕ) :
    Encloses (fold (add p) (fun i => F (m + i)) (n + 1 - m) (ofInt 0)) (∑ i ∈ Icc m n, f i) :=
  Ico_add_one_right_eq_Icc m n ▸ encloses_sum_Ico p h m (n + 1)

theorem encloses_prod_Icc (h : ∀ i, Encloses (F i) (f i)) (m n : ℕ) :
    Encloses (fold (mul p) (fun i => F (m + i)) (n + 1 - m) (ofInt 1)) (∏ i ∈ Icc m n, f i) :=
  Ico_add_one_right_eq_Icc m n ▸ encloses_prod_Ico p h m (n + 1)

/-! ## Variables that range over intervals -/

/-- Each of the listed numbers lies in its side of the box. -/
def InBox (box : ℕ → Enclosure) (xs : List ℝ) : Prop := ∀ i, Encloses (box i) (xs.getD i 0)

variable {box : ℕ → Enclosure} {xs : List ℝ}

def consBox (A : Enclosure) (box : ℕ → Enclosure) : ℕ → Enclosure
  | 0 => A
  | i + 1 => box i

theorem inBox_nil : InBox (fun _ => none) [] := fun _ => encloses_none

theorem inBox_cons {z : ℝ} (hA : Encloses A x) (hB : Encloses B y) (hz : x ≤ z ∧ z ≤ y) (h : InBox box xs) :
    InBox (consBox (between p A B) box) (z :: xs)
  | 0 => encloses_between p hA hB hz.1 hz.2
  | i + 1 => h i

theorem InBox.head (h : InBox box (x :: xs)) : Encloses (box 0) x := h 0

theorem InBox.tail (h : InBox box (x :: xs)) : InBox (fun i => box (i + 1)) xs := fun i => h (i + 1)

/-- Halves the `n` sides of the box in turn, at most `d` times, until `ok` holds on every piece. -/
def bisect (ok : (ℕ → Enclosure) → Bool) (n : ℕ) : ℕ → (ℕ → Enclosure) → Bool
  | 0, box => ok box
  | d + 1, box => ok box || strictNat (d % n) fun i => match eval (box i) some with
    | none => false
    | some a => bisect ok n d (fun j => if j = i then some ⟨2 * a.lo, a.lo + a.hi, a.e - 1⟩ else box j) &&
        bisect ok n d fun j => if j = i then some ⟨a.lo + a.hi, 2 * a.hi, a.e - 1⟩ else box j

theorem of_bisect {P : Prop} {ok : (ℕ → Enclosure) → Bool} (n d : ℕ) (H : ∀ box, InBox box xs → ok box = true → P)
    (hb : InBox box xs) (h : bisect ok n d box = true) : P := by
  induction d generalizing box with
  | zero => exact H box hb h
  | succ d ih =>
    rw [bisect, strictNat_eq, Bool.or_eq_true] at h
    refine h.elim (H box hb) fun h => ?_
    have ha : Encloses (eval (box (d % n)) some) (xs.getD (d % n) 0) := (hb _).eval fun _ => encloses_some
    generalize eval (box (d % n)) some = A at h ha
    rcases A with _ | a
    · cases h
    rw [Bool.and_eq_true] at h
    have half (c : Interval) (hc : c.Has (xs.getD (d % n) 0)) : InBox (fun j => if j = d % n then some c else box j) xs := by
      intro j
      by_cases hj : j = d % n
      · simp only [hj, ite_true]; exact encloses_some hc
      · simp only [ite_eq_right hj]; exact hb j
    obtain ⟨t, t1, t2, e⟩ := Interval.has_iff.1 (ha.has a rfl)
    replace e : xs.getD (d % n) 0 = 2 * t * 2 ^ (a.e - 1) := by rw [e, zpow_sub₀ two_ne_zero, zpow_one]; ring
    rcases le_total (2 * t) (a.lo + a.hi) with ht | ht
    · exact ih (half _ (Interval.has_iff.2 ⟨2 * t, by push_cast; linarith, by push_cast; linarith, e⟩)) h.1
    · exact ih (half _ (Interval.has_iff.2 ⟨2 * t, by push_cast; linarith, by push_cast; linarith, e⟩)) h.2

def isNonneg : Enclosure → Bool
  | none => false
  | some a => 0 ≤ a.lo

def isPos : Enclosure → Bool
  | none => false
  | some a => 0 < a.lo

theorem le_of_encloses (hA : Encloses A x) (hB : Encloses B y) : isNonneg (sub p B A) = true → x ≤ y := by
  have := encloses_sub p hB hA
  generalize sub p B A = C at this
  rcases C with _ | c
  · nofun
  · exact fun h => sub_nonneg.1 ((this.has c rfl).nonneg (of_decide_eq_true h))

theorem lt_of_encloses (hA : Encloses A x) (hB : Encloses B y) : isPos (sub p B A) = true → x < y := by
  have := encloses_sub p hB hA
  generalize sub p B A = C at this
  rcases C with _ | c
  · nofun
  · exact fun h => sub_pos.1 ((this.has c rfl).pos (of_decide_eq_true h))

/-! ## The tactic -/

open Lean Meta Elab Tactic

/-- A proof of `Encloses _ e`, given such proofs for the variables. -/
partial def enclose (p : Expr) (vars : Array (Expr × Expr)) (e : Expr) : MetaM Expr := do
  let e := e.cleanupAnnotations.headBeta
  for (v, h) in vars do
    if v.toHeadIndex == e.toHeadIndex then if ← withReducible (isDefEq v e) then return h
  let go := enclose p vars
  let op (lem : Name) (args : Array Expr) : MetaM Expr := do mkAppM lem (#[p] ++ (← args.mapM go))
  let bigOp (s f : Expr) (range Ico Icc : Name) : MetaM Expr := do
    let h : MetaM Expr := withLocalDeclD `i (mkConst ``Nat) fun i => do mkLambdaFVars #[i] (← go (f.beta #[i]))
    match_expr s with
    | Finset.range n => mkAppM range #[p, ← h, n]
    | Finset.Ico _ _ _ m n => mkAppM Ico #[p, ← h, m, n]
    | Finset.Icc _ _ _ m n => mkAppM Icc #[p, ← h, m, n]
    | _ => throwError "numerical: the index set must be a range, Ico or Icc of natural numbers, not{indentExpr s}"
  let h ← match_expr e with
    | HAdd.hAdd _ _ _ _ a b => op ``encloses_add #[a, b]
    | HSub.hSub _ _ _ _ a b => op ``encloses_sub #[a, b]
    | HMul.hMul _ _ _ _ a b => op ``encloses_mul #[a, b]
    | HDiv.hDiv _ _ _ _ a b => op ``encloses_div #[a, b]
    | Max.max _ _ a b => op ``encloses_max #[a, b]
    | Min.min _ _ a b => op ``encloses_min #[a, b]
    | Neg.neg _ _ a => mkAppM ``encloses_neg #[← go a]
    | abs _ _ _ a => mkAppM ``encloses_abs #[← go a]
    | Inv.inv _ _ a => op ``encloses_inv #[a]
    | Real.sqrt a => op ``encloses_sqrt #[a]
    | Real.exp a => op ``encloses_exp #[a]
    | Real.log a => op ``encloses_log #[a]
    | Real.logb b a => if b.nat? == some 2 then op ``encloses_logTwo #[a] else op ``encloses_logb #[b, a]
    | Real.pi => op ``encloses_pi #[]
    | HPow.hPow _ t _ _ a b =>
      if t.isConstOf ``Nat then mkAppM ``encloses_pow #[p, ← go a, b]
      else if t.isConstOf ``Int then mkAppM ``encloses_zpow #[p, ← go a, b]
      else op ``encloses_rpow #[a, b]
    | OfNat.ofNat _ n _ => match n.rawNatLit? with
      | some 0 => pure (mkConst ``encloses_zero)
      | some 1 => pure (mkConst ``encloses_one)
      | _ => mkAppM ``encloses_nat #[n]
    | OfScientific.ofScientific _ _ m s k => mkAppM ``encloses_decimal #[p, m, s, k]
    | Nat.cast _ _ n => match_expr n with
      | Nat.choose a b => mkAppM ``encloses_choose #[p, a, b]
      | Nat.descFactorial a b => mkAppM ``encloses_descFactorial #[p, a, b]
      | Nat.factorial a => mkAppM ``encloses_factorial #[p, a]
      | _ => mkAppM ``encloses_nat #[n]
    | Int.cast _ _ n => mkAppM ``encloses_int #[n]
    | Rat.cast _ _ q => mkAppM ``encloses_rat #[p, q]
    | Finset.sum _ _ _ s f => bigOp s f ``encloses_sum_range ``encloses_sum_Ico ``encloses_sum_Icc
    | Finset.prod _ _ _ s f => bigOp s f ``encloses_prod_range ``encloses_prod_Ico ``encloses_prod_Icc
    | ite _ c i a b => mkAppM ``encloses_ite #[c, i, ← go a, ← go b]
    | _ =>
      let e' ← whnfCore e
      let some e' ← (if e' != e then pure (some e') else unfoldDefinition? e)
        | throwError "numerical: cannot evaluate{indentExpr e}"
      go e'
  mkExpectedTypeHint h (mkApp (← inferType h).appFn! e)

/-- `numerical` proves `a ≤ b` or `a < b` for explicit real numbers, by interval arithmetic in the kernel. It knows
`+ - * / ⁻¹`, natural, integer and real powers, `√`, `exp`, `log`, `logb`, `|·|`, `min`, `max`, `π` (to 20 places), casts,
factorials, binomial coefficients, and sums and products over `range`, `Ico` and `Icc`; other definitions are unfolded.
The two sides must differ, unless they are computed without rounding.

`numerical [h₁, h₂]`, with hypotheses of the form `x ∈ Set.Icc a b` or `a ≤ x ∧ x ≤ b`, proves the inequality on the whole
box by subdividing it. `numerical 200` works with 200 bits; the default is 96, or 32 with variables. -/
syntax (name := numerical) "numerical" (ppSpace colGt num)? (" [" term,* "]")? : tactic

@[tactic numerical] def evalNumerical : Tactic := fun stx => withMainContext do
  let hs : Array Syntax := if stx[2].isNone then #[] else stx[2][1].getSepArgs
  let bits := stx[1][0].isNatLit?.getD (if hs.isEmpty then 96 else 32)
  let p := mkRawNatLit bits
  let mut start := mkConst ``inBox_nil
  for s in hs do
    let h ← Tactic.elabTerm s none
    let t ← whnf (← instantiateMVars (← inferType h))
    let some (l, r) := t.and? | throwErrorAt s "numerical: expected `x ∈ Set.Icc a b` or `a ≤ x ∧ x ≤ b`"
    start ← mkAppM ``inBox_cons #[p, ← enclose p #[] (← whnfR l).appFn!.appArg!,
      ← enclose p #[] (← whnfR r).appArg!, h, start]
  let startType ← inferType start
  let (box₀, xs) := (startType.appFn!.appArg!, startType.appArg!)
  let goal ← whnfR (← getMainTarget)
  let (lem, a, b) ← match_expr goal with
    | LE.le _ _ a b => pure (``le_of_encloses, a, b)
    | LT.lt _ _ a b => pure (``lt_of_encloses, a, b)
    | _ => throwError "numerical: the goal is not an inequality"
  unless ← isDefEq (← inferType a) (mkConst ``Real) do throwError "numerical: the goal is not about real numbers"
  let (ok, sound) ← withLocalDeclD `box (← inferType box₀) fun box =>
    withLocalDeclD `h (mkApp2 (mkConst ``InBox) box xs) fun hbox => do
      let mut vars := #[]
      let mut rest := hbox
      for _ in hs do
        let h ← mkAppM ``InBox.head #[rest]
        vars := vars.push ((← inferType h).appArg!, h)
        rest ← mkAppM ``InBox.tail #[rest]
      let h ← mkAppM lem #[p, ← enclose p vars a, ← enclose p vars b]
      pure (← mkLambdaFVars #[box] (← inferType h).bindingDomain!.appFn!.appArg!, ← mkLambdaFVars #[box, hbox] h)
  let proof := mkAppN (mkConst ``of_bisect)
    #[box₀, xs, goal, ok, mkRawNatLit hs.size, mkRawNatLit (hs.size * bits / 2), sound, start]
  let test ← zetaReduce (← inferType proof).bindingDomain!
  if test.hasFVar then throwError "numerical: the goal has variables for which no interval is given"
  let passed ← try
      withOptions (Elab.async.set · false) (mkAuxLemma [] test (← mkEqRefl (mkConst ``Bool.true)))
    catch _ => throwError "numerical: not confirmed with {bits} bits; the inequality is false, or needs more precision"
  closeMainGoal `numerical (mkApp proof (mkConst passed))

end Shared.Numerical

/-! ## Constants -/

namespace Real

theorem log_ten_gt_d9 : 2.3025850929 < log 10 := by numerical
theorem log_ten_lt_d9 : log 10 < 2.3025850931 := by numerical

end Real
