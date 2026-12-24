import Mathlib

/-! Polynomial bounds and expressions for lengths. -/

noncomputable section

namespace Crypto

/-- The standard polynomial bound t ^ c + c. -/
def poly (c t : ℕ) : ℕ := t ^ c + c

/-- Bounded by a polynomial at every argument. -/
def PolyBd (s : ℕ → ℕ) : Prop := ∃ a d : ℕ, ∀ n, s n ≤ a * (n + 1) ^ d

namespace PolyBd
variable {f g : ℕ → ℕ}

theorem of_le (h : PolyBd g) (le : ∀ n, f n ≤ g n) : PolyBd f :=
  let ⟨a, d, h⟩ := h
  ⟨a, d, fun n => Nat.le_trans (le n) (h n)⟩
theorem const (k : ℕ) : PolyBd fun _ => k := ⟨k, 0, fun _ => Nat.le_of_eq (Nat.mul_one k).symm⟩
theorem var : PolyBd fun n => n := ⟨1, 1, fun n => by rw [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ n⟩
theorem add (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun n => f n + g n := by
  obtain ⟨a, d, hf⟩ := hf
  obtain ⟨b, e, hg⟩ := hg
  refine ⟨a + b, d + e, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans (hf n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right d e))))
    (Nat.le_trans (hg n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left e d))))
theorem mul (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun n => f n * g n := by
  obtain ⟨a, d, hf⟩ := hf
  obtain ⟨b, e, hg⟩ := hg
  refine ⟨a * b, d + e, fun n => Nat.le_trans (Nat.mul_le_mul (hf n) (hg n)) (Nat.le_of_eq ?_)⟩
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]
theorem pow (hf : PolyBd f) (k : ℕ) : PolyBd fun n => f n ^ k := by
  induction k with
  | zero => exact const 1
  | succ k ih => exact ih.mul hf
theorem sub (hf : PolyBd f) : PolyBd fun n => f n - g n := hf.of_le fun _ => Nat.sub_le ..
theorem tsub (hf : PolyBd f) (g : ℕ → ℕ) : PolyBd fun n => f n - g n := hf.sub
theorem div (hf : PolyBd f) : PolyBd fun n => f n / g n := hf.of_le fun _ => Nat.div_le_self ..
theorem log2 (hf : PolyBd f) : PolyBd fun n => (f n).log2 := hf.of_le fun n => by
  by_cases h : f n = 0
  · rw [h]; exact Nat.le_refl _
  · exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.log2_self_le h)
theorem comp (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun n => f (g n) :=
  let ⟨a, d, h⟩ := hf
  ((const a).mul ((hg.add (const 1)).pow d)).of_le fun _ => h _
theorem canon (c : ℕ) : PolyBd fun n => n ^ c + c := (var.pow c).add (const c)
theorem canon_mono {c c' : ℕ} (le : c ≤ c') (n : ℕ) : n ^ c + c ≤ n ^ c' + c' := by
  cases n with
  | zero =>
    cases c with
    | zero => cases c' <;> simp
    | succ c => rw [Nat.zero_pow (Nat.succ_pos c), Nat.zero_add]; exact Nat.le_trans le (Nat.le_add_left ..)
  | succ n => exact Nat.add_le_add (Nat.pow_le_pow_right (Nat.succ_pos n) le) le
theorem le_canon (hf : PolyBd f) : ∃ c, ∀ n, f n ≤ n ^ c + c := by
  obtain ⟨a, d, h⟩ := hf
  refine ⟨a * 2 ^ d + (a + 2 * d), fun n => Nat.le_trans (h n) ?_⟩
  by_cases small : n ≤ 1
  · have := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (show n + 1 ≤ 2 by omega) d)
    omega
  · have h₁ : a ≤ n ^ a := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) a)
    have h₂ : n + 1 ≤ n ^ 2 := by
      have := Nat.mul_le_mul_left n (show 2 ≤ n by omega)
      rw [Nat.pow_two]; omega
    have h₃ := Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₂ d)
    rw [← Nat.pow_mul, ← Nat.pow_add] at h₃
    exact Nat.le_trans h₃ (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)) (Nat.le_add_right ..))
end PolyBd

/-- The length in binary digits, where zero has length one. -/
def bitLen (n : ℕ) : ℕ := n.log2 + 1

/-- The smallest power of two exceeding a positive number; the value at zero is two. -/
def nextPow2 (n : ℕ) : ℕ := 2 ^ bitLen n

/-- Length expressions in a single variable. -/
inductive LenExpr : Type
  | const (k : ℕ)
  | var
  | add (a b : LenExpr)
  | mul (a b : LenExpr)
  | sub (a b : LenExpr)
  | div (a : LenExpr) (k : ℕ)
  | pow (a : LenExpr) (k : ℕ)
  | log2 (a : LenExpr)
  | nextPow2 (a : LenExpr)

/-- Evaluates a length expression. -/
def LenExpr.eval : LenExpr → ℕ → ℕ
  | const k, _ => k
  | var, n => n
  | add a b, n => a.eval n + b.eval n
  | mul a b, n => a.eval n * b.eval n
  | sub a b, n => a.eval n - b.eval n
  | div a k, n => a.eval n / k
  | pow a k, n => a.eval n ^ k
  | log2 a, n => (a.eval n).log2
  | nextPow2 a, n => Crypto.nextPow2 (a.eval n)

theorem nextPow2_le (n : ℕ) : nextPow2 n ≤ 2 * n + 2 := by
  by_cases h : n = 0
  · subst h; decide
  · have := Nat.log2_self_le h
    rw [nextPow2, bitLen, Nat.pow_succ]; omega

theorem LenExpr.polyBd (l : LenExpr) : PolyBd l.eval := by
  induction l with
  | const k => exact .const k
  | var => exact .var
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | sub _ _ h _ => exact h.sub
  | div _ _ h => exact h.div
  | pow _ k h => exact h.pow k
  | log2 _ h => exact h.log2
  | nextPow2 _ h => exact (((PolyBd.const 2).mul h).add (.const 2)).of_le fun _ => nextPow2_le _

end Crypto

end

namespace Crypto.PolyBd
open Lean Meta Elab Tactic

/-- Builds a proof of `PolyBd f` by following the structure of `f`. -/
partial def prove (f : Expr) : MetaM Expr := do
  let f ← instantiateMVars f
  let goal := mkApp (mkConst ``Crypto.PolyBd) f
  let lam (b : Expr) : Expr := (Expr.lam `n (mkConst ``Nat) b .default).eta
  let body := (mkApp f (.bvar 0)).headBeta.cleanupAnnotations
  let hint (p : Expr) : MetaM Expr := do
    unless ← isDefEq (← inferType p) goal do throwError "poly_bd: cannot match{indentExpr goal}"
    mkExpectedTypeHint p goal
  let again (b : Expr) : MetaM Expr := do hint (← prove (.lam `n (mkConst ``Nat) b .default))
  if !body.hasLooseBVars then return ← hint (mkApp (mkConst ``const) body)
  if body == .bvar 0 then return ← hint (mkConst ``var)
  if let some h ← withReducible <| findLocalDeclWithType? (mkApp (mkConst ``Crypto.PolyBd) (lam body)) then
    return ← hint (.fvar h)
  let two (n : Name) (a b : Expr) : MetaM Expr := do
    hint (mkApp4 (mkConst n) (lam a) (lam b) (← prove (lam a)) (← prove (lam b)))
  match body.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) => two ``add a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) => two ``mul a b
  | (``HAdd.hAdd, #[_, _, _, _, a, b, x]) => two ``add (mkApp a x).headBeta (mkApp b x).headBeta
  | (``HMul.hMul, #[_, _, _, _, a, b, x]) => two ``mul (mkApp a x).headBeta (mkApp b x).headBeta
  | (``Nat.succ, #[a]) => two ``add a (mkNatLit 1)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => hint (mkApp3 (mkConst ``sub) (lam a) (lam b) (← prove (lam a)))
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => hint (mkApp3 (mkConst ``div) (lam a) (lam b) (← prove (lam a)))
  | (``Nat.log2, #[a]) => hint (mkApp2 (mkConst ``log2) (lam a) (← prove (lam a)))
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
    if k.hasLooseBVars then throwError "poly_bd: variable exponent{indentExpr goal}"
    hint (mkApp3 (mkConst ``pow) (lam a) (← prove (lam a)) k)
  | (``Crypto.LenExpr.eval, #[l, a]) =>
    if l.hasLooseBVars then throwError "poly_bd: variable expression{indentExpr goal}"
    hint (mkApp4 (mkConst ``comp) (mkApp (mkConst ``Crypto.LenExpr.eval) l) (lam a)
      (mkApp (mkConst ``Crypto.LenExpr.polyBd) l) (← prove (lam a)))
  | _ =>
    if let .app g a := body then
      if !g.hasLooseBVars && a != .bvar 0 then
        if let some _ ← withReducible <| findLocalDeclWithType? (mkApp (mkConst ``Crypto.PolyBd) g) then
          return ← two ``comp (mkApp g (.bvar 0)) a
    let unfolded ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      let b := body.instantiate1 n
      let b' ← whnfCore b
      let b' ← if b' != b then pure (some b') else unfoldDefinition? b
      return b'.map (·.abstract #[n])
    let some b := unfolded | throwError "poly_bd: cannot prove{indentExpr goal}"
    again b

/-- Closes a goal `PolyBd f` by following the structure of `f`. -/
scoped elab "poly_bd" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let_expr Crypto.PolyBd f := t | throwError "poly_bd: the goal is not `PolyBd _`"
  closeMainGoal `poly_bd (← prove f)

end Crypto.PolyBd
