import Mathlib

/-! Polynomially bounded functions, and the tactic `poly_bd`. -/

noncomputable section

namespace Complexity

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
theorem log2 (hf : PolyBd f) : PolyBd fun n => (f n).log2 := hf.of_le fun _ => Nat.log2_le_self _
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

theorem polyBd_eval (p : Polynomial ℕ) : PolyBd fun n => p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k a => simpa only [Polynomial.eval_monomial] using (PolyBd.const a).mul (PolyBd.var.pow k)

theorem polyBd_iff_polynomial {s : ℕ → ℕ} : PolyBd s ↔ ∃ p : Polynomial ℕ, ∀ n, s n ≤ p.eval n :=
  ⟨fun h => let ⟨c, le⟩ := h.le_canon; ⟨.X ^ c + .C c, by simpa using le⟩, fun ⟨p, le⟩ => (polyBd_eval p).of_le le⟩

end Complexity

end

section

namespace Complexity.PolyBd
open Lean Meta Elab Tactic

/-- Builds a proof of `PolyBd f` by following the structure of `f`. -/
partial def prove (f : Expr) : MetaM Expr := do
  let f ← instantiateMVars f
  let goal := mkApp (mkConst ``Complexity.PolyBd) f
  let lam (b : Expr) : Expr := (Expr.lam `n (mkConst ``Nat) b .default).eta
  let body := (mkApp f (.bvar 0)).headBeta.cleanupAnnotations
  let hint (p : Expr) : MetaM Expr := do
    unless ← isDefEq (← inferType p) goal do throwError "poly_bd: cannot match{indentExpr goal}"
    mkExpectedTypeHint p goal
  let again (b : Expr) : MetaM Expr := do hint (← prove (.lam `n (mkConst ``Nat) b .default))
  if !body.hasLooseBVars then return ← hint (mkApp (mkConst ``const) body)
  if body == .bvar 0 then return ← hint (mkConst ``var)
  if let some h ← withReducible <| findLocalDeclWithType? (mkApp (mkConst ``Complexity.PolyBd) (lam body)) then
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
  | _ =>
    if let .app g a := body then
      if !g.hasLooseBVars && a != .bvar 0 then
        if let some _ ← withReducible <| findLocalDeclWithType? (mkApp (mkConst ``Complexity.PolyBd) g) then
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
  let_expr Complexity.PolyBd f := t | throwError "poly_bd: the goal is not `PolyBd _`"
  closeMainGoal `poly_bd (← prove f)

end Complexity.PolyBd
