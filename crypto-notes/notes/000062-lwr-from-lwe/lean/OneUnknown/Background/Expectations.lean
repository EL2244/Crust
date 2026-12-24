import Shared.Probability.Basic

/-!
# Calculating with expectations

Two laws are equal if every function has the same mean under both. So most arguments about distributions are written as
a calculation with nested means, in which each line changes one variable while the others are held fixed.
-/

noncomputable section
namespace OneUnknown

/-- The mean of `f` over `x` drawn from `μ`. -/
scoped macro:max "𝔼 " x:Lean.Parser.Term.funBinder " ← " μ:term ", " f:term:67 : term => `(Law.ex $μ fun $x => $f)

/-- The mean of `f` over a uniform `x`. -/
scoped macro:max "𝔼 " x:ident " : " T:term ", " f:term:67 : term => `(Law.ex (unif $T) fun $x => $f)

/-! ## Fixing a draw -/

section
open Lean Meta Elab Tactic

/-- Rewrite nested means so that the draw called `name` is the outermost, and return the proof of equality too. -/
partial def drawFirst (name : Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := e.consumeMData.headBeta
  let_expr Law.ex _ μ f := e | return none
  let .lam n type body _ := f | return none
  if n.eraseMacroScopes == name then return some (e, ← mkEqRefl e)
  withLocalDeclD n type fun x => do
    let some (inner, proof) ← drawFirst name (body.instantiate1 x) | return none
    let ν := inner.appFn!.appArg!
    if ν.containsFVar x.fvarId! then throwError "the law of {name} depends on {n}"
    let g ← mkLambdaFVars #[x] inner.appArg!
    let swapped ← withLocalDeclD name inner.appArg!.bindingDomain! fun y => do
      let body := mkApp e.appFn! (← mkLambdaFVars #[x] (inner.appArg!.beta #[y]))
      return mkApp inner.appFn! (← mkLambdaFVars #[y] body)
    let inside ← mkAppOptM ``Law.ex_congr #[none, μ, f, ← mkLambdaFVars #[x] inner, ← mkLambdaFVars #[x] proof]
    return some (swapped, ← mkEqTrans inside (← mkAppM ``Law.ex_comm #[μ, ν, g]))

/-- To compare two nested means, `fix x` holds the draw called `x` fixed on both sides, wherever it stands. A side that
does not draw `x` is left as it is. -/
scoped elab "fix " names:(ppSpace colGt ident)+ : tactic => do
  for name in names do
    let name := name.getId
    liftMetaTactic fun goal => do
      let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
      let (lhs, rhs) := (target.appFn!.appArg!, target.appArg!)
      let (left, right) := (← drawFirst name lhs, ← drawFirst name rhs)
      let some (found, _) := left <|> right | throwError "there is no draw called {name}"
      let μ := found.appFn!.appArg!
      let constant (e : Expr) : MetaM (Expr × Expr) := do
        return (mkApp found.appFn! (.lam name found.appArg!.bindingDomain! e .default),
          ← mkEqSymm (← mkAppM ``Law.ex_const #[μ, e]))
      let (l, hl) ← left.getDM (constant lhs)
      let (r, hr) ← right.getDM (constant rhs)
      let rest ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD name found.appArg!.bindingDomain! fun x =>
        mkForallFVars #[x] (mkApp2 target.appFn!.appFn! (l.appArg!.beta #[x]) (r.appArg!.beta #[x])))
      let args : Array (Option Expr) := #[none, μ, l.appArg!, r.appArg!, rest]
      let hr ← mkEqSymm hr
      if target.isEq then
        goal.assign (← mkEqTrans hl (← mkEqTrans (← mkAppOptM ``Law.ex_congr args) hr))
      else
        goal.assign (← mkAppM ``le_of_eq_of_le #[hl, ← mkAppM ``le_of_le_of_eq #[← mkAppOptM ``Law.ex_mono args, hr]])
      return [(← rest.mvarId!.intro name).2]
  evalTactic (← `(tactic| try with_reducible rfl))

end

/-! ## Changing a uniform variable -/

section
variable {G H : Type} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]

theorem ex_add_left (c : G) (F : G → ℝ) : 𝔼 x : G, F (c + x) = 𝔼 x : G, F x := ex_unif_comp (law_add_left c) F

theorem ex_add_right (c : G) (F : G → ℝ) : 𝔼 x : G, F (x + c) = 𝔼 x : G, F x := ex_unif_comp (law_add_right c) F

theorem ex_sub_left (c : G) (F : G → ℝ) : 𝔼 x : G, F (c - x) = 𝔼 x : G, F x := ex_unif_equiv (Equiv.subLeft c) F

theorem ex_sub_right (c : G) (F : G → ℝ) : 𝔼 x : G, F (x - c) = 𝔼 x : G, F x := ex_unif_equiv (Equiv.subRight c) F

/-- An additive map onto a group takes a uniform element to a uniform element. -/
theorem ex_additive (f : G → H) (additive : ∀ x y, f (x + y) = f x + f y) (onto : Function.Surjective f) (F : H → ℝ) :
    𝔼 x : G, F (f x) = 𝔼 y : H, F y :=
  ex_unif_comp (law_of_surjective (AddMonoidHom.mk' f additive) onto) F

end

/-- Two independent uniform values can be joined into one by any bijection. -/
theorem ex_join {α β γ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] [Finite γ] [Nonempty γ]
    (join : α → β → γ) (split : γ → α × β) (left : ∀ a b, split (join a b) = (a, b))
    (right : ∀ c, join (split c).1 (split c).2 = c) (F : γ → ℝ) : 𝔼 a : α, 𝔼 b : β, F (join a b) = 𝔼 c : γ, F c :=
  (ex_unif_pair fun x => F (join x.1 x.2)).symm.trans
    (ex_unif_equiv (⟨fun x => join x.1 x.2, split, fun x => left x.1 x.2, right⟩ : α × β ≃ γ) F)

/-! ## Independent draws -/

theorem iid_zero {α : Type} [Zero α] (ι : Type) [Finite ι] : (Law.pure (0 : α)).iid ι = .pure 0 := Law.pi_pure _

theorem ex_pi_cons {α : Type} {n : ℕ} (μ : Fin (n + 1) → Law α) (F : (Fin (n + 1) → α) → ℝ) :
    (Law.pi μ).ex F = 𝔼 a ← μ 0, 𝔼 x ← Law.pi fun i : Fin n => μ i.succ, F (Fin.cons a x) :=
  congrArg (·.ex F) (Law.pi_finCons μ)

theorem ex_pi_snoc {α : Type} {n : ℕ} (μ : Fin (n + 1) → Law α) (F : (Fin (n + 1) → α) → ℝ) :
    (Law.pi μ).ex F = 𝔼 x ← Law.pi fun i : Fin n => μ i.castSucc, 𝔼 a ← μ (Fin.last n), F (Fin.snoc x a) :=
  congrArg (·.ex F) (Law.pi_finSnoc μ)

theorem iid_snoc {α : Type} {n : ℕ} (μ : Law α) :
    μ.iid (Fin (n + 1)) = (μ.iid (Fin n)).bind fun s => μ.map fun t => (Fin.snoc s t : Fin (n + 1) → α) :=
  Law.pi_finSnoc _

/-- A table of independent draws can be filled by rows or by columns. -/
theorem iid_transpose {α ι κ : Type} [Fintype ι] [Fintype κ] (μ : Law α) :
    (μ.iid κ).iid ι = ((μ.iid ι).iid κ).map fun columns i j => columns j i :=
  Law.eq_map_of_mass_equiv (Equiv.piComm fun (_ : κ) (_ : ι) => α) fun x => by
    simp only [Law.mass_pi]
    exact Finset.prod_comm

theorem ex_transpose {α ι κ : Type} [Finite α] [AddMonoid α] [Finite ι] [Finite κ] (F : Matrix ι κ α → ℝ) :
    𝔼 A : Matrix κ ι α, F A.transpose = 𝔼 A : Matrix ι κ α, F A :=
  ex_unif_equiv (Matrix.transposeAddEquiv κ ι α).toEquiv F

theorem unif_snoc {α : Type} {n : ℕ} [Finite α] [Nonempty α] :
    unif (Fin (n + 1) → α) =
      (unif (Fin n → α)).bind fun s => (unif α).map fun t => (Fin.snoc s t : Fin (n + 1) → α) := by
  rw [unif_fun, unif_fun, iid_snoc]

/-- Whenever a draw is `a`, its image is `f a`. -/
theorem mass_le_mass_map {α β : Type} (μ : Law α) (f : α → β) {a : α} {b : β} (h : f a = b) :
    μ.mass a ≤ (μ.map f).mass b :=
  μ.mass_le_pr (E := (f · = b)) h

/-! ## Bad events -/

/-- Two functions that differ by at most 1, and only on a bad event, have means within its probability. -/
theorem abs_ex_sub_le_pr {α : Type} (μ : Law α) {f g : α → ℝ} (bad : α → Prop) (near : ∀ a, |f a - g a| ≤ 1)
    (same : ∀ a, ¬ bad a → f a = g a) : |μ.ex f - μ.ex g| ≤ μ.pr bad := by
  refine μ.abs_ex_sub_le fun a => ?_
  split_ifs with h
  · exact near a
  · simp [same a h]

end OneUnknown
