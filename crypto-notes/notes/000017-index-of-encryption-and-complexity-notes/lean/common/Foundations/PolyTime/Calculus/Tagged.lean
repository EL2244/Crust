import Mathlib
import Foundations.PolyTime.Calculus.Nat
import Foundations.PolyTime.Calculus.Tactic

/-! Codes of inductive types: a value is coded by the number of its constructor, paired with the code of the
tuple of arguments. The tactic `pcases` performs a case distinction on a computed value; `ptimes` extends
`ptime` by splitting matches on values of this kind. -/

noncomputable section

namespace Pke.Unif

universe u

/-- The tree `t` labelled with the number `n`. -/
def tagged (n : ℕ) (t : Tree) : Tree := .node (enc n) t

@[simp] theorem tagged_inj {n m : ℕ} {t s : Tree} : tagged n t = tagged m s ↔ n = m ∧ t = s := by
  simp [tagged, enc_injective.eq_iff]

variable {α : Type u} {e : α → Tree} {Y D β : α → Type} [∀ a, Coded (Y a)] [∀ a, Coded (D a)] [∀ a, Coded (β a)]
  {y : ∀ a, Y a} {f : ∀ a, Y a → β a} {n : ℕ}

theorem PTime.tagged {d : ∀ a, D a} (n : ℕ) (hd : PTime e d) : PTree e fun a => tagged n (enc (d a)) :=
  (PTree.const _).node hd

/-- The constructor of `y` has number `n` or greater. -/
def TagGe {Y : Type} [Coded Y] (n : ℕ) (y : Y) : Prop := ∃ m t, n ≤ m ∧ enc y = tagged m t

/-- The values whose code carries the number `n` are exactly those built by the constructor `c`. -/
structure IsTag (n : ℕ) (c : ∀ p : Σ a, D a, Y p.1) : Prop where
  code : ∀ p, enc (c p) = tagged n (enc p.2)
  onto : ∀ a (y : Y a) t, enc y = tagged n t → ∃ d, y = c ⟨a, d⟩

/-- The family is computed on the parameters where the constructor of `y a` has number at least `n`. -/
def PFrom (n : ℕ) (e : α → Tree) (y : ∀ a, Y a) (f : ∀ a, Y a → β a) : Prop :=
  PTime (sub e fun a => TagGe n (y a)) fun p => f p.1 (y p.1)

theorem PFrom.all (h : PFrom 0 e y f) (all : ∀ a (y : Y a), ∃ m t, enc y = tagged m t) :
    PTime e fun a => f a (y a) :=
  h.pull (fun a => ⟨a, let ⟨m, t, h⟩ := all a (y a); ⟨m, t, m.zero_le, h⟩⟩) .self

theorem PFrom.stop (no : ∀ a (y : Y a), ¬TagGe n y) : PFrom n e y f :=
  PTree.self.congr fun p => absurd p.2 (no _ _)

theorem PFrom.step {c : ∀ p : Σ a, D a, Y p.1} (hy : PTime e y)
    (h : PTime (sub (ext e D) fun p => y p.1 = c p) fun p => f p.1.1 (c p.1)) (hc : IsTag n c)
    (rest : PFrom (n + 1) e y f) : PFrom n e y f := by
  have tag : PTime (sub e fun a => TagGe n (y a)) fun p => (enc (y p.1)).fst := PTree.fst hy.restrict
  refine (PDec.eq tag (.const (enc n))).branch ?_
    (rest.pull (fun p : {p : {a // TagGe n (y a)} // ¬(enc (y p.1)).fst = enc n} => ⟨p.1.1, ?_⟩) .self)
  · have ex (p : {p : {a // TagGe n (y a)} // (enc (y p.1)).fst = enc n}) : ∃ d, y p.1.1 = c ⟨p.1.1, d⟩ := by
      obtain ⟨⟨a, m, t, -, eq⟩, h⟩ := p
      obtain rfl : m = n := enc_injective (by simpa [eq, tagged, Tree.fst] using h)
      exact hc.onto a _ t eq
    choose d hd using ex
    refine PTree.congr (h.pull (fun p => ⟨⟨p.1.1, d p⟩, hd p⟩) (PTree.self.node ?_)) fun p =>
      congrArg (fun z => enc (f p.1.1 z)) (hd p)
    exact (PTree.snd hy.restrict.restrict).congr fun p => by dsimp only; rw [hd p, hc.code]; rfl
  · obtain ⟨⟨a, m, t, le, eq⟩, h⟩ := p
    exact ⟨m, t, le.lt_of_ne fun h' => h (by simp [eq, tagged, Tree.fst, h']), eq⟩

/-- The case of a constructor that takes no arguments. -/
theorem PFrom.step₀ {c : ∀ a, Y a} (hy : PTime e y) (h : PTime (sub e fun a => y a = c a) fun p => f p.1 (c p.1))
    (hc : IsTag (D := fun _ => Unit) n fun p => c p.1) (rest : PFrom (n + 1) e y f) : PFrom n e y f :=
  .step hy (h.pull (fun p : {p : Σ _, Unit // y p.1 = c p.1} => ⟨p.1.1, p.2⟩) PTree.self.fst) hc rest

/-- Proves the side conditions of `PFrom.all`, `PFrom.step` and `PFrom.stop`. -/
macro (name := tagsTac) (priority := low) "tags" : tactic => `(tactic| first
  | (refine ⟨fun _ => rfl, fun _ y _ h => ?_⟩
     cases y <;> first
       | exact ⟨_, rfl⟩ | exact ⟨(_, _), rfl⟩ | exact ⟨(_, _, _), rfl⟩ | exact ⟨(_, _, _, _), rfl⟩
       | exact ⟨(_, _, _, _, _), rfl⟩ | exact ⟨(_, _, _, _, _, _), rfl⟩ | exact ⟨(), rfl⟩
       | exact absurd (tagged_inj.1 h).1 (by decide))
  | (rintro _ y ⟨_, _, le, h⟩
     cases y <;> exact absurd (Nat.le_trans le (Nat.le_of_eq (tagged_inj.1 h).1.symm)) (by decide))
  | (intro _ y
     cases y <;> exact ⟨_, _, rfl⟩))

namespace Tactic

open Lean Meta Elab Tactic

/-- For a type `Foo`, the rule `Foo.ptimeCases` if it exists, otherwise `PTime.fooCases`. -/
def casesRule? (ty : Expr) : MetaM (Option Name) := do
  let .const n@(.str _ s) _ := (← whnfR ty).getAppFn | return none
  if (← getEnv).contains (n ++ `ptimeCases) then return some (n ++ `ptimeCases)
  let c := `Pke.Unif.PTime ++ .mkSimple (s.decapitalize ++ "Cases")
  return if (← getEnv).contains c then some c else none

/-- Looking below the head constructors of the given terms, an outermost subterm in `a` whose type has a rule
for case distinctions. -/
partial def outermost (a : Expr) (ds : List Expr) : MetaM (Option Expr) := do
  if ds.isEmpty then return none
  let mut below := []
  for d in ds do
    if let some (c, args) ← constructorApp? d then below := below ++ (args.extract c.numParams args.size).toList
    else if d.containsFVar a.fvarId! && (← casesRule? (← inferType d)).isSome then return some d
  outermost a below

/-- Applies the rule for case distinctions to the value `d`, which is a term in the parameter `a`. -/
def casesOn (g : MVarId) (pick : Expr → Expr → MetaM (Option Expr)) : TacticM (List MVarId) := g.withContext do
  let t ← tidy (← g.getType)
  let dec := t.isAppOf ``PDec
  let t ← if dec then do
      let some t ← unfoldDefinition? t | failure
      pure t
    else pure t
  let g ← g.replaceTargetDefEq t
  let some f ← subject t | throwError "pcases: not a goal of ptime"
  let (rule, motive, discr) ← lambdaBoundedTelescope f 1 fun xs body => do
    let body ← Core.betaReduce body
    let some d ← pick xs[0]! (if dec then body.getArg! 0 else body) | throwError "pcases: nothing to split"
    let ty ← inferType d
    let some rule ← casesRule? ty | throwError "pcases: no rule for{indentExpr ty}"
    let motive ← withLocalDeclD `s ty fun s => do mkLambdaFVars #[xs[0]!, s] ((← kabstract body d).instantiate1 s)
    check motive
    return (rule, motive, ← mkLambdaFVars xs d)
  let motive ← Term.exprToSyntax motive
  let discr ← Term.exprToSyntax discr
  let gs ← Tactic.run g do
    evalTactic (← `(tactic| apply $(mkIdent rule):ident (f := $motive) (show PTime _ $discr from ?_)))
  gs.mapM fun g => g.withContext do
    let t ← tidy (← g.getType)
    let g ← g.replaceTargetDefEq t
    if dec then
      if let (some (_, args, pos), some (.lam a dom body bi)) := (← goal? t, ← subject t) then
        if body.isAppOfArity ``Decidable.decide 2 && body.appArg!.isAppOf ``Classical.propDecidable then
          return ← g.replaceTargetDefEq (← mkAppM ``PDec #[args[pos]!, .lam a dom (body.getArg! 0) bi])
    return g

/-- Given `h : PTime e y`, the tactic `pcases h` makes a case distinction on `y a`; without an argument,
`pcases` splits the match at the head. -/
elab (name := pcasesTac) (priority := low) "pcases" h:(ppSpace colGt term)? : tactic => withMainContext do
  let g ← getMainGoal
  match h with
  | some h =>
    let h ← Tactic.elabTerm h none
    let some y ← subject (← instantiateMVars (← inferType h)) | throwError "pcases: not a fact on computed values"
    let gs ← casesOn g fun a _ => return some (y.beta #[a])
    let rest ← gs.filterM fun g => return (← observing? (withReducible (g.assignIfDefEq h))).isNone
    replaceMainGoal rest
  | none =>
    replaceMainGoal <| ← casesOn g fun a body => do
      let some m ← matchMatcherApp? body (alsoCasesOn := true) | return none
      outermost a m.discrs.toList

/-- A variant of `ptime` that in addition splits matches on values whose type has a rule `PTime.fooCases`. -/
syntax (name := ptimesTac) (priority := low) "ptimes" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| ptimes $[[$ts,*]]?) =>
    `(tactic| first
      | (pcases; all_goals ptimes $[[$ts,*]]?)
      | (ptime $[[$ts,*]]?; all_goals try (pcases; all_goals ptimes $[[$ts,*]]?)))

end Unif.Tactic

-- Where `Pke` is open, these take precedence over the shared library's tactics of the same names.
attribute [scoped tactic_parser high] Unif.tagsTac Unif.Tactic.pcasesTac Unif.Tactic.ptimesTac

end Pke
