import Toolkit.Background.Programs.Rules
/-! The tactic `prog` builds a program by trying the rules in turn, and `cost` compares numbers of steps. -/
namespace Toolkit
open Classical Law Matrix
variable {B : Operations} {X Y Z W : Type} [Layout X] [Layout Y] [Layout Z] [Layout W] {c d e : ℕ}

theorem Program.le' {f : X → Law Y} (h : Program B f c) (k : c ≤ d) : Program B f d := h.le k

/-- One rule of `prog`; extend with `macro_rules | ...`. -/
syntax "prog_step" : tactic

macro_rules | `(tactic| prog_step) => `(tactic| first
  | intro _ | (show Program _ _ _; assumption) | exact Computes.id | exact Computes.const | apply Computes.fst
  | apply Computes.snd
  | apply Program.bind | apply Program.map | apply Program.pi
  | exact Program.uniform | exact Program.uniformMat | apply Program.uniformArray | (apply Program.draw; assumption)
  | apply Program.iteStatic | apply Computes.iteStatic | apply Program.iteCell | apply Computes.iteCell
  | apply Program.iteWide | apply Computes.iteWide
  | apply Computes.add | apply Computes.sub | apply Computes.mul | apply Computes.neg | apply Computes.sum
  | apply Computes.dot
  | apply Computes.addVec | apply Computes.subVec | apply Computes.mulVecs | apply Computes.negVec | apply Computes.smulVec
  | apply Computes.mulVec | apply Computes.vecMul
  | apply Computes.addMat | apply Computes.subMat | apply Computes.negMat | apply Computes.mulMat | apply Computes.transpose
  | apply Computes.submatrix | apply Computes.of | apply Computes.sumElim | apply Computes.reindex
  | apply Computes.decideTrue | apply Computes.eq | apply Computes.eqVec | apply Computes.not | apply Computes.and
  | apply Computes.pair | apply Computes.entry | apply Computes.row | apply Computes.get | apply Computes.lookupCell
  | apply Computes.lookupWide | apply Computes.array)

theorem Program.callPair {h : Y × Z → Law W} (hh : Program B h e) :
    ∀ {X : Type} [Layout X] {c d : ℕ} {f : X → Y} {g : X → Z},
    Computes B f c → Computes B g d → Program B (fun x => h (f x, g x)) (c + d + e) := fun hf hg => hh.call₂ hf hg

theorem Program.callTriple {V : Type} [Layout V] {h : Y × Z × V → Law W} (hh : Program B h e) :
    ∀ {X : Type} [Layout X] {c d k : ℕ} {f : X → Y} {g : X → Z} {u : X → V},
      Computes B f c → Computes B g d → Computes B u k →
      Program B (fun x => h (f x, g x, u x)) (c + (d + k) + e) := fun hf hg hu => hh.call₂ hf (hg.pair hu)

open Lean Meta Elab Tactic in
/-- `apply` after reducing projections of pairs in the rule. -/
elab "apply_proj " k:num h:term : tactic => withMainContext do
  let e ← instantiateMVars (← Term.withoutErrToSorry (elabTerm h none (mayPostpone := true)))
  let t ← whnfR (← inferType e)
  unless t.isAppOfArity ``Program 7 do throwError "not a program"
  let X ← whnfR (t.getArg! 1)
  unless X.isAppOfArity ``Prod 2 do throwError "not a pair"
  if k.getNat == 3 then unless (← whnfR (X.getArg! 1)).isAppOfArity ``Prod 2 do throwError "not a triple"
  let e ← elabTerm (← `($(mkIdent (if k.getNat == 3 then ``Program.callTriple else ``Program.callPair))
    $(← Term.exprToSyntax e))) none (mayPostpone := true)
  let (ty, _) ← Meta.dsimp (← instantiateMVars (← inferType e)) (← Simp.mkContext {} #[])
  replaceMainGoal (← (← getMainGoal).apply (← mkExpectedTypeHint e ty))

macro "prog_call " h:term : tactic => `(tactic| first
  | apply Program.call $h | apply_proj 2 $h | apply_proj 3 $h | apply $h)

/-- `prog [h₁, h₂]` derives `Program B f c` along the syntax of `f` (unfold `f` first), calling the programs `hᵢ`
on computed arguments; it leaves the goal `computed cost ≤ c` and whatever it has no rule for. -/
syntax "prog" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| prog) => `(tactic| prog [])
  | `(tactic| prog [$hs,*]) => `(tactic| (apply Program.le'; case' h => repeat' (first
      $[| with_reducible_and_instances prog_call $hs]*
      | with_reducible_and_instances prog_step)))

/-- Closes most cost goals. -/
macro "cost" : tactic => `(tactic| (
  try simp only [cells_atom, cells_prod, cells_array, cells_matrix, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, Nat.card_eq_fintype_card,
    Nat.sub_self, mul_zero, add_zero]
  first | omega | (ring_nf; first | done | omega) | nlinarith))

end Toolkit
