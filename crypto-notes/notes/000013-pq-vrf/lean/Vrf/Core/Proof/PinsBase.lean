import Vrf.Core.Statement.Pins
import Common.Tools.Same
/-! # Values of small programs -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem pr_pure (E : Env Q R) (P : Prop) : E.Pr (pure P) = if P then 1 else 0 := by
  rw [Env.Pr, E.law_pure, ← mean_ind_true, mean_pure, ind]; split_ifs <;> simp
theorem pr_one (E : Env Q R) (P : Prop) : E.Pr (pure P) = 1 ↔ P := by rw [pr_pure]; split_ifs <;> simp [*]
theorem pr_zero (E : Env Q R) (P : Prop) : E.Pr (pure P) = 0 ↔ ¬ P := by rw [pr_pure]; split_ifs <;> simp [*]
theorem sure (E : Env Q R) {P P' : Prop} (h : P ↔ P') : Sure (E.Pr (pure P)) P' :=
  ⟨fun p => (pr_one E P).2 (h.2 p), fun p => (pr_zero E P).2 fun q => p (h.1 q)⟩
theorem pr_sample [Fintype α] (E : Env Q R) (l : PMF α) (f : α → Prog Q R Prop) :
    E.Pr (sample l >>= f) = ∑ a, (l a).toReal * E.Pr (f a) := by
  rw [Env.Pr, E.law_sample_seq, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, Env.Pr]
theorem pr_bit (E : Env Q R) (f : Bool → Prog Q R Prop) : E.Pr (sample bit >>= f) = (E.Pr (f true) + E.Pr (f false)) / 2 := by
  rw [pr_sample]; simp [PMF.uniformOfFintype_apply]; ring
theorem pr_unif [Fintype α] [Nonempty α] (E : Env Q R) (f : α → Prog Q R Prop) :
    E.Pr (sample (unif α) >>= f) = (∑ a, E.Pr (f a)) / Fintype.card α := by
  rw [pr_sample]; simp [PMF.uniformOfFintype_apply, div_eq_inv_mul, Finset.mul_sum]
theorem pr_point (E : Env Q R) (a : α) (f : α → Prog Q R Prop) : E.Pr (sample (.pure a) >>= f) = E.Pr (f a) :=
  (Prog.Same.sample_pure a f).pr E
theorem pr_mapped (E : Env Q R) (l : PMF α) (g : α → β) (f : β → Prog Q R Prop) :
    E.Pr (sample (l.map g) >>= f) = E.Pr (sample l >>= fun a => f (g a)) := (Prog.Same.sample_map l g f).pr E
theorem pr_bound (E : Env Q R) (l : PMF α) (g : α → PMF β) (f : β → Prog Q R Prop) :
    E.Pr (sample (l.bind g) >>= f) = E.Pr (sample l >>= fun a => sample (g a) >>= f) := (Prog.Same.sample_bind l g f).pr E
theorem anyOf_pure (l : List α) (P : α → Prop) : anyOf (Q := Q) (R := R) l (fun a => pure (P a)) = pure (∃ a ∈ l, P a) := by
  induction l with
  | nil => simp [anyOf]
  | cons a l ih => rw [anyOf, List.foldr_cons, ← anyOf, ih]; simp
@[simp] theorem makes_nil (a : α) : makes (R := R) [] a = pure a := rfl
@[simp] theorem makes_cons (x : Q) (l : List Q) (a : α) : makes (R := R) (x :: l) a = call x >>= fun _ => makes l a := rfl
@[simp] theorem right_call (x : Q') : right (Q := Q) (R := R) (call (R := R') x) = call (R := Two R R') (.inr x) := rfl
@[simp] theorem left_call (x : Q) : left (Q' := Q') (R' := R') (call (R := R) x) = call (R := Two R R') (.inl x) := rfl
theorem elim_pure (o : Option α) (a : β) (f : α → β) :
    o.elim (pure a : Prog Q R β) (fun v => pure (f v)) = pure (o.elim a f) := by cases o <;> rfl
theorem ncard3 (s : Set (Fin 3)) : s.ncard = (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 1 else 0) + if 2 ∈ s then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', ← Finset.filter_mem_eq_inter.trans (Finset.univ_inter s.toFinset), Finset.card_filter,
    Fin.sum_univ_three]; simp
/-- Runs a scripted player against a system with no draw. -/
macro "play" "[" t:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [System.chance, System.game, System.real, System.bare,
  Code.run, System.host, asks, req, System.predicts, anyOf, System.Fresh, System.acts, System.Opened, List.suffix_cons_iff, pr_one, pr_zero, each_pure, elim_pure,
  -List.mem_filterMap, $t,*])
macro "refine_ands" : tactic => `(tactic| (dsimp only; repeat' apply And.intro))
end Vrf.Core.Pins
