import Extraction.Machine
import Extraction.Hit
/-! Programs with a table: the mean over runs, facts about all runs, and pairs of programs that take the same steps. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems.Prog
variable {Qry Ans Gb Out : Type} [Fintype Ans] [Fintype Gb]
abbrev Table (Qry Ans Gb : Type) := Qry → Option (Option Gb × Ans)
abbrev Ends (Qry Ans Gb Out : Type) := Σ t : Tree Qry Ans, t.Run → Table Qry Ans Gb × Set Qry × Out
variable (O : Oracle Qry Ans) (fl : Qry → Law (Gb × Ans))

noncomputable def draw {α : Type} [Fintype α] (μ : Law α) (nx : α → Prog Qry Ans Gb Out) : Prog Qry Ans Gb Out :=
  .coin _ (μ.map (Fintype.equivFin α)) fun i => nx ((Fintype.equivFin α).symm i)
/-- The mean of f over the final table and the output; full is the law of a whole answer. -/
noncomputable def val (full : Qry → Law (Option Gb × Ans)) (f : Table Qry Ans Gb → Out → ℝ) :
    Prog Qry Ans Gb Out → Table Qry Ans Gb → ℝ
  | done o, tb => f tb o
  | coin _ μ nx, tb => μ.E fun i => val full f (nx i) tb
  | ask q nx, tb => (tb q).elim ((full q).E fun a => val full f (nx a) (Function.update tb q (some a)))
      fun a => val full f (nx a) tb
  | program q a nx, tb => (tb q).elim (val full f (nx a) (Function.update tb q (some a))) fun b => val full f (nx b) tb
  | peek nx, tb => val full f (nx tb) tb
theorem val_draw {α : Type} [Fintype α] (full f) (μ : Law α) (nx : α → Prog Qry Ans Gb Out) (tb) :
    val full f (draw μ nx) tb = μ.E fun a => val full f (nx a) tb := by
  simp only [draw, val, Law.E_map, Equiv.symm_apply_apply]
def MeanIs (f : Table Qry Ans Gb → Out → ℝ) (x : ℝ) (c : Ends Qry Ans Gb Out) : Prop :=
  (Tree.law O c.1).E (fun H => f (c.2 H).1 (c.2 H).2.2) = x
theorem mean (full : Qry → Law (Option Gb × Ans)) (split : ∀ q g, (full q).E g =
      (1 - O.γ q) * (fl q).E (fun z => g (some z.1, z.2)) + O.γ q * (O.law q).E fun a => g (none, a))
    (f) (p : Prog Qry Ans Gb Out) : ∀ tb, MeanIs O f (val full f p tb) (tree fl p tb) := by
  induction p with
  | done o => intro tb; exact Law.E_const _ (f tb o)
  | coin n μ nx ih => intro tb; exact (Tree.E_coin O _).trans (sum_congr rfl fun i _ => congrArg _ (ih i tb))
  | ask q nx ih =>
    intro tb
    show MeanIs O f (Option.elim (tb q) _ _) (Option.elim (tb q) _ _)
    cases tb q with
    | some a => exact ih a tb
    | none =>
      refine (Tree.E_sample O _).trans (Eq.trans ?_ (split q _).symm)
      refine congrArg₂ _ (congrArg _ ((Tree.E_coin O _).trans ?_)) (congrArg _ (sum_congr rfl fun a _ => congrArg _ (ih _ _)))
      refine (sum_congr rfl fun i _ => congrArg _ (ih _ _)).trans ((Law.E_map _ _ fun i =>
        val full f (nx (failed i)) (Function.update tb q (some (failed i)))).trans ?_)
      simp only [failed, Equiv.symm_apply_apply]; rfl
  | program q a nx ih =>
    intro tb
    show MeanIs O f (Option.elim (tb q) _ _) (Option.elim (tb q) _ _)
    cases tb q; exacts [ih _ _, ih _ _]
  | peek nx ih => intro tb; exact ih _ _

/-- Every output satisfies R. -/
def Leaves (R : Out → Prop) : Prog Qry Ans Gb Out → Prop
  | done o => R o
  | coin _ _ nx => ∀ i, Leaves R (nx i)
  | ask _ nx | program _ _ nx => ∀ a, Leaves R (nx a)
  | peek nx => ∀ tb, Leaves R (nx tb)
/-- Every output below a programmed query q satisfies R q. -/
def Marks (R : Qry → Out → Prop) : Prog Qry Ans Gb Out → Prop
  | done _ => True
  | coin _ _ nx => ∀ i, Marks R (nx i)
  | ask _ nx => ∀ a, Marks R (nx a)
  | program q _ nx => ∀ a, Leaves (R q) (nx a) ∧ Marks R (nx a)
  | peek nx => ∀ tb, Marks R (nx tb)
theorem Leaves.mono {R R' : Out → Prop} (h : ∀ o, R o → R' o) (p : Prog Qry Ans Gb Out) : p.Leaves R → p.Leaves R' := by
  induction p with
  | done o => exact h o
  | coin _ _ _ ih | ask _ _ ih | program _ _ _ ih | peek _ ih => exact fun l a => ih a (l a)
def All (R : Set Qry → Out → Prop) (c : Ends Qry Ans Gb Out) : Prop := ∀ H, R (c.2 H).2.1 (c.2 H).2.2
theorem leaves {R : Out → Prop} (p : Prog Qry Ans Gb Out) : p.Leaves R → ∀ tb, All (fun _ => R) (tree fl p tb) := by
  induction p with
  | done o => exact fun h _ _ => h
  | coin _ _ _ ih => exact fun h tb H => ih _ (h _) tb H.2
  | ask q nx ih =>
    intro h tb
    show All _ (Option.elim (tb q) _ _)
    cases tb q with
    | some a => exact ih a (h a) tb
    | none => rintro (H | H) <;> exact ih _ (h _) _ H.2
  | program q a nx ih =>
    intro h tb
    show All _ (Option.elim (tb q) _ _)
    cases tb q; exacts [ih _ (h _) _, ih _ (h _) _]
  | peek nx ih => exact fun h tb => ih _ (h _) _
theorem marks {R : Qry → Out → Prop} (p : Prog Qry Ans Gb Out) :
    p.Marks R → ∀ tb, All (fun pr o => ∀ q ∈ pr, R q o) (tree fl p tb) := by
  induction p with
  | done o => exact fun _ _ _ _ h => h.elim
  | coin _ _ _ ih => exact fun h tb H => ih _ (h _) tb H.2
  | ask q nx ih =>
    intro h tb
    show All _ (Option.elim (tb q) _ _)
    cases tb q with
    | some a => exact ih a (h a) tb
    | none => rintro (H | H) <;> exact ih _ (h _) _ H.2
  | program q a nx ih =>
    intro h tb
    show All _ (Option.elim (tb q) _ _)
    cases tb q with
    | some b => exact ih _ (h _).2 _
    | none =>
      rintro H q' (rfl | hq)
      exacts [leaves fl _ (h a).1 _ H, ih _ (h a).2 _ H _ hq]
  | peek nx ih => exact fun h tb => ih _ (h _) _

/-- The two programs take the same steps, except where all outputs of both satisfy R. -/
inductive Twin (R : Out → Prop) : Prog Qry Ans Gb Out → Prog Qry Ans Gb Out → Prop
  | done o : Twin R (done o) (done o)
  | coin {n μ nx nx'} : (∀ i, Twin R (nx i) (nx' i)) → Twin R (coin n μ nx) (coin n μ nx')
  | ask {q nx nx'} : (∀ a, Twin R (nx a) (nx' a)) → Twin R (ask q nx) (ask q nx')
  | program {q a nx nx'} : (∀ a, Twin R (nx a) (nx' a)) → Twin R (program q a nx) (program q a nx')
  | peek {nx nx'} : (∀ tb, Twin R (nx tb) (nx' tb)) → Twin R (peek nx) (peek nx')
  | cut {p p'} : p.Leaves R → p'.Leaves R → Twin R p p'
noncomputable def seen {β : Type} (R : Out → Prop) (F : List (Qry × Ans) → Table Qry Ans Gb → Out → β)
    (c : Ends Qry Ans Gb Out) (H : c.1.Run) : Option β :=
  if R (c.2 H).2.2 then none else some (F (c.1.qlog H) (c.2 H).1 (c.2 H).2.2)
def SameT {β : Type} (R : Out → Prop) (F : List (Qry × Ans) → Table Qry Ans Gb → Out → β) (c c' : Ends Qry Ans Gb Out) : Prop :=
  Tree.Same c.1 (seen R F c) c'.1 (seen R F c')
theorem _root_.TapeTheorems.Tree.Same.congr {β : Type} {t t' : Tree Qry Ans} {o o₁ : t.Run → Option β} {o' o₁'}
    (h : Tree.Same t o t' o') (e : ∀ H, o₁ H = o H) (e' : ∀ H, o₁' H = o' H) : Tree.Same t o₁ t' o₁' := by
  rw [funext e, funext e']; exact h
theorem Twin.same {β : Type} {R : Out → Prop} {p p' : Prog Qry Ans Gb Out} (h : Twin R p p') :
    ∀ tb (F : List (Qry × Ans) → Table Qry Ans Gb → Out → β), SameT R F (tree fl p tb) (tree fl p' tb) := by
  have qf : ∀ {q} {f : Tree Qry Ans} {k} H, (Tree.sample q f k).qlog (.inl H) = f.qlog H := fun H => List.map_map
  induction h with
  | done o => intro tb F; exact .leaf rfl
  | coin _ ih =>
    intro tb F
    exact .coin fun i => (ih i tb F).congr (fun H => if_congr Iff.rfl rfl (congrArg (fun l => some (F l _ _)) List.map_map))
      fun H => if_congr Iff.rfl rfl (congrArg (fun l => some (F l _ _)) List.map_map)
  | @ask q nx nx' _ ih =>
    intro tb F
    show SameT R F (Option.elim (tb q) _ _) (Option.elim (tb q) _ _)
    cases tb q with
    | some a => exact ih a tb F
    | none =>
      refine .sample (.coin fun i => (ih _ _ F).congr (fun H => ?_) fun H => ?_) fun a =>
        (ih _ _ fun l => F ((q, a) :: l)).congr (fun H => ?_) fun H => ?_
      iterate 2 exact if_congr Iff.rfl rfl (congrArg (fun l => some (F l _ _)) ((qf _).trans List.map_map))
      iterate 2 exact if_congr Iff.rfl rfl (congrArg (fun l => some (F l _ _)) (congrArg (List.cons _) List.map_map))
  | @program q a nx nx' _ ih =>
    intro tb F
    show SameT R F (Option.elim (tb q) _ _) (Option.elim (tb q) _ _)
    cases tb q; exacts [ih _ _ F, ih _ _ F]
  | peek _ ih => intro tb F; exact ih _ _ F
  | cut l l' => intro tb F; exact .cut (fun H => if_pos (leaves fl _ l tb H)) fun H => if_pos (leaves fl _ l' tb H)
end TapeTheorems.Prog
