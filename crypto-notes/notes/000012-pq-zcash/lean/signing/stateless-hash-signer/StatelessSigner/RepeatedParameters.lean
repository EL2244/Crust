import StatelessSigner.SharedRealSteps
import StatelessSigner.PreimageCounting
/-! Renaming queries; repeated parameters. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
theorem pr_card' {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    pr E = ((univ.filter E).card : ℝ) / Fintype.card Ω := by convert pr_card E
def Prog.mapQ {Q Q' A α : Type} (f : Q → Q') : Prog Q A α → Prog Q' A α
  | .ret a => .ret a
  | .ask q k => .ask (f q) fun a => (k a).mapQ f
theorem mapQ_spec {Q Q' A α : Type} (f : Q → Q') (o : Q' → A) (p : Prog Q A α) :
    (p.mapQ f).eval o = p.eval (o ∘ f) ∧ (p.mapQ f).qs o = (p.qs (o ∘ f)).map f := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | ask q k ih => exact ⟨(ih _).1, congrArg _ (ih _).2⟩
variable {C P Tw Tw' X Msg Val St R R' : Type} (g : Tw → Tw')
variable [Fintype C] [Fintype P] [Fintype Tw] [Fintype Tw'] [Fintype Val] [Nonempty Val]
  (Th : P → Tw' → Msg → Val) (emb : Val → Msg)

variable {U : Type} [Fintype U]
def before (v u : U) : Prop := Fintype.equivFin U v < Fintype.equivFin U u
theorem rep_before {f : U → P} {S : U → Prop} (h : ¬ Set.InjOn f {u | S u}) :
    ∃ u, S u ∧ ∃ v, before v u ∧ f v = f u := by
  simp only [Set.InjOn, not_forall] at h
  obtain ⟨a, ha, b, hb, e, n⟩ := h
  rcases lt_or_gt_of_ne (fun k => n ((Fintype.equivFin U).injective k)) with k | k
  exacts [⟨b, hb, a, k, e⟩, ⟨a, ha, b, k, e.symm⟩]
theorem pr_before (u : U) (f : U → P) :
    pr (fun x => ∃ v, before v u ∧ f v = x) ≤ (Fintype.equivFin U u : ℕ) / crd P := by
  rw [pr_card']; gcongr
  rw [← Fin.card_Iio]
  refine le_trans (card_le_card fun x h => ?_) (card_image_le (f := fun i => f ((Fintype.equivFin U).symm i)))
  obtain ⟨v, a, b⟩ := (mem_filter.1 h).2
  exact mem_image.2 ⟨_, mem_Iio.2 a, by simpa using b⟩
theorem sum_before : ∑ u : U, ((Fintype.equivFin U u : ℕ) : ℝ) / crd P ≤ crd U ^ 2 / 2 / crd P := by
  rw [← sum_div]; gcongr
  rw [(Fintype.equivFin U).sum_comp fun i => ((i : ℕ) : ℝ), Fin.sum_univ_eq_sum_range fun i => (i : ℝ)]
  unfold crd; generalize Fintype.card U = n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; nlinarith
end HashSigs.MarkingChances
