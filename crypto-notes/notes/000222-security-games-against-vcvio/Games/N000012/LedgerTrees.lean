import Extraction.Tree
import Games.Layer.Coins
/-! Note 000012, logged ledger: finite laws, and the trees of runs on which the hypotheses measure the finders of collisions. -/
open Sylvanite ENNReal TapeTheorems
open scoped Classical
namespace Games.N000012.Ledger
variable {Ω Qry Ans α : Type}

/-- A finite law as a `PMF`. -/
noncomputable def law [Fintype Ω] (L : Law Ω) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (L.w ω)) (by rw [← ofReal_sum_of_nonneg fun ω _ => L.nonneg ω, L.total, ofReal_one])

theorem ofReal_E [Fintype Ω] (L : Law Ω) {g : Ω → ℝ} (h : ∀ ω, 0 ≤ g ω) :
    ENNReal.ofReal (L.E g) = Ex (law L) fun ω => ENNReal.ofReal (g ω) := by
  rw [Law.E, ofReal_sum_of_nonneg fun ω _ => mul_nonneg (L.nonneg ω) (h ω), Ex, tsum_fintype]
  exact Finset.sum_congr rfl fun ω _ => ofReal_mul (L.nonneg ω)

theorem law_uniform [Fintype Ω] [Nonempty Ω] : law (Law.uniform Ω) = PMF.uniformOfFintype Ω := by
  ext m; simp [law, Law.uniform, ofReal_inv_of_pos (Nat.cast_pos.2 (Fintype.card_pos (α := Ω)))]

variable [Fintype Ans]

/-- A fresh answer to `q`: none if the grinding bits are not zero. -/
noncomputable def fresh (O : Oracle Qry Ans) (q : Qry) : PMF (Option Ans) :=
  PMF.ofFintype (fun r => ENNReal.ofReal (r.elim (1 - O.γ q) fun a => O.γ q * (O.law q).w a)) (by
    rw [← ofReal_sum_of_nonneg fun r _ => by
      cases r; exacts [sub_nonneg.2 (O.γ1 q), mul_nonneg (O.γ0 q) ((O.law q).nonneg _)], Fintype.sum_option]
    simp [← Finset.mul_sum, (O.law q).total])

/-- A tree as the program that returns `f` of its run. -/
noncomputable def walk : (t : TapeTheorems.Tree Qry Ans) → (t.Run → α) → Comp Qry (fun _ => Option Ans) α
  | .leaf, f => .pure (f ())
  | .coin _ μ k, f => .sample (law μ) fun i => walk (k i) fun H => f ⟨i, H⟩
  | .sample q fail fork, f => .query q fun r => r.elim (walk fail fun H => f (.inl H)) fun a => walk (fork a) fun H => f (.inr ⟨a, H⟩)

theorem walk_E (O : Oracle Qry Ans) {g : α → ℝ} (h : ∀ a, 0 ≤ g a) (t : TapeTheorems.Tree Qry Ans) (f : t.Run → α) :
    ENNReal.ofReal ((t.law O).E fun H => g (f H)) =
      Ex ((walk t f).run (fun q (_ : Unit) => (fresh O q).map (·, ())) ()) fun r => ENNReal.ofReal (g r.1) := by
  have E : ∀ (t : TapeTheorems.Tree Qry Ans) (f : t.Run → α), 0 ≤ (t.law O).E fun H => g (f H) := fun t f =>
    Finset.sum_nonneg fun H _ => mul_nonneg (Tree.prob_nonneg O _ H) (h _)
  induction t with
  | leaf =>
    refine Eq.trans (congrArg ENNReal.ofReal ?_) (Ex_pure (f (), ()) fun r => ENNReal.ofReal (g r.1)).symm
    exact (Fintype.sum_unique fun H : Unit => 1 * g (f H)).trans (one_mul _)
  | coin n μ k ih =>
    have : (((Tree.coin n μ k).law O).E fun H => g (f H)) = μ.E fun i => ((k i).law O).E fun H => g (f ⟨i, H⟩) := by
      simp only [Law.E, Tree.law, Finset.mul_sum, ← mul_assoc]; exact Tree.sum_coin ..
    refine (congrArg _ this).trans ((ofReal_E _ fun i => E (k i) fun H => f ⟨i, H⟩).trans ?_)
    exact (congrArg _ (funext fun i => ih i fun H => f ⟨i, H⟩)).trans (Ex_bind ..).symm
  | sample q fail fork ih ih' =>
    let V : Option Ans → ℝ := fun r => r.elim ((fail.law O).E fun H => g (f (.inl H))) fun a => ((fork a).law O).E fun H => g (f (.inr ⟨a, H⟩))
    have V0 : ∀ r, 0 ≤ V r := fun | none => E fail fun H => f (.inl H) | some a => E (fork a) fun H => f (.inr ⟨a, H⟩)
    have p : ∀ r : Option Ans, 0 ≤ r.elim (1 - O.γ q) fun a => O.γ q * (O.law q).w a := fun
      | none => sub_nonneg.2 (O.γ1 q) | some a => mul_nonneg (O.γ0 q) ((O.law q).nonneg _)
    have : (((Tree.sample q fail fork).law O).E fun H => g (f H)) = ∑ r, (r.elim (1 - O.γ q) fun a => O.γ q * (O.law q).w a) * V r := by
      rw [Law.E, Tree.sum_sample, Fintype.sum_option]
      simp only [V, Law.E, Tree.law, Tree.prob, Finset.mul_sum, mul_assoc, Option.elim]
    refine Eq.trans ?_ ((Ex_bind ..).trans (Ex_map ..)).symm
    rw [this, ofReal_sum_of_nonneg fun r _ => mul_nonneg (p r) (V0 r), Ex, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => (ofReal_mul (p r)).trans (congrArg _ ?_)
    cases r; exacts [ih _, ih' _ _]

/-- The law of runs is the law of that program against an oracle that draws every answer afresh. -/
theorem walk_P (O : Oracle Qry Ans) (t : TapeTheorems.Tree Qry Ans) (E : t.Run → Prop) :
    ENNReal.ofReal ((t.law O).P E) = Pr ((walk t id).run (fun q (_ : Unit) => (fresh O q).map (·, ())) ()) fun r => E r.1 := by
  rw [Pr_eq_Ex]
  refine (walk_E O (g := fun H => ind (E H)) (fun _ => ind_nonneg _) t id).trans (congrArg _ (funext fun r => ?_))
  unfold ind; split <;> simp

end Games.N000012.Ledger
