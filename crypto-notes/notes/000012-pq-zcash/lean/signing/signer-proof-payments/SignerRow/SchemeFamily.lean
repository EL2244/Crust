import TowerZeroKnowledge.ClassicalCompileStep
/-! Several shapes on ONE random function: the compile step for a family of schemes whose points overlap. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs
namespace CosetLeafHiding
namespace ShapeFamily
variable {In Out Rq Rl : Type} {I Sd Θ : Rq → Type} [Fintype In] [Fintype Out] [Nonempty Out] [∀ r, Fintype (I r)] [∀ r, Fintype (Sd r)] [∀ r, Nonempty (Sd r)] [∀ r, Fintype (Θ r)] [∀ r, Nonempty (Θ r)]
  (S : ∀ r, Sch In Out Unit Rl (I r) (Sd r) (Θ r))
noncomputable def VR (f : In → Out) : Adv In Out Rq Rl → ℝ
  | .ret b => if b then 1 else 0
  | .ask x k => VR f (k (f x))
  | .prove r k => av fun s => VR f (k ((S r).rel () ((S r).a () s f)))
noncomputable def VS : Adv In Out Rq Rl → (In → Out) → ℝ
  | .ret b, _ => if b then 1 else 0
  | .ask x k, f => VS (k (f x)) f
  | .prove r k, f => av fun θ => VS (k ((S r).sim () θ).1) (ov f ((S r).sim () θ).2)
noncomputable def Wt (z : In) : Adv In Out Rq Rl → (In → Out) → ℝ
  | .ret _, _ => 0
  | .ask x k, f => (if x = z then 1 else 0) + Wt z (k (f x)) f
  | .prove r k, f => av fun θ => Wt z (k ((S r).sim () θ).1) (ov f ((S r).sim () θ).2)
theorem VR01 (f A) : 0 ≤ VR S f A ∧ VR S f A ≤ 1 := by
  induction A with
  | ret b => cases b <;> simp [VR]
  | ask x k ih => exact ih _
  | prove r k ih => exact ⟨av_nn fun _ => (ih _).1, (av_le fun _ => (ih _).2).trans (av_const _).le⟩
theorem VS01 (A) : ∀ f, 0 ≤ VS S A f ∧ VS S A f ≤ 1 := by
  induction A with
  | ret b => cases b <;> simp [VS]
  | ask x k ih => exact fun f => ih _ f
  | prove r k ih => exact fun f => ⟨av_nn fun _ => (ih _ _).1, (av_le fun _ => (ih _ _).2).trans (av_const _).le⟩
theorem Wt0 (z A) : ∀ f, 0 ≤ Wt S z A f := by
  induction A with
  | ret b => exact fun _ => le_rfl
  | ask x k ih => exact fun f => add_nonneg (by split_ifs <;> simp) (ih _ f)
  | prove r k ih => exact fun f => av_nn fun _ => ih _ _
theorem Wt_sum {A q n} (b : Bd A q n) : ∀ f, ∑ z, Wt S z A f ≤ q := by
  induction b with
  | ret => simp [Wt]
  | @ask x _ _ _ _ ih => intro f; simp only [Wt, sum_add_distrib, sum_ite_eq, mem_univ, if_true]; push_cast; linarith [ih (f x) f]
  | prove _ ih => intro f; simp only [Wt, ← av_sum]; exact (av_le fun _ => ih _ _).trans (av_const _).le
theorem hit (D : In → Prop) [DecidablePred D] (A) : ∀ f f', (∀ x, ¬ D x → f' x = f x) → |VS S A f' - VS S A f| ≤ ∑ z, if D z then Wt S z A f else 0 := by
  induction A with
  | ret b => simp [VS, Wt]
  | ask x k ih =>
    intro f f' e
    by_cases d : D x
    · have a := VS01 S (.ask x k) f; have b := VS01 S (.ask x k) f'; have c := Wt0 S x (k (f x)) f
      refine le_trans ?_ (single_le_sum (f := fun z => if D z then Wt S z (.ask x k) f else 0) (fun z _ => by split_ifs; exacts [Wt0 S _ _ _, le_rfl]) (mem_univ x))
      simp only [if_pos d, Wt, if_true]; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    · simp only [VS, e x d]
      exact (ih _ f f' e).trans (sum_le_sum fun z _ => by simp only [Wt]; split_ifs <;> simp)
  | prove r k ih =>
    intro f f' e
    refine (av_abs fun θ => ih _ _ _ fun x d => by simp only [ov, e x d]).trans (le_of_eq ?_)
    rw [av_sum]; exact sum_congr rfl fun z _ => by split_ifs; exacts [rfl, av_const _]
variable {S} {p : ℝ} (h : ∀ r, (S r).OK p) {l : ℕ} (hl : ∀ r, Fintype.card (I r) ≤ l)
include h hl
theorem zk_tab (p0 : 0 ≤ p) {A q n} (b : Bd A q n) : ∀ (t : In → Option Out) (c : ℕ), #{x | t x ≠ none} ≤ c →
    |(av fun f => VR S (ov f t) A) - av fun f => VS S A (ov f t)| ≤ n * (c + 2 * q + n * l) * p := by
  induction b with
  | ret => intro t c _; simp only [VR, VS, sub_self, abs_zero]; positivity
  | @ask x k q n _ ih =>
    intro t c lt
    rw [av_upd x, av_upd x fun f => VS S _ _, av_comm, av_comm fun z y => VS S _ _]
    refine (av_abs fun y => ?_).trans (av_const _).le
    have e : ∀ f, ov (Function.update f x y) t = ov f (Function.update t x (some ((t x).getD y))) := fun f => funext fun z => by by_cases u : z = x <;> simp [ov, u]
    simp only [e, VR, VS, show ∀ f, ov f (Function.update t x (some ((t x).getD y))) x = (t x).getD y from fun f => by simp [ov]]
    refine (ih _ _ (c + 1) ((card_le_card (t := insert x (univ.filter (t · ≠ none))) fun z m => ?_).trans ((card_insert_le _ _).trans (by omega)))).trans (by push_cast; gcongr _ * ?_ * _; linarith)
    by_cases u : z = x <;> simp_all
  | @prove r k q n b ih =>
    intro t c lt
    have s1 := Sch.fresh (h r) () t (fun f g => VR S f (k ((S r).rel () g))) fun _ _ => VR01 S _ _
    have s2 := (av_abs fun s => (av_abs fun g => ih ((S r).rel () g) (fun x => (tb (S r).nm ((S r).P () s g) g (fun _ => True) x).or (t x)) (c + l)
      ((card_le_card (t := univ.filter (t · ≠ none) ∪ image ((S r).P () s g) univ) fun z m => by
        by_cases y : (S r).P () s g ((S r).nm z) = z
        · exact mem_union_right _ (mem_image.mpr ⟨_, mem_univ _, y⟩)
        · exact mem_union_left _ (by simpa [tb, y] using m)).trans ((card_union_le _ _).trans (add_le_add lt (card_image_le.trans (hl r)))))).trans (av_const _).le).trans (av_const _).le
    simp only [← ov_ov] at s2
    have s3 : |(av fun f => av fun s => av fun g => VS S (k ((S r).rel () g)) (ov (ov f t) (tb (S r).nm ((S r).P () s g) g fun _ => True))) - av fun f => VS S (.prove r k) (ov f t)| ≤ p * q := by
      refine (av_abs fun f => ?_).trans (av_const _).le
      rw [VS, ← (h r).law () fun v => VS S (k v.1) (ov (ov f t) v.2)]
      refine (av_abs fun s => av_abs fun g => hit S (fun z => (S r).P () s g ((S r).nm z) = z ∧ ¬ (S r).op () g ((S r).nm z)) _ _ _ fun x d => ?_).trans ?_
      · simp only [ov, tb, Sch.out]; by_cases y : (S r).P () s g ((S r).nm x) = x <;> simp_all
      simp only [av_sum]
      refine (sum_le_sum fun z _ => (h r).hid () z (fun v => Wt S z (k v.1) (ov (ov f t) v.2)) fun _ => Wt0 S _ _ _).trans ?_
      simp only [← mul_sum, ← av_sum]
      exact mul_le_mul_of_nonneg_left ((av_le fun _ => (av_le fun _ => Wt_sum S (b _) _).trans (av_const _).le).trans (av_const _).le) p0
    rw [av_comm, congrArg av (funext fun s => av_comm _)] at s3
    rw [av_comm] at s1
    refine ((abs_sub_le _ _ _).trans (add_le_add s1 ((abs_sub_le _ _ _).trans (add_le_add s2 s3)))).trans ?_
    have : (#{x | t x ≠ none} : ℝ) ≤ c := by exact_mod_cast lt
    have u : 0 ≤ (q + (n + 1) * l : ℝ) * p := by positivity
    push_cast; nlinarith [mul_le_mul_of_nonneg_right this p0]
/-- ZERO KNOWLEDGE, classical: q calls, n adaptive proofs -/
theorem zk (p0 : 0 ≤ p) {A q n} (b : Bd A q n) : |(av fun f => VR S f A) - av (VS S A)| ≤ n * (2 * q + n * l) * p := by
  simpa [show ∀ f : In → Out, ov f (fun _ => none) = f from fun _ => rfl] using zk_tab h hl p0 b (fun _ => none) 0 (by simp)
end ShapeFamily
end CosetLeafHiding
end TowerProofs
