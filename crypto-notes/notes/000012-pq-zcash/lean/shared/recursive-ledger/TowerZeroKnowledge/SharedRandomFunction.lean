import TowerZeroKnowledge.SeededLeafZk
/-! Several shapes on one random function: the compile step for a family of schemes whose points overlap. -/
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
/-- Zero knowledge, classical: q calls, n adaptive proofs -/
theorem zk (p0 : 0 ≤ p) {A q n} (b : Bd A q n) : |(av fun f => VR S f A) - av (VS S A)| ≤ n * (2 * q + n * l) * p := by
  simpa [show ∀ f : In → Out, ov f (fun _ => none) = f from fun _ => rfl] using zk_tab h hl p0 b (fun _ => none) 0 (by simp)
end ShapeFamily
variable {In In' Out Rq Rl Rl' I Sd Θ : Type} [Fintype In] [Fintype In'] [Fintype Out] [Nonempty Out] [Fintype I] [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ]
/-- request r of S, its points placed by e among all points, its release wrapped by ρ -/
noncomputable def Sch.put (S : Sch In' Out Rq Rl' I Sd Θ) (e : In' → In) (v : In → In') (ρ : Rl' → Rl) (r : Rq) : Sch In Out Unit Rl I Sd Θ :=
  ⟨fun x => S.nm (v x), fun _ s g i => e (S.P r s g i), fun _ s f => S.a r s fun x => f (e x), fun _ g => ρ (S.rel r g), fun _ => S.op r, fun _ θ => (ρ (S.sim r θ).1, fun x => if e (v x) = x then (S.sim r θ).2 (v x) else none)⟩
theorem Sch.OK.put {S : Sch In' Out Rq Rl' I Sd Θ} {p} (h : S.OK p) {e : In' → In} {v} (i : ∀ x, v (e x) = x) (ρ : Rl' → Rl) (r) : (S.put e v ρ r).OK p := by
  have k : ∀ s g z, e (S.P r s g (S.nm (v z))) = z → S.P r s g (S.nm (v z)) = v z := fun s g z y => by rw [← i (S.P _ _ _ _), y]
  have o : ∀ s g, (S.put e v ρ r).out () s g = (fun u : Rl' × (In' → Option Out) => (ρ u.1, fun x => if e (v x) = x then u.2 (v x) else none)) (S.out r s g) := fun s g => Prod.ext rfl (funext fun x => by
    simp only [Sch.out, Sch.put, tb]
    by_cases a : e (v x) = x
    · rw [if_pos a]; split_ifs with y z z; exacts [rfl, (z ⟨k _ _ _ y.1, y.2⟩).elim, (y ⟨by rw [z.1, a], z.2⟩).elim, rfl]
    · rw [if_neg a, if_neg fun y => a ((congrArg e (k _ _ _ y.1)).symm.trans y.1)])
  refine ⟨fun _ s g j => by simp only [Sch.put, i, h.nm], fun _ s f g => h.a r s _ g, fun _ z => le_trans (av_le fun s => av_le fun g => ?_) (h.new r (v z)), fun _ z F F0 => ?_, fun _ F => ?_⟩
  · split_ifs with a b; exacts [le_rfl, (b (k _ _ _ a)).elim, zero_le_one, le_rfl]
  · simp only [o]
    refine le_trans (av_le fun s => av_le fun g => ?_) (h.hid r (v z) (fun u => F (ρ u.1, fun x => if e (v x) = x then u.2 (v x) else none)) fun _ => F0 _)
    split_ifs with a b; exacts [le_rfl, (b ⟨k _ _ _ a.1, a.2⟩).elim, F0 _, le_rfl]
  · simp only [o]; exact h.law r fun u => F (ρ u.1, fun x => if e (v x) = x then u.2 (v x) else none)
def Or2 {α β : Type} (A B : Type) : α ⊕ β → Type
  | .inl _ => A
  | .inr _ => B
instance {α β A B : Type} [a : Fintype A] [b : Fintype B] : ∀ r : α ⊕ β, Fintype (Or2 A B r)
  | .inl _ => a
  | .inr _ => b
instance {α β A B : Type} [a : Nonempty A] [b : Nonempty B] : ∀ r : α ⊕ β, Nonempty (Or2 A B r)
  | .inl _ => a
  | .inr _ => b
variable {InSlot Rq2 I2 Sd2 Θ2 : Type} [Fintype InSlot] [Fintype I2] [Fintype Sd2] [Nonempty Sd2] [Fintype Θ2] [Nonempty Θ2]
  (S : Sch In' Out Rq Rl I Sd Θ) (S2 : Sch InSlot Out Rq2 Rl' I2 Sd2 Θ2) (e : In' → In) (v : In → In') (e2 : InSlot → In) (v2 : In → InSlot)
noncomputable def both : ∀ r : Rq ⊕ Rq2, Sch In Out Unit (Rl ⊕ Rl') (Or2 I I2 r) (Or2 Sd Sd2 r) (Or2 Θ Θ2 r)
  | .inl r => S.put e v .inl r
  | .inr r => S2.put e2 v2 .inr r
/-- two provers whose tags overlap at will -/
theorem zk2 {p} (p0 : 0 ≤ p) (h : S.OK p) (h2 : S2.OK p) (i : ∀ x, v (e x) = x) (i2 : ∀ x, v2 (e2 x) = x) {A q n} (b : Bd A q n) :
    |(av fun f => ShapeFamily.VR (both S S2 e v e2 v2) f A) - av (ShapeFamily.VS (both S S2 e v e2 v2) A)| ≤ n * (2 * q + n * (max (Fintype.card I) (Fintype.card I2) : ℕ)) * p :=
  ShapeFamily.zk (by rintro (r | r); exacts [h.put i _ r, h2.put i2 _ r]) (by rintro (r | r); exacts [le_max_left _ _, le_max_right _ _]) p0 b
end CosetLeafHiding
namespace SP
open PT CosetLeafHiding
variable {F K Sd Q Msg Cell S D R V IM Dat Ky X : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2] [Fintype Sd] [Fintype Q] {P : SP F K Sd Q Msg Cell S} {N : NL F K Cell}
  [Fintype Cell] [Fintype D] [AddCommGroup D] [Fintype R] [AddCommGroup R] [Fintype V] [AddCommGroup V] [Fintype IM] [Fintype Dat] [Fintype Ky] [AddCommGroup Ky]
/-- every leaf shape meets the hypothesis of zk2 and ShapeFamily.zk -/
theorem lf_ok {c b mk o J1 J2 enc dK st ε} (eG eF eS T sp mp dat St) (hP : P.OK ε) (kd : N.kd = 16 * P.H) (z : N.HZ P.w P.t mk J1 J2) (h : N.OK ε) (ho : o ≠ 0 ∧ o ≠ 1) (hd : ∀ m : List K, dK (enc m) = (m.getD · 0))
    (ps : ∀ q j, (st : Fin P.n → Fin P.t) (P.ps q j) = j) (φ : (IM → D × R) →+ Ky × P.Ms N mk × (Fin P.n → D × V)) (s : Function.Surjective φ) (off : P.Req N mk X → _)
    (inj : (P.lf (Dat := Dat) (c := c) (b := b) N mk o J1 J2 enc dK eG eF eS st T sp mp dat (fun r g => φ g + off r) St).Inj) :
    (P.lf N mk o J1 J2 enc dK eG eF eS st T sp mp dat (fun r g => φ g + off r) St).sch.OK (Fintype.card D : ℝ)⁻¹ := by
  convert Lf.ok (fun r u => by simp only [lf, ← eq_sub_iff_add_eq]; convert unif_hom φ s (u - off r)) inj [] (fun r k d v n => (P.pr_emb N mk _ fun f u =>
    cutT (P.Gd N o J1 J2 eG eF eS r.1.1) (St r.1.1 k d) (trace (St r.1.1 k d) (P.prover N o r.1.1 J1 J2 (P.wire eG eF eS) f (0 + ex0 u)) []) = v).trans (law hP kd z h ho hd ps _ _ _ r.2 _ v n)) fun r k d a x => ans_ok hP h.ni.2.1 _ _ _ _ _ x
end SP
#print axioms CosetLeafHiding.zk2
#print axioms SP.lf_ok
end TowerProofs
