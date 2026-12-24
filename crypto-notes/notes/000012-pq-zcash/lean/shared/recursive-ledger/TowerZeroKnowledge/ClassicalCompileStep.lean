import TowerZeroKnowledge.SeededLevel
/-! The classical compile step: a random function on the prover's private points, N adaptive proofs, a simulator that plants the opened entries. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs.CosetLeafHiding
inductive Adv (In Out Rq Rl : Type) : Type
  | ret (b : Bool)
  | ask (x : In) (k : Out → Adv In Out Rq Rl)
  | prove (r : Rq) (k : Rl → Adv In Out Rq Rl)
variable {In Out Rq Rl I Sd Θ X : Type}
/-- at most q calls and n proofs on every branch -/
inductive Bd : Adv In Out Rq Rl → ℕ → ℕ → Prop
  | ret {b q n} : Bd (.ret b) q n
  | ask {x k q n} : (∀ y, Bd (k y) q n) → Bd (.ask x k) (q + 1) n
  | prove {r k q n} : (∀ y, Bd (k y) q n) → Bd (.prove r k) q (n + 1)
def ov (f : In → Out) (t : In → Option Out) (x : In) : Out := (t x).getD (f x)
theorem ov_ov (f : In → Out) (t u) : ov (ov f t) u = ov f fun x => (u x).or (t x) := funext fun x => by simp only [ov]; cases u x <;> rfl
/-- the entries (P i, g i) for the names in o -/
noncomputable def tb (nm : In → I) (P : I → In) (g : I → Out) (o : I → Prop) (x : In) : Option Out := if P (nm x) = x ∧ o (nm x) then some (g (nm x)) else none
variable [Fintype In] [Fintype Out] [Nonempty Out] [Fintype I] [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ] [Fintype X] [Nonempty X]
theorem av_abs {f g d : X → ℝ} (h : ∀ x, |f x - g x| ≤ d x) : |av f - av g| ≤ av d := by
  rw [av, av, ← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => h x)) (by positivity)
theorem av_nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f := (av_const 0).ge.trans (av_le h)
theorem av_add (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by simp only [av, sum_add_distrib, add_div]
theorem av_mul (c : ℝ) (f : X → ℝ) : av (fun x => c * f x) = c * av f := by simp only [av, ← mul_sum, mul_div_assoc]
theorem av_comm {Y : Type} [Fintype Y] (f : X → Y → ℝ) : (av fun x => av fun y => f x y) = av fun y => av fun x => f x y := by simp only [av, ← sum_div]; rw [sum_comm, div_right_comm]
theorem plant {nm : In → I} {P : I → In} (h : ∀ i, nm (P i) = i) (H : (In → Out) → ℝ) : av H = av fun f => av fun g => H (ov f (tb nm P g fun _ => True)) := by
  let e : (In → Out) × (I → Out) ≃ (In → Out) × (I → Out) := Function.Involutive.toPerm (fun p => (ov p.1 (tb nm P p.2 fun _ => True), fun i => p.1 (P i))) fun p =>
    Prod.ext (funext fun x => by simp only [ov, tb]; split_ifs with y <;> simp [y]) (funext fun i => by simp [ov, tb, h])
  exact (((av_prod fun p : (In → Out) × (I → Out) => H p.1).trans (congrArg av (funext fun z => av_const (H z)))).symm.trans (av_equiv e _).symm).trans (av_prod _)
/-- A prover with a secret seed s. P = its points when the answers are g (by name), a = its answers on f, rel = what it releases, op = the names that the release opens. -/
structure Sch (In Out Rq Rl I Sd Θ : Type) where
  nm : In → I
  P : Rq → Sd → (I → Out) → I → In
  a : Rq → Sd → (In → Out) → I → Out
  rel : Rq → (I → Out) → Rl
  op : Rq → (I → Out) → I → Prop
  sim : Rq → Θ → Rl × (In → Option Out)
namespace Sch
variable (S : Sch In Out Rq Rl I Sd Θ)
noncomputable def out (r : Rq) (s : Sd) (g : I → Out) : Rl × (In → Option Out) := (S.rel r g, tb S.nm (S.P r s g) g (S.op r g))
structure OK (p : ℝ) : Prop where
  nm : ∀ r s g i, S.nm (S.P r s g i) = i
  a : ∀ r s f g, S.a r s f = g ↔ ∀ i, f (S.P r s g i) = g i
  new : ∀ r z, (av fun s => av fun g => if S.P r s g (S.nm z) = z then (1 : ℝ) else 0) ≤ p
  hid : ∀ r z (F : _ → ℝ), (∀ v, 0 ≤ F v) → (av fun s => av fun g => if S.P r s g (S.nm z) = z ∧ ¬ S.op r g (S.nm z) then F (S.out r s g) else 0) ≤ p * av fun s => av fun g => F (S.out r s g)
  law : ∀ r (F : _ → ℝ), (av fun s => av fun g => F (S.out r s g)) = av fun θ => F (S.sim r θ)
noncomputable def VR (f : In → Out) : Adv In Out Rq Rl → ℝ
  | .ret b => if b then 1 else 0
  | .ask x k => VR f (k (f x))
  | .prove r k => av fun s => VR f (k (S.rel r (S.a r s f)))
noncomputable def VS : Adv In Out Rq Rl → (In → Out) → ℝ
  | .ret b, _ => if b then 1 else 0
  | .ask x k, f => VS (k (f x)) f
  | .prove r k, f => av fun θ => VS (k (S.sim r θ).1) (ov f (S.sim r θ).2)
noncomputable def Wt (z : In) : Adv In Out Rq Rl → (In → Out) → ℝ
  | .ret _, _ => 0
  | .ask x k, f => (if x = z then 1 else 0) + Wt z (k (f x)) f
  | .prove r k, f => av fun θ => Wt z (k (S.sim r θ).1) (ov f (S.sim r θ).2)
theorem VR01 (f A) : 0 ≤ S.VR f A ∧ S.VR f A ≤ 1 := by
  induction A with
  | ret b => cases b <;> simp [VR]
  | ask x k ih => exact ih _
  | prove r k ih => exact ⟨av_nn fun _ => (ih _).1, (av_le fun _ => (ih _).2).trans (av_const _).le⟩
theorem VS01 (A) : ∀ f, 0 ≤ S.VS A f ∧ S.VS A f ≤ 1 := by
  induction A with
  | ret b => cases b <;> simp [VS]
  | ask x k ih => exact fun f => ih _ f
  | prove r k ih => exact fun f => ⟨av_nn fun _ => (ih _ _).1, (av_le fun _ => (ih _ _).2).trans (av_const _).le⟩
theorem Wt0 (z A) : ∀ f, 0 ≤ S.Wt z A f := by
  induction A with
  | ret b => exact fun _ => le_rfl
  | ask x k ih => exact fun f => add_nonneg (by split_ifs <;> simp) (ih _ f)
  | prove r k ih => exact fun f => av_nn fun _ => ih _ _
theorem Wt_sum {A q n} (b : Bd A q n) : ∀ f, ∑ z, S.Wt z A f ≤ q := by
  induction b with
  | ret => simp [Wt]
  | @ask x _ _ _ _ ih => intro f; simp only [Wt, sum_add_distrib, sum_ite_eq, mem_univ, if_true]; push_cast; linarith [ih (f x) f]
  | prove _ ih => intro f; simp only [Wt, ← av_sum]; exact (av_le fun _ => ih _ _).trans (av_const _).le
theorem hit (D : In → Prop) [DecidablePred D] (A) : ∀ f f', (∀ x, ¬ D x → f' x = f x) → |S.VS A f' - S.VS A f| ≤ ∑ z, if D z then S.Wt z A f else 0 := by
  induction A with
  | ret b => simp [VS, Wt]
  | ask x k ih =>
    intro f f' e
    by_cases d : D x
    · have a := S.VS01 (.ask x k) f; have b := S.VS01 (.ask x k) f'; have c := S.Wt0 x (k (f x)) f
      refine le_trans ?_ (single_le_sum (f := fun z => if D z then S.Wt z (.ask x k) f else 0) (fun z _ => by split_ifs; exacts [S.Wt0 _ _ _, le_rfl]) (mem_univ x))
      simp only [if_pos d, Wt, if_true]; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    · simp only [VS, e x d]
      exact (ih _ f f' e).trans (sum_le_sum fun z _ => by simp only [Wt]; split_ifs <;> simp)
  | prove r k ih =>
    intro f f' e
    refine (av_abs fun θ => ih _ _ _ fun x d => by simp only [ov, e x d]).trans (le_of_eq ?_)
    rw [av_sum]; exact sum_congr rfl fun z _ => by split_ifs; exacts [rfl, av_const _]
variable {S} {p : ℝ} (h : S.OK p)
include h
theorem swap (r s) (t : In → Option Out) (F : (In → Out) → (I → Out) → ℝ) : (av fun f => if ∀ i, t (S.P r s (S.a r s (ov f t)) i) = none then F (ov f t) (S.a r s (ov f t)) else 0) =
    av fun g => av fun f => if ∀ i, t (S.P r s g i) = none then F (ov (ov f t) (tb S.nm (S.P r s g) g fun _ => True)) g else 0 := by
  refine Eq.trans (b := ∑ g, av fun f => if S.a r s (ov f t) = g then if ∀ i, t (S.P r s g i) = none then F (ov f t) g else 0 else 0) (by rw [← av_sum]; simp) ?_
  rw [av.eq_1 (X := I → Out), sum_div]
  refine sum_congr rfl fun g _ => ?_
  by_cases y : ∀ i, t (S.P r s g i) = none
  swap; · simp [y, av]
  rw [plant (h.nm r s g), div_eq_inv_mul, ← av_mul]
  refine congrArg av (funext fun f => ?_)
  have e : ∀ g', ov (ov f (tb S.nm (S.P r s g) g' fun _ => True)) t = ov (ov f t) (tb S.nm (S.P r s g) g' fun _ => True) := fun g' => funext fun x => by
    simp only [ov, tb]; split_ifs with z; exacts [by rw [← z.1, y]; rfl, rfl]
  simp only [e, h.a, if_pos y, show ∀ g' i, ov (ov f t) (tb S.nm (S.P r s g) g' fun _ => True) (S.P r s g i) = g' i from fun g' i => by simp [ov, tb, h.nm], ← funext_iff]
  rw [av, sum_ite_eq', if_pos (mem_univ _), div_eq_inv_mul]
theorem fresh (r) (t : In → Option Out) (F : (In → Out) → (I → Out) → ℝ) (F01 : ∀ f g, 0 ≤ F f g ∧ F f g ≤ 1) : |(av fun s => av fun f => F (ov f t) (S.a r s (ov f t))) -
    av fun s => av fun g => av fun f => F (ov (ov f t) (tb S.nm (S.P r s g) g fun _ => True)) g| ≤ #{x | t x ≠ none} * p := by
  refine (av_abs (d := fun s => av fun g => if ∀ i, t (S.P r s g i) = none then 0 else 1) fun s => ?_).trans ?_
  · have a := swap h r s t F; have b := swap h r s t fun f g => 1 - F f g
    have k : ∀ {X : Type} [Fintype X] [Nonempty X] (c : X → Prop) [DecidablePred c] (v : X → ℝ), (∀ x, 0 ≤ v x ∧ v x ≤ 1) → (av fun x => if c x then v x else 0) ≤ av v ∧ av v + (av fun x => if c x then 1 - v x else 0) ≤ 1 :=
      fun c _ v y => ⟨av_le fun x => by split_ifs; exacts [le_rfl, (y x).1], by rw [← av_add]; exact (av_le fun x => by split_ifs <;> linarith [(y x).2]).trans (av_const _).le⟩
    have k1 := k (fun f => ∀ i, t (S.P r s (S.a r s (ov f t)) i) = none) _ fun f => F01 (ov f t) (S.a r s (ov f t))
    have k2 := k (fun u : (I → Out) × (In → Out) => ∀ i, t (S.P r s u.1 i) = none) _ fun u => F01 (ov (ov u.2 t) (tb S.nm (S.P r s u.1) u.1 fun _ => True)) u.1
    rw [a, b] at k1; simp only [av_prod] at k2
    have e : ((av fun g => av fun f => if ∀ i, t (S.P r s g i) = none then F (ov (ov f t) (tb S.nm (S.P r s g) g fun _ => True)) g else 0) +
        av fun g => av fun f => if ∀ i, t (S.P r s g i) = none then 1 - F (ov (ov f t) (tb S.nm (S.P r s g) g fun _ => True)) g else 0) + (av fun g => if ∀ i, t (S.P r s g i) = none then 0 else 1) = 1 := by
      simp only [← av_add]; exact (congrArg av (funext fun g => by split_ifs <;> simp [av_const])).trans (av_const 1)
    rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  refine (av_le fun s => av_le (g := fun g => ∑ z, if t z ≠ none then if S.P r s g (S.nm z) = z then 1 else 0 else 0) fun g => ?_).trans ?_
  · have n : ∀ z, (0 : ℝ) ≤ if t z ≠ none then if S.P r s g (S.nm z) = z then 1 else 0 else 0 := fun z => by split_ifs <;> simp
    split_ifs with y; exact sum_nonneg fun z _ => n z
    obtain ⟨i, y⟩ := not_forall.mp y
    exact le_trans (by simp [y, h.nm]) (single_le_sum (fun z _ => n z) (mem_univ (S.P r s g i)))
  simp only [av_sum]
  rw [card_filter, Nat.cast_sum, sum_mul]
  exact sum_le_sum fun z _ => by split_ifs; exacts [by simpa using h.new r z, by simp [av_const]]
theorem zk_tab (p0 : 0 ≤ p) {A q n} (b : Bd A q n) : ∀ (t : In → Option Out) (c : ℕ), #{x | t x ≠ none} ≤ c →
    |(av fun f => S.VR (ov f t) A) - av fun f => S.VS A (ov f t)| ≤ n * (c + 2 * q + n * Fintype.card I) * p := by
  induction b with
  | ret => intro t c _; simp only [VR, VS, sub_self, abs_zero]; positivity
  | @ask x k q n _ ih =>
    intro t c l
    rw [av_upd x, av_upd x fun f => S.VS _ _, av_comm, av_comm fun z y => S.VS _ _]
    refine (av_abs fun y => ?_).trans (av_const _).le
    have e : ∀ f, ov (Function.update f x y) t = ov f (Function.update t x (some ((t x).getD y))) := fun f => funext fun z => by by_cases u : z = x <;> simp [ov, u]
    simp only [e, VR, VS, show ∀ f, ov f (Function.update t x (some ((t x).getD y))) x = (t x).getD y from fun f => by simp [ov]]
    refine (ih _ _ (c + 1) ((card_le_card (t := insert x (univ.filter (t · ≠ none))) fun z m => ?_).trans ((card_insert_le _ _).trans (by omega)))).trans (by push_cast; gcongr _ * ?_ * _; linarith)
    by_cases u : z = x <;> simp_all
  | @prove r k q n b ih =>
    intro t c l
    have s1 := fresh h r t (fun f g => S.VR f (k (S.rel r g))) fun _ _ => S.VR01 _ _
    have s2 := (av_abs fun s => (av_abs fun g => ih (S.rel r g) (fun x => (tb S.nm (S.P r s g) g (fun _ => True) x).or (t x)) (c + Fintype.card I)
      ((card_le_card (t := univ.filter (t · ≠ none) ∪ image (S.P r s g) univ) fun z m => by
        by_cases y : S.P r s g (S.nm z) = z
        · exact mem_union_right _ (mem_image.mpr ⟨_, mem_univ _, y⟩)
        · exact mem_union_left _ (by simpa [tb, y] using m)).trans ((card_union_le _ _).trans (add_le_add l card_image_le)))).trans (av_const _).le).trans (av_const _).le
    simp only [← ov_ov] at s2
    have s3 : |(av fun f => av fun s => av fun g => S.VS (k (S.rel r g)) (ov (ov f t) (tb S.nm (S.P r s g) g fun _ => True))) - av fun f => S.VS (.prove r k) (ov f t)| ≤ p * q := by
      refine (av_abs fun f => ?_).trans (av_const _).le
      rw [VS, ← h.law r fun v => S.VS (k v.1) (ov (ov f t) v.2)]
      refine (av_abs fun s => av_abs fun g => S.hit (fun z => S.P r s g (S.nm z) = z ∧ ¬ S.op r g (S.nm z)) _ _ _ fun x d => ?_).trans ?_
      · simp only [ov, tb, out]; by_cases y : S.P r s g (S.nm x) = x <;> simp_all
      simp only [av_sum]
      refine (sum_le_sum fun z _ => h.hid r z (fun v => S.Wt z (k v.1) (ov (ov f t) v.2)) fun _ => S.Wt0 _ _ _).trans ?_
      simp only [← mul_sum, ← av_sum]
      exact mul_le_mul_of_nonneg_left ((av_le fun _ => (av_le fun _ => S.Wt_sum (b _) _).trans (av_const _).le).trans (av_const _).le) p0
    rw [av_comm, congrArg av (funext fun s => av_comm _)] at s3
    rw [av_comm] at s1
    refine ((abs_sub_le _ _ _).trans (add_le_add s1 ((abs_sub_le _ _ _).trans (add_le_add s2 s3)))).trans ?_
    have : (#{x | t x ≠ none} : ℝ) ≤ c := by exact_mod_cast l
    have u : 0 ≤ (q + (n + 1) * Fintype.card I : ℝ) * p := by positivity
    push_cast; nlinarith [mul_le_mul_of_nonneg_right this p0]
/-- Zero knowledge, classical: q calls, n adaptive proofs -/
theorem zk (p0 : 0 ≤ p) {A q n} (b : Bd A q n) : |(av fun f => S.VR f A) - av (S.VS A)| ≤ n * (2 * q + n * Fintype.card I) * p := by
  simpa [show ∀ f : In → Out, ov f (fun _ => none) = f from fun _ => rfl] using zk_tab h p0 b (fun _ => none) 0 (by simp)
end Sch
#print axioms Sch.zk
end TowerProofs.CosetLeafHiding
