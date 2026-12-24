import TowerZeroKnowledge.ClassicalCompileStep
/-! A hidden word that REPEATS: calls on points keyed by long-lived uniform words give fresh values, as long as two requests meet on one point only with chance p2. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs.CosetLeafHiding
variable {In Out Rq I Kp : Type} [Fintype In] [Fintype Out] [Nonempty Out] [Fintype I] [Fintype Kp] [Nonempty Kp] (nm : In → I)
noncomputable def VK (P : Rq → I → In) (f : In → Out) : Adv In Out Rq (I → Out) → ℝ
  | .ret b => if b then 1 else 0
  | .ask x k => VK P f (k (f x))
  | .prove r k => VK P f (k fun i => f (P r i))
noncomputable def VU (f : In → Out) : Adv In Out Rq (I → Out) → ℝ
  | .ret b => if b then 1 else 0
  | .ask x k => VU f (k (f x))
  | .prove _ k => av fun g => VU f (k g)
/-- bad events of the run with fresh values: Q = points asked, U = requests made -/
noncomputable def Bw (P : Rq → I → In) (f : In → Out) : Adv In Out Rq (I → Out) → List In → List Rq → ℝ
  | .ret _, _, _ => 0
  | .ask x k, Q, U => (U.map fun r => if P r (nm x) = x then (1 : ℝ) else 0).sum + Bw P f (k (f x)) (x :: Q) U
  | .prove r k, Q, U => (Q.map fun x => if P r (nm x) = x then (1 : ℝ) else 0).sum + (U.map fun s => if ∃ i, P r i = P s i then (1 : ℝ) else 0).sum + av fun g => Bw P f (k g) Q (r :: U)
/-- on every branch, any two requests are apart -/
inductive Sep (ap : Rq → Rq → Prop) {Rl : Type} : Adv In Out Rq Rl → List Rq → Prop
  | ret {b U} : Sep ap (.ret b) U
  | ask {x k U} : (∀ y, Sep ap (k y) U) → Sep ap (.ask x k) U
  | prove {r k U} : (∀ s ∈ U, ap r s) → (∀ y, Sep ap (k y) (r :: U)) → Sep ap (.prove r k) U
theorem ls_nn {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] : 0 ≤ (l.map fun a => if p a then (1 : ℝ) else 0).sum := List.sum_nonneg fun x m => by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp m; split_ifs <;> simp
theorem ls_one {α : Type} {l : List α} {p : α → Prop} [DecidablePred p] {a} (m : a ∈ l) (h : p a) : 1 ≤ (l.map fun a => if p a then (1 : ℝ) else 0).sum :=
  List.single_le_sum (fun x m => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp m; split_ifs <;> simp) _ (List.mem_map.mpr ⟨a, m, if_pos h⟩)
theorem ls_av {α : Type} {c : ℝ} (F : Kp → α → ℝ) : ∀ l : List α, (∀ a ∈ l, av (F · a) ≤ c) → (av fun κ => (l.map (F κ)).sum) ≤ l.length * c
  | [], _ => by simp [av]
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, av_add, List.length_cons]; push_cast
    linarith [h a (by simp), ls_av F l fun b m => h b (by simp [m])]
variable {nm}
theorem d01 (P : Rq → I → In) (f f') (A : Adv In Out Rq (I → Out)) : |VK P f A - VU f' A| ≤ 1 := by
  have a : 0 ≤ VK P f A ∧ VK P f A ≤ 1 := by
    induction A with
    | ret b => cases b <;> simp [VK]
    | ask x k ih => exact ih _
    | prove r k ih => exact ih _
  have b : 0 ≤ VU f' A ∧ VU f' A ≤ 1 := by
    clear a; induction A with
    | ret b => cases b <;> simp [VU]
    | ask x k ih => exact ih _
    | prove r k ih => exact ⟨av_nn fun _ => (ih _).1, (av_le fun _ => (ih _).2).trans (av_const _).le⟩
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem Bw0 (P : Rq → I → In) (f) (A : Adv In Out Rq (I → Out)) : ∀ Q U, 0 ≤ Bw nm P f A Q U := by
  induction A with
  | ret b => exact fun _ _ => le_rfl
  | ask x k ih => exact fun _ _ => add_nonneg (ls_nn _ _) (ih _ _ _)
  | prove r k ih => exact fun _ _ => add_nonneg (add_nonneg (ls_nn _ _) (ls_nn _ _)) (av_nn fun _ => ih _ _ _)
theorem key_tab {P : Rq → I → In} (h : ∀ r i, nm (P r i) = i) (A : Adv In Out Rq (I → Out)) : ∀ (t u : In → Option Out) Q U, (∀ x, t x ≠ none → x ∈ Q) → (∀ x, u x ≠ none → ∃ r ∈ U, P r (nm x) = x) →
    |(av fun f => VK P (ov (ov f t) u) A) - av fun f => VU (ov f t) A| ≤ av fun f => Bw nm P (ov f t) A Q U := by
  induction A with
  | ret b => intros; simp [VK, VU, Bw, av]
  | ask x k ih =>
    intro t u Q U a b
    by_cases y : u x = none
    swap
    · obtain ⟨r, m, e⟩ := b x y
      exact av_abs fun f => (d01 _ _ _ _).trans ((ls_one m e).trans (le_add_of_nonneg_right (Bw0 _ _ _ _ _)))
    rw [av_upd x, av_upd x fun f => VU _ _, av_upd x fun f => Bw _ _ _ _ _ _, av_comm, av_comm fun z y => VU _ _, av_comm fun z y => Bw _ _ _ _ _ _]
    refine av_abs fun z => ?_
    have e : ∀ f, ov (Function.update f x z) t = ov f (Function.update t x (some ((t x).getD z))) := fun f => funext fun w => by by_cases u : w = x <;> simp [ov, u]
    simp only [e, VK, VU, Bw, show ∀ f, ov f (Function.update t x (some ((t x).getD z))) x = (t x).getD z from fun f => by simp [ov], show ∀ f, ov f u x = f x from fun f => by simp [ov, y]]
    exact (ih _ _ u (x :: Q) U (fun w m => by by_cases c : w = x <;> simp_all) b).trans (av_le fun f => le_add_of_nonneg_left (ls_nn _ _))
  | prove r k ih =>
    intro t u Q U a b
    by_cases y : ∀ i, t (P r i) = none ∧ u (P r i) = none
    swap
    · obtain ⟨i, y⟩ := not_forall.mp y
      refine av_abs fun f => (d01 _ _ _ _).trans (le_trans ?_ (le_add_of_nonneg_right (av_nn fun _ => Bw0 _ _ _ _ _)))
      rcases not_and_or.mp y with y | y
      · exact (ls_one (a _ y) (by rw [h])).trans (le_add_of_nonneg_right (ls_nn _ _))
      · obtain ⟨s, m, e⟩ := b _ y
        exact (ls_one m ⟨i, by rw [← e, h]⟩).trans (le_add_of_nonneg_left (ls_nn _ _))
    have e : ∀ f g, ov (ov (ov f (tb nm (P r) g fun _ => True)) t) u = ov (ov f t) fun x => (tb nm (P r) g (fun _ => True) x).or (u x) := fun f g => funext fun x => by
      simp only [ov, tb]; split_ifs with z; exacts [by rw [← z.1, (y _).1, (y _).2]; rfl, rfl]
    rw [plant (h r)]
    simp only [e, VK, VU, Bw, show ∀ f g, (fun i => ov f (fun x => (tb nm (P r) g (fun _ => True) x).or (u x)) (P r i)) = g from fun f g => funext fun i => by simp [ov, tb, h]]
    rw [av_comm, av_comm fun f g => VU _ _]
    refine (av_abs fun g => ih g t _ Q (r :: U) a fun x m => ?_).trans ((av_comm _).le.trans (av_le fun f => le_add_of_nonneg_left (add_nonneg (ls_nn _ _) (ls_nn _ _))))
    by_cases c : P r (nm x) = x
    · exact ⟨r, by simp, c⟩
    · obtain ⟨s, m, e⟩ := b x (by simpa [tb, c] using m); exact ⟨s, by simp [m], e⟩
variable {P : Kp → Rq → I → In} {ap : Rq → Rq → Prop} {p p2 : ℝ} (p0 : 0 ≤ p ∧ 0 ≤ p2) (h1 : ∀ r x, (av fun κ => if P κ r (nm x) = x then (1 : ℝ) else 0) ≤ p)
  (h2 : ∀ r s, ap r s → (av fun κ => if ∃ i, P κ r i = P κ s i then (1 : ℝ) else 0) ≤ p2)
include p0 h1 h2
theorem Bw_av (f) {A : Adv In Out Rq (I → Out)} {q n} (b : Bd A q n) : ∀ Q U, Sep ap A U → (av fun κ => Bw nm (P κ) f A Q U) ≤ (U.length * q + n * (Q.length + q)) * p + n * (U.length + n) * p2 := by
  obtain ⟨_, _⟩ := p0
  induction b with
  | ret => intros; simp only [Bw, av_const]; positivity
  | @ask x k q n _ ih =>
    intro Q U s; cases s with | ask s => ?_
    have := ih (f x) (x :: Q) U (s _); have c := ls_av _ U fun r _ => h1 r x
    simp only [Bw, av_add, List.length_cons] at this ⊢; push_cast at this ⊢; linarith
  | @prove r k q n _ ih =>
    intro Q U s; cases s with | prove a s => ?_
    have := (av_le fun g => ih g Q (r :: U) (s g)).trans (av_const _).le; have c := ls_av _ Q fun x _ => h1 r x; have d := ls_av _ U fun s m => h2 r s (a s m)
    rw [av_comm] at this
    have u : 0 ≤ (n + 1 : ℝ) * p2 := by positivity
    simp only [Bw, av_add, List.length_cons] at this ⊢; push_cast at this ⊢; linarith
/-- q calls, n requests -/
theorem prf (h : ∀ κ r i, nm (P κ r i) = i) {A : Adv In Out Rq (I → Out)} {q n} (b : Bd A q n) (s : Sep ap A []) : |(av fun κ => av fun f => VK (P κ) f A) - av fun f => VU f A| ≤ n * q * p + n * n * p2 := by
  rw [← av_const (X := Kp) (av fun f => VU f A)]
  refine (av_abs fun κ => key_tab (h κ) A (fun _ => none) (fun _ => none) [] [] (by simp) (by simp)).trans ((av_comm _).le.trans ((av_le fun f => Bw_av p0 h1 h2 _ b _ _ s).trans (by simp [av_const])))
#print axioms prf
end TowerProofs.CosetLeafHiding
