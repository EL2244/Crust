import TowerZeroKnowledge.LeafPrivateCalls
import TowerZeroKnowledge.RepeatedHiddenWords
/-! Zero knowledge when the hidden words are long-lived and repeat (masks f(tag, point of the request and its hidden word)). -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs.CosetLeafHiding
variable {D R V J IM Dat M K W Ω Θ Rq St Ix : Type} {c b : ℕ}
  [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype J] [Fintype IM] [Inhabited IM] [Fintype Dat] [AddCommGroup M] [Fintype K] [Nonempty K] [Fintype Ω] [Nonempty Ω] [Fintype Θ] [Nonempty Θ] [Fintype Ix]
theorem pr_ind {X : Type} [Fintype X] (p : X → Prop) : pr p = av fun x => ind (p x) 1 := by simp [pr, av, ind]
theorem inj_pt {Y : Type} {m : D → Y} (i : Function.Injective m) (y : Y) {x : ℝ} (x0 : 0 ≤ x) : (av fun s => ind (m s = y) x) ≤ (Fintype.card D : ℝ)⁻¹ * x :=
  (av_le fun s => by unfold ind; split_ifs with a d; exacts [le_rfl, (d (a ▸ (Function.leftInverse_invFun i _).symm)).elim, x0, le_rfl]).trans (av_pt (Function.invFun m y) x).le
def S1 (m : Rq → D → D × Dat) : Sch (IM × D × Dat) (D × R) Rq (IM → D × R) IM D (IM → D × R) :=
  ⟨Prod.fst, fun r s _ i => (i, m r s), fun r s f i => f (i, m r s), fun _ g => g, fun _ _ _ => False, fun _ g => (g, fun _ => none)⟩
theorem S1_ok {m : Rq → D → D × Dat} (i : ∀ r, Function.Injective (m r)) : (S1 (IM := IM) (R := R) m).OK (Fintype.card D : ℝ)⁻¹ := by
  have o : ∀ r s g, (S1 (IM := IM) (R := R) m).out r s g = (g, fun _ => none) := fun r s g => Prod.ext rfl (funext fun x => if_neg fun y => y.2)
  have k : ∀ r (z : IM × D × Dat) (F : (IM → D × R) → ℝ), (∀ g, 0 ≤ F g) → (av fun s => av fun g => ind (m r s = z.2) (F g)) ≤ (Fintype.card D : ℝ)⁻¹ * av F := fun r z F F0 => by
    rw [av_comm, ← av_mul]; exact av_le fun g => inj_pt (i r) _ (F0 g)
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => funext_iff, fun r z => ?_, fun r z F F0 => ?_, fun r F => by simp only [o, av_const]; rfl⟩
  · refine le_trans (le_of_eq ?_) ((k r z (fun _ => 1) fun _ => zero_le_one).trans (by simp [av_const]))
    simp [S1, ind, Prod.ext_iff (y := z)]; congr!
  · simp only [o, av_const]
    refine le_trans (le_of_eq ?_) (k r z _ fun g => F0 _)
    simp [S1, ind, Prod.ext_iff (y := z)]; congr!
theorem S1_VS (m : Rq → D → D × Dat) (A f) : (S1 (IM := IM) (R := R) m).VS A f = VU f A := by
  induction A with
  | ret => rfl
  | ask x k ih => exact ih _
  | prove r k ih => exact congrArg av (funext fun g => ih g)
namespace Lf
variable (L : Lf D R V J IM Dat M K W Ω Θ Rq St c b)
/-- the prover with the hidden word sd r -/
noncomputable def VL (sd : Rq → D) (f : Nm c IM J b × D × Dat → D × R) : Adv (Nm c IM J b × D × Dat) (D × R) Rq (Out J (D × V) K D W) → ℝ
  | .ret y => if y then 1 else 0
  | .ask x k => VL sd f (k (f x))
  | .prove r k => VL sd f (k (L.sch.rel r (L.ans r (sd r) f)))
def n1 (z : Nm c IM J b × D × Dat) : IM × D × Dat := (z.1.elim default (·.elim id default), z.2)
def p1 (z : IM × D × Dat) : Nm c IM J b × D × Dat := (.inr (.inl z.1), z.2)
noncomputable def rm (r : Rq) (gm : IM → D × R) (f : Nm c IM J b × D × Dat → D × R) := let u := L.dec r gm; L.sch.rel r (Sum.elim (fun _ => gm default) (Sum.elim gm fun x =>
  chn (u.2.2 x.1).1 (fun j y => f (.inr (.inr (x.1, j)), y, L.dat j (L.leaf r u.2.1 x.1 + L.T u.1 (u.2.2 x.1), u.2.2 x.1))) x.2))
noncomputable def tr (f : Nm c IM J b × D × Dat → D × R) : Adv (Nm c IM J b × D × Dat) (D × R) Rq (Out J (D × V) K D W) → Adv (IM × D × Dat) (D × R) Rq (IM → D × R)
  | .ret y => .ret y
  | .ask z k => .ask (n1 z) fun y => tr f (k (ov f (tb n1 p1 (fun _ => y) fun _ => True) z))
  | .prove r k => .prove r fun g => tr f (k (L.rm r g f))
noncomputable def advL (ix : Rq → Ix) (A : Adv (Nm c IM J b × D × Dat) (D × R) Rq (Out J (D × V) K D W)) : ℝ := |(av fun κ : Ix → D => av fun f => L.VL (fun r => κ (ix r)) f A) - av (L.sch.VS A)|
variable {L} {m : Rq → D → D × Dat} (hm : ∀ r s y, L.mp r s y = m r s)
theorem tr_bd (f) {A q n} (h : Bd A q n) : Bd (L.tr f A) q n := by induction h with | ret => exact .ret | ask _ ih => exact .ask fun _ => ih _ | prove _ ih => exact .prove fun _ => ih _
theorem tr_sep (f) {ap A U} (h : Sep ap A U) : Sep ap (L.tr f A) U := by induction h with | ret => exact .ret | ask _ ih => exact .ask fun _ => ih _ | prove a _ ih => exact .prove a fun _ => ih _
include hm
theorem rel_eq (r s f g) : L.sch.rel r (L.ans r s (ov f (tb n1 p1 g fun _ => True))) = L.rm r (fun i => g (i, m r s)) f := by
  have a : ∀ i y, ov f (tb n1 p1 g fun _ => True) (.inr (.inl i), y) = g (i, y) := fun i y => by simp [ov, tb, n1, p1]
  have d : ∀ x y, ov f (tb n1 p1 g fun _ => True) (.inr (.inr x), y) = f (.inr (.inr x), y) := fun i y => by simp [ov, tb, n1, p1]
  simp only [ans, a, d, hm]; rfl
theorem VL_eq (sd f g A) : L.VL sd (ov f (tb n1 p1 g fun _ => True)) A = VK (fun r i => (i, m r (sd r))) g (L.tr f A) := by
  induction A with
  | ret => rfl
  | ask x k ih => exact ih _
  | prove r k ih => rw [VL, rel_eq hm]; exact ih _
theorem VR_eq (f g A) : L.sch.VR (ov f (tb n1 p1 g fun _ => True)) A = (S1 m).VR g (L.tr f A) := by
  induction A with
  | ret => rfl
  | ask x k ih => exact ih _
  | prove r k ih => exact congrArg av (funext fun s => (congrArg (fun y => L.sch.VR _ (k y)) (rel_eq hm r s f g)).trans (ih _))
/-- two requests under one hidden word name the same point for at most C of its values; an exact repeat gives the same bytes and is left out -/
theorem zkL (i : ∀ r, Function.Injective (m r)) (ix : Rq → Ix) {C : ℝ} (c1 : 1 ≤ C) {A q n} (bd : Bd A q n) (s : Sep (fun r s => ix r = ix s → pr (fun x => m r x = m s x) ≤ C * (Fintype.card D : ℝ)⁻¹) A []) :
    L.advL ix A ≤ n * (3 * q + n * (C + Fintype.card IM)) / Fintype.card D + L.adv A := by
  refine (abs_sub_le _ (av fun f => L.sch.VR f A) _).trans (add_le_add ?_ le_rfl)
  have pl := fun H => plant (Out := D × R) (nm := n1 (c := c) (IM := IM) (J := J) (b := b) (D := D) (Dat := Dat)) (P := p1) (fun _ => rfl) H
  have e1 := fun sd => pl fun f => L.VL sd f A
  have e2 := pl fun f => L.sch.VR f A
  simp only [VL_eq hm, VR_eq hm] at e1 e2
  have t := fun f => (abs_sub_le _ _ _).trans (add_le_add (prf (nm := Prod.fst) (P := fun (κ : Ix → D) r i => (i, m r (κ (ix r)))) (p := (Fintype.card D : ℝ)⁻¹) (p2 := C * (Fintype.card D : ℝ)⁻¹) ⟨by positivity, by positivity⟩ (fun r x => ?_) (fun r u a => ?_)
    (fun _ _ _ => rfl) (tr_bd f bd) (tr_sep f s)) ((abs_sub_comm _ _).le.trans (by simpa only [funext (S1_VS m _)] using Sch.zk (S1_ok i) (by positivity) (tr_bd (L := L) f bd))))
  · have := (av_abs t).trans (av_const _).le
    rw [av_comm] at this
    convert this using 1
    · congr 2; exacts [congrArg av (funext fun κ => by convert e1 _), by convert e2]
    · ring
  · refine le_trans (le_of_eq ?_) ((avg_pi (ix r) fun y => ind (m r y = x.2) 1).le.trans ((inj_pt (i r) x.2 zero_le_one).trans (mul_one _).le))
    exact congrArg av (funext fun κ => congrArg (ind · 1) (propext ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext rfl e⟩))
  · by_cases e : ix r = ix u
    · refine le_trans (le_of_eq ?_) ((avg_pi (ix u) fun y => ind (m r y = m u y) 1).le.trans (le_trans (le_of_eq (pr_ind _).symm) (a e)))
      exact congrArg av (funext fun κ => (by rw [e]; unfold ind; congr; exact propext ⟨fun ⟨_, z⟩ => congrArg Prod.snd z, fun z => ⟨default, Prod.ext rfl z⟩⟩))
    rw [av_upd (ix r)]
    refine (av_le fun κ => le_trans (le_of_eq ?_) ((inj_pt (i r) (m u (κ (ix u))) zero_le_one).trans ((mul_one _).le.trans (le_mul_of_one_le_left (by positivity) c1)))).trans (av_const _).le
    simp [ind, Function.update_of_ne (Ne.symm e)]; congr!
end Lf
#print axioms Lf.zkL
end TowerProofs.CosetLeafHiding
