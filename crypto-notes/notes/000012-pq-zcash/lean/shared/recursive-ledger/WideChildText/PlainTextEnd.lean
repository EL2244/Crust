import WideChildText.WideFrontHandOff
/-! The end of a plain verifier's text: the weights of the list levels, then the last test (wp_closing without its first level). -/
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf Finset
open TowerProofs (mle folds trunc)
open TowerProofs.HiddenFolds (ek xw ptE σ Cl)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {S : Shp} {o : Op} {d : Od S} {dm : ℕ} {a : E}
variable (ρ) in
noncomputable def lv : Lw → List FF → List FF → FF → FF
  | [], _, _, a => a
  | x :: l, kq, rp, a => lv l (kq.drop x.2) (rp.drop x.2) ((a + (x.1.map fun q => (List.zipWith (· + ·) (vs ρ q.1) kq).prod * ev ρ q.2).sum) * (rp.take x.2).prod)
theorem wp_lvW : ∀ l kq rp a, Wp ρ B (lvW l kq rp a) fun y => ev ρ y = lv ρ l (vs ρ kq) (vs ρ rp) (ev ρ a)
  | [], _, _, _ => .pure rfl
  | x :: l, kq, rp, a => by
    rw [lvW]
    wp wp_mp (Q := fun q y => (List.zipWith (· + ·) (vs ρ q.1) (vs ρ kq)).prod * ev ρ q.2 = ev ρ y.1 * ev ρ y.2) _ (fun q _ => (wp_prod _).bind fun y e => .pure (by simp [e, vs, List.map_zipWith])) with e, he
    wp wp_dot _ _ with u, hu; wp wp_prod _ with v, hv
    refine (wp_lvW l _ _ _).mono fun y z => ?_
    rw [z, lv, hv, vs_cons, List.prod_cons, hu, vs_drop, vs_drop, vs_take, dv, show e.map _ = x.1.map _ by rw [eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact he]
/-- sizes of the pinned level that the text relies on -/
def FitP (S : Shp) : Prop := S.mh ≤ S.mq ∧ 3 * 2 ^ S.kk ≤ 2 ^ S.li ∧ 2 ^ S.mm * S.H + S.r + 1 ≤ 2 ^ S.mm * 2 ^ S.mq ∧ 2 ^ S.mm * (S.H + 3) ≤ 2 ^ S.mm * 2 ^ S.mq + 1 ∧ 0 < S.t1 ∧ 0 < S.H
variable (ρ S o d) in
structure PinOk : Prop where
  A : o.A = [] ∧ o.g0 = []
  r1 : o.r1.length = S.kk + S.mm
  ri : o.ri.length = S.li
  ra : o.ra.length = S.mq
  fin : fn ρ o.fin = trunc S.H (dE d.h)
  g1 : o.g1.length = S.t1 ∧ ∀ j < S.t1, fn ρ o.g1 j = d.γ1 ^ (j + 1)
  sd : ∀ j, fk ρ o.sd (2 * j.1) = oF (d.sd j).1 ∧ fk ρ o.sd (2 * j.1 + 1) = oF (d.sd j).2
  gg : fk ρ o.gg = trunc (S.pn.k + S.r) fun i => oF (dF d.g i)
  g2 : fk ρ o.g2 = trunc S.pn.k2 fun i => oF (dF d.g2 i)
  D : o.D.length = S.t1 ∧ ∀ y, ∀ j < S.t1, vk ρ (o.D.getD j y).2.1 = d.cs j ∧ (d.cs j).length = 3 * 2 ^ S.kk ∧ (vk ρ (o.D.getD j y).2.2).map ek = R (S.mm + S.mq) (σ^[·] (ptE (d.X1 j)))
theorem wp_closW (h : FitP S) (ho : PinOk ρ S o d) : Wp ρ B (closing (sp S dm) o [] a) fun _ => ∀ A, ev ρ a = mle (vs ρ (o.r1 ++ o.ra.take S.mh)) A → Last ρ S o d A := by
  obtain ⟨mq, li, n1, n2, -, H0⟩ := h
  have m0 := Nat.two_pow_pos S.mm; have m1 := Nat.mul_pos m0 H0
  unfold closing
  wp wp_any _ with kq, -; wp wp_any _ with y1, -
  wp wp_dot0 _ with y2, e2; wp wp_prod _ with y3, e3; wp wp_mle _ _ with fe, e4
  wp wp_fl (fun l b => ev ρ b * ((vs ρ l).map (1 + ·)).prod = ev ρ (a + y3) * ((vs ρ (o.ra.drop S.mh)).map (1 + ·)).prod) (fun x l b i => (wp_mad _ _ _).mono fun y u => by rw [u, ← i, vs_cons, List.map_cons, List.prod_cons]; ring) _ _ rfl with y5, e5
  wp wp_kap' _ with ki, ci; wp wp_kap' _ with ka, ca; wp wp_eqT _ (by positivity) with ei, ⟨-, e6⟩
  wp wp_eqT _ (Nat.div_pos (by simp only [sp, Sp.k1]; omega) m0) with ea, ⟨-, e7⟩
  wp wp_mr _ fun i _ => wp_cj _ ki 0 _ (pow_one _).symm with c1, e8
  have nN : max (sp S dm).k1 (sp S dm).k2 ≤ 2 ^ S.mm * 2 ^ o.ra.length := by simp only [sp, Sp.k1, Sp.k2, ho.ra]; omega
  refine (wp_str _ (V := S.pn.ck d.sd (vs ρ ki)) m0 e7 ⟨by simp only [sp, Sp.k1]; omega, nN⟩ (fun i => ?_) (fun i l => dif_neg (not_lt.2 l))).bind fun cj e9 => ?_
  · unfold Pn.ck; split
    · next l => have := e8.2 (Z, cs 0) i l; simp only [zero_add, ev_k, ← fk.eq_1, (ho.sd ⟨i, l⟩).1, (ho.sd ⟨i, l⟩).2] at this; rw [g, List.getD_map (d := (Z, cs 0)), this]; rfl
    · next l => exact fn_big (by rw [List.length_map, e8.1]; exact not_lt.1 l)
  wp wp_str (fun i => ⟨gk o.gg i, gk o.g2 i, cs 0⟩) (V := S.pn.gK d.g d.g2) m0 e7 ⟨le_rfl, nN⟩ (fun i => by rw [ev_def, ← fk.eq_1, ← fk.eq_1, ho.gg, ho.g2, v_cs, show ek 0 = 0 from TowerProofs.HiddenFolds.ek_0, zero_mul, add_zero, mul_comm]; rfl)
    (fun i l => by rw [Pn.gK, trunc, trunc, if_neg (show ¬ i < S.pn.k + S.pn.r from not_lt.2 (le_of_max_le_left l)), if_neg (show ¬ i < S.pn.k2 from not_lt.2 (le_of_max_le_right l)), mul_zero, add_zero]) with gp, e10
  refine (wp_mi (n := S.t1) (Q := fun j y => let x := ptE (d.X1 j); ev ρ y.1 * ev ρ y.2 = (mle (vs ρ o.ri) (trunc S.pn.w fun i => oF (dF (d.cs j) i)) * ∑ b ∈ range (2 ^ S.mm), mle (vs ρ o.ra) (fun a => S.pn.ck d.sd (vs ρ ki) (b + 2 ^ S.mm * a)) * xw x b +
    ∑ b ∈ range (2 ^ S.mm), mle (vs ρ o.ra) (fun a => S.pn.gK d.g d.g2 (b + 2 ^ S.mm * a)) * xw x b) * (RecursiveVerifier.kp (vs ρ ka) (fun b => σ^[b + S.mm] x) * d.γ1 ^ (j + 1))) ((Z, [], []), Z) (by simp [ho.D.1, ho.g1.1]) (fun j l => ?_)).bind fun y6 e11 => ?_
  · obtain ⟨p1, p2, p3⟩ := ho.D.2 (Z, [], []) j l
    rw [show (o.D.zip o.g1).getD j ((Z, [], []), Z) = (o.D.getD j (Z, [], []), g o.g1 j) by simp [g, ho.D.1, ho.g1.1, l]]
    generalize o.D.getD j _ = x at p1 p3
    rw [R_add] at p3
    wp wp_tens (fun x => ev ρ x = ek (x.a.v ρ)) (fun a b u v => (wp_mulk _ _).bind fun y q => .pure ⟨ev_k _, by rw [ev_k, q, u, v]⟩) (List.forall_mem_map.2 fun _ _ => ev_k _) (n := S.mm) (z := ptE (d.X1 j))
      (by rw [show vs ρ ((x.2.2.take (sp S dm).mm).map k) = ((vk ρ x.2.2).map ek).take S.mm by simp [vs, vk, sp, Function.comp_def], p3, List.take_left' (len_R ..)]) with tb, t
    wp wp_dot0 _ with u, q1; wp t _ with a, q2; wp t _ with b, q3; wp wp_mad _ _ _ with y, q4; wp wp_prod _ with z, q5
    refine .pure ?_
    rw [vs_app, List.prod_append, kz (F := fun b => σ^[b + S.mm] (ptE (d.X1 j))) (by
      rw [show (vk ρ (x.2.2.drop (sp S dm).mm)).map ek = ((vk ρ x.2.2).map ek).drop S.mm by simp [vk, sp], p3, List.drop_left' (len_R ..), ← len_vs (ρ := ρ) ka, ca.length_eq, len_vs, ho.ra]; simp only [add_comm])] at q5
    rw [dv_zip _ _ (n := 3 * 2 ^ S.kk) (by rw [← p2, ← p1]; simp [vk]), fn_mapk, e6] at q1
    simp only [q4, q5, q1, q2, q3, vs_cons, vs_nil, List.prod_cons, List.prod_nil, mul_one, ← fn.eq_1, ho.g1.2 j l, mle_dot (vs ρ o.ri) (n := S.pn.w) (by simpa [ho.ri] using li)]
    refine congrArg (· * _) (congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun i m => ?_) (sum_congr rfl fun i m => ?_)) (sum_congr rfl fun i m => ?_))
    · rw [trunc, if_pos (show i < 3 * 2 ^ (sp S dm).kk from mem_range.1 m), mul_comm, fk, v_gk, p1]; rfl
    · rw [e9 i (mem_range.1 m), mul_comm]
    · exact (congrArg _ (e10 i (mem_range.1 m))).trans (mul_comm ..)
  wp wp_dot0 _ with y7, e12; wp wp_prod _ with pa, e13; wp wp_prod _ with pi, e14; wp wp_dot0 _ with y8, e15
  refine (wp_is _ _).mono fun _ u A hA => ?_
  have x1 : ev ρ (a + y3) = mle ((vs ρ o.ra).take S.mh) (folds (vs ρ o.r1) A) := by rw [mle, ← TowerProofs.folds_append, ← vs_take, ← vs_app, ← mle, ← hA, ev_add, e3]; simp [e2, ho.A.2]
  rw [dv_eq _ (Z, Z), e11.1, sum_congr rfl fun j m => e11.2 _ j (mem_range.1 m), ← Fin.sum_univ_eq_sum_range] at e12
  simp only [vs_nil, List.map_nil, List.prod_nil, mul_one, x1, vs_drop] at e5
  simp only [dv_cons, dv_nil, add_zero, e15, e14, e13, e12, e4, e5, ho.fin] at u
  unfold Last
  simp only [S.pn.col_end d.sd d.g d.g2 ci ca, mle_trunc _ (show S.mh ≤ (vs ρ o.ra).length by simpa [ho.ra]), ← u, ← sum_mul]; ring
#print axioms wp_closW
end RecursiveVerifier.NodeText
