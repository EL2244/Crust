import GenericNodeText.InterfaceWeights
import GenericNodeText.LoggedCalls
import RecursiveGate.VerifierCut
import RecursiveVerifier.HashLayerRounds
import RecursiveVerifier.RowsToNode
/-! The fold of a node's text is an accepted run of the fold's verifier. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace GenericNodeText
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep RecursiveGate
open CompiledCircuits hiding ev ev_add Rg
open Leaf (D Dg d4)
open CompiledCircuits.FrameRows (xr v4)
open TowerProofs (mle trunc eqT IP IOP Log)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → NodeText.Cu → Prop} {Ms : Log Wi Cell}
theorem wp_srp {Y : WideChildren.Hl} {Ω : Y.Ok ρ B} (pd : ℕ → FF) : ∀ (l : List E) j t c, Ω.Inv t → (∀ i < l.length, fn ρ l i = pd (j + i)) → Wp ρ B (WideChildren.sr Y false l t c) fun o => Ω.Inv o.2.2.2 ∧ o.1.length = l.length ∧
    WideChildren.Fw Ω t (srp dE ch pd l.length j (ev ρ c)) (vs ρ o.1, ev ρ o.2.1) o.2.2.2
  | [], _, _, _, i, _ => .pure ⟨i, rfl, .ret rfl⟩
  | p :: l, j, t, c, i, h => by
    unfold WideChildren.sr
    wp WideChildren.wp_rd i 6 false with m, hm
    wp wp_mad _ _ _ with u, hu
    wp wp_mad _ _ _ with c', hc
    wp wp_any _ with y, -
    wp wp_srp pd l (j + 1) _ c' (Ω.inv hm.2).1 (fun i u => (h (i + 1) (by simpa)).trans (by rw [Nat.add_right_comm]; rfl)) with o, ⟨o0, o1, o2⟩
    have e : ev ρ (Y.ch m.2) + pd j = ev ρ (p + Y.ch m.2) := by rw [ev_add, add_comm, show ev ρ p = pd j from h 0 (by simp)]
    refine .pure ⟨o0, congrArg (· + 1) o1, .msg hm (fun _ => WideChildren.co_ch) ?_⟩
    rw [e, nx_eq, ← ev_el, ← ev_el, ← ev_add c, ← hu, ← hc]; exact o2.bind (.ret rfl)
theorem dE_all : ∀ (l : List E) i, dE (vk ρ (l.flatMap E.l)) i = fn ρ l i
  | [], _ => iF_zero.trans ev_Z.symm
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => dE_all l i
variable (ρ B Ms) (R : Rg) (i : ℕ)
/-- kh hashes into Ms -/
def Kh (kh : D Tm → List Tm → M (D Tm)) : Prop := ∀ k m, 0 < m.length ∧ m.length ≤ 256 → Wp ρ B (kh k m) fun y => ∃ e, Ms e ∧ dg e = D4 ρ y ∧ ms e.1 = vk ρ m ∧ e.1.1 = D4 ρ k
/-- the layer Y runs on the fold's layout -/
def Fl (Y : WideChildren.Hl) : Prop := ∃ Ω : Y.Ok ρ B, ∀ {α ky t u e m q} {k : Cell → WideChildren.Pg α} {a : α}, Ω.Ini ky t → R.key = D4 ρ ky → Ω.St t m false u → (∀ c, Ω.Co u c → k c = q) → Ω.Kp e u [] q a → ∃ o G, wds o = m ∧ (R.flay i).Ex Ms () (.coin 0 k) 0 R.key o m [] false G a
/-- the child's name, with a run if there is one -/
noncomputable def Kd.nm (x : Kd) : Nm := let n := fun G => (⟨vk ρ x.m, D4 ρ x.h, G, vk ρ x.y.v1.l ++ vk ρ x.fb, vk ρ (x.y.v2.l ++ x.y.vr.flatMap E.l)⟩ : Nm); n (Classical.epsilon fun G => x.y.Ok ρ R Ms (n G))
/-- what the fold reads of a child -/
def Fk (x : Kd) : Prop := let n := x.nm ρ Ms R; (R.st n).l = vk ρ x.y.st.l ∧ x.cl.map (fun c => (ev ρ c.v, c.W ρ (dim R i))) = R.c1 i n ∧ Forall₂ (Cr.Is ρ (dim R i)) x.cr (R.c2 n) ∧
  ∀ c ∈ x.cl, ∀ y ∈ c.sk, ev ρ y.2 = ∏ j ∈ Finset.range 64, (ev ρ y.1 + ptE j) ∧ ev ρ y.2 ≠ 0
variable {ρ B Ms R i} {kh : D Tm → List Tm → M (D Tm)} {H : Tm → WideChildren.Hl} {N : Nd} (hk : Kh ρ B Ms kh)
include hk
theorem Kh.pa (k) {m : List Tm} (l : 0 < m.length ∧ m.length ≤ 256) : Wp ρ B (kh k m) fun y => Pa Ms [] (vk ρ m) (D4 ρ y) := (hk k m l).mono fun _ ⟨_, a, b, c, _⟩ => b ▸ c ▸ .nil a
theorem wp_pads (z : N.zk = (R.s i).zk) (l : 3 * N.dm.pt ≤ 256) : Wp ρ B (if N.zk then pads kh N else pure (ZS N.dm.pt, [])) fun p => p.1.length = N.dm.pt ∧ ∃ q, (∀ j < N.dm.pt, fn ρ p.1 j = dE q j) ∧ R.Pads Ms i q (vk ρ p.2) := by
  unfold Rg.Pads; rw [← z]
  cases N.zk
  · exact .pure ⟨length_replicate, [], fun i m => by simp [fn, g, ZS, m, dE, show iF ⟨0#64, 0#64, 0#64⟩ = 0 from iF_zero], rfl, rfl⟩
  have : 0 < N.dm.pt := by unfold Dm.pt Dm.n1; split <;> omega
  simp only [if_true]; unfold pads
  wp wp_news _ with p, lp
  wp hk.pa _ (by omega) with a, ha
  wp wp_vars _ _ with t, lt
  wp wp_news _ with y, ly
  wp hk.pa _ (by omega) with d, hd
  wp wp_mr 4 fun q _ => wp_is _ _ with u, ⟨-, hu⟩
  have lt : (vk ρ t).length = 15 := by simpa [vk, hint] using lt
  have e : ∀ j < 15, (vk ρ (t ++ d.l)).getD j 0 = (gk t j).v ρ := fun j b => by rw [v_gk, vk, map_append, getD_append _ _ _ _ (by rwa [← lt] at b)]; rfl
  refine .pure ⟨len_R .., vk ρ p, fun i m => by rw [fn_els, trunc, if_pos m], by rw [vk, map_append, length_append]; exact congrArg (· + 4) lt, vk ρ y, ?_, ?_⟩
  · convert hd using 1
    have : ∀ j, (vk ρ (t ++ d.l)).getD (15 + j) 0 = (vk ρ d.l).getD j 0 := fun j => by rw [show vk ρ (t ++ d.l) = vk ρ t ++ vk ρ d.l from map_append, getD_append_right _ _ _ _ (lt.le.trans (by omega)), lt, Nat.add_sub_cancel_left]
    simp only [w4, TowerProofs.Rows.D.of]; rw [this 1, this 2, this 3, this 0]; rfl
  convert ha using 1
  have : ∀ q < 4, (range 8).foldl (fun u j => u ^^^ kmul ((vk ρ (t ++ d.l)).getD (q + j) 0) ((vk ρ y).getD (4 + j) 0)) ((vk ρ y).getD q 0 ^^^ (vk ρ (t ++ d.l)).getD (11 + q) 0) = (gk a.l q).v ρ := fun q c => by
    have z := hu () q c; simp only [dv_R, ev_k, v_xr, TowerProofs.HiddenFolds.ek_xor] at z
    refine TowerProofs.HiddenFolds.ek_inj ?_
    rw [ek_fold, ← NodeText.R, R_cg (h := fun i => ek ((gk t (q + i)).v ρ) * ek ((gk y (4 + i)).v ρ)) fun i b => by rw [e _ (by omega), ← v_gk], sum_R, z, TowerProofs.HiddenFolds.ek_xor, e _ (by omega), ← v_gk]
    linear_combination (ek ((gk y q).v ρ) + ek ((gk t (11 + q)).v ρ)) * f2
  simp only [TowerProofs.Rows.D.of]; rw [this _ (by omega), this _ (by omega), this _ (by omega), this _ (by omega)]; rfl
theorem wp_fold (hH : ∀ t, Fl ρ B Ms R i (H t)) (d : N.dm = dim R i) (z : N.zk = (R.s i).zk) (l : 3 * N.dm.pt ≤ 256 ∧ 6 ≤ R.nb i) {ks : List Kd} (ne : ks ≠ []) (ky : R.key = D4 ρ (v4 2)) (h : ∀ x ∈ ks, Fk ρ Ms R i x) :
    Wp ρ B (fold kh H N ks) fun _ => R.Fold Ms i (ks.map (Kd.nm ρ Ms R)) (vk ρ (hdr N.dm 0)) := by
  have np : N.dm.pt = R.np i := by rw [d]; rfl
  have n1 : N.dm.n1 = R.n1 i := by rw [d]; rfl
  have e1 : (ks.flatMap Kd.cl).map (fun c => (ev ρ c.v, c.W ρ (dim R i))) = (ks.map (Kd.nm ρ Ms R)).flatMap (R.c1 i) := by rw [map_flatMap, flatMap_map]; exact flatMap_congr fun x m => (h x m).2.1
  have e2 : Forall₂ (Cr.Is ρ (dim R i)) (ks.flatMap Kd.cr) ((ks.map (Kd.nm ρ Ms R)).flatMap R.c2) := flat2 (forall₂_map_right_iff.2 (forall₂_map_right_iff.2 (forall₂_same.2 fun x m => (h x m).2.2.1)))
  have k0 : 2 ≤ (ks.flatMap Kd.cl).length := by
    obtain _ | ⟨x, _⟩ := ks; exact absurd rfl ne
    have := congrArg length (h x (.head _)).2.1; simp [Rg.c1] at this ⊢; omega
  unfold fold Rg.Fold Rg.cl; simp only [← map_flatMap]; rw [← e1]; generalize (ks.map (Kd.nm ρ Ms R)).flatMap R.c2 = L at e2
  have n2 := e2.length_eq
  obtain ⟨Ω, fin⟩ := hH (xr (c64 N.tw) (sc 4096 (xr (FrameRows.v 1) (sc 1048576 (FrameRows.v 0)))))
  wp Ω.start _ with t0, ⟨i0, i1⟩
  wp wp_pads hk z l.1 with p, ⟨p1, q, p2, p3⟩
  wp Ω.ab i0 _ _ with t, st
  wp wp_pows _ (by rw [length_append, length_map]; omega) with mu, ⟨-, m2⟩
  wp wp_dot0 _ with c, hc
  wp wp_srp (dE q) p.1 0 t c (Ω.inv st).1 (fun j u => (p2 j (p1 ▸ u)).trans (by rw [Nat.zero_add])) with o, ⟨o0, o1, o2⟩
  wp wp_eqT _ (by omega) with e64, ⟨-, h64⟩
  wp wp_eqT _ (by omega) with e32, ⟨-, h32⟩
  wp wp_eqT _ (by omega) with b64, ⟨-, hb⟩
  rw [p1] at o1 o2; simp only [length_append, length_map] at m2 ⊢
  wp wp_mp ks fun y m => (wp_any _).bind fun _ _ => (wp_mp _ fun c n => wp_wt (length_take_of_le (by rw [o1, np, n1]; exact R.n1_le i)) (by rw [d]; exact Nat.add_le_add_right l.2 2) h64 h32 hb ((h y m).2.2.2 c n)).bind fun a b => (wp_any _).bind fun _ _ => .pure (Φ := Forall₂ _ y.cl) b with u, hu
  wp wp_dot0 _ with a, ha
  wp wp_fl (fun l b => ev ρ b * ((vs ρ l).map (1 + ·)).prod = ev ρ a * ((vs ρ (o.1.drop N.dm.n1)).map (1 + ·)).prod) (fun x l b i => (wp_mad ..).mono fun y u => by rw [u, ← i, vs_cons, map_cons, prod_cons]; ring) _ _ rfl with a', ha'
  replace ha' : ev ρ a' = ev ρ a * eqT ((vs ρ o.1).drop (R.n1 i)) 0 := by rw [← mul_one (ev ρ a'), show ev ρ a' * 1 = _ from ha', eqT_zero, vs_drop, n1]
  replace hu := flat2 (f := Kd.cl) hu; generalize ks.flatMap Kd.cl = A at *
  wp Wp.ite (Φ := fun z : E × List E => z.2.length = N.dm.q.toNat ∧ ev ρ z.1 = RecursiveGate.sw (ev ρ ((H _).ch t)) ((vs ρ o.1).take (RegionReader.n2 R.rd)) A.length L * eqT ((vs ρ o.1).drop (RegionReader.n2 R.rd)) 0 * fn ρ z.2 0 + ev ρ o.2.1)
    (fun g => (wp_fold2 ..).mono fun z ⟨y, z1, z2, z3⟩ => ⟨by rw [z1, g]; rfl, by
      rw [z3, z1, d, length_map, show length _ = _ from n2, ← cut_n2 (i := i)]; refine congrArg (· * _ * _ + _) (Finset.sum_congr rfl fun j m => ?_); replace m := Finset.mem_range.1 m
      rw [fn_drop, m2 _ (by omega), getD_eq_getElem _ _ (by rw [length_map]; exact n2 ▸ m), getD_eq_getElem _ _ m, getElem_map]; exact congrArg _ ((e2.get (by omega) m).2 _ (by rw [len_vs, ← d]; exact z2))⟩)
    fun g => (wp_need _).bind fun _ w => .pure ⟨by rw [Bool.eq_false_iff.2 g]; rfl, by simp [fn, NodeText.g]⟩ with z, ⟨z1, z2⟩
  wp wp_any _ with y, -
  wp wp_is _ _ with -, hy
  wp wp_need _ with -, di
  refine (wp_eqs (by simp [hdr, Dm.n, length_flatMap, E.l, map_const', o1, z1, (of_decide_eq_true di).ne']; omega)).mono fun _ he => ?_
  have ow : ∀ j, dE ((vk ρ (hdr N.dm 0)).drop 10) j = fn ρ (o.1 ++ y :: z.2) j := fun j => by rw [vk, ← map_drop, ← vk, he, dE_all]
  obtain ⟨x, G, ez, ex⟩ := fin (k := fun c => (match ch c with | none => IP.rej | some μ => (srp dE ch (dE q) N.dm.pt 0 (∑ j ∈ Finset.range (A.length + L.length), μ ^ j * ((A.map (fun c : Cl => (ev ρ c.v, c.W ρ (dim R i))) ++ L).getD j 0).1)).bind fun o => .ret (μ, o)).andThen .ret) i1 ky st
    (fun c g => by
      simp only [WideChildren.co_ch g]
      rw [bind_at, Finset.sum_congr rfl (g := fun j => fn ρ (A.map (·.v) ++ (ks.flatMap Kd.cr).map (·.v)) j * fn ρ mu j) fun j m => ?_, ← dv_zip _ _ ((min_le_left ..).trans (by simp [n2])), ← hc]; rfl
      rw [m2 j (by have := Finset.mem_range.1 m; omega), mul_comm, fn_vs, ← getD_map _ _ Prod.fst, vs_app, map_append, show L.map Prod.fst = vs ρ _ from (forall₂_eq_eq_eq ▸ forall₂_map_left_iff.2 (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (e2.imp fun _ _ => And.left))) : _ = _).symm, show vs ρ (A.map (·.v)) = _ from map_map, map_map]; rfl)
    (o2 _ _ _ (fun o => .ret (ev ρ ((H _).ch t), o)) _ (Ω.ret o0))
  refine ⟨q, _, x, G, _, p3, ez.trans ?_, by rw [← np, ez]; exact .send ex, ?_, ?_⟩
  · rw [vk, map_append, map_append, Rg.bind, map_flatMap, map_flatMap, flatMap_map, flatMap_map]
    refine congrArg₂ _ (congrArg₂ _ (flatMap_congr fun x m => ?_) rfl) rfl
    rw [map_append, map_append, map_cons, v_xr, v_sc, v_gk, v_gk, (h x m).1]; rfl
  · rw [← np, ← o1]; exact (vs_eq _).trans (R_cg (h := dE _) fun j l => by rw [ow, fn_app, if_pos l])
  rw [← np, ow, ow, fn_app, fn_app, if_neg (by omega), if_neg (by omega), o1, Nat.sub_self, Nat.add_sub_cancel_left]
  rw [dv_cons, dv_nil, add_zero, z2, ha', ha, dv_zip _ _ ((min_le_left ..).trans hu.length_eq.ge), Finset.sum_congr rfl (g := fun j => ev ρ ((H _).ch t) ^ (0 + j) * mle ((vs ρ o.1).take (R.n1 i)) ((A.map fun c : Cl => (ev ρ c.v, c.W ρ (dim R i))).getD j 0).2) fun j m => ?_] at hy
  · rw [RecursiveGate.sw, length_map]; exact (CharTwo.add_cancel_right ..).symm.trans (congrArg (· + _) (hy.trans (add_comm ..)).symm)
  replace m := Finset.mem_range.1 m
  rw [m2 j (by omega), mul_comm, Nat.zero_add, getD_eq_getElem _ _ (by rwa [length_map]), getElem_map, fn, g, getD_eq_getElem _ _ (hu.length_eq ▸ m), ← d, ← n1, ← vs_take]; exact congrArg _ (hu.get m _)
#print axioms wp_fold
end GenericNodeText
