import Unseeded.UnpinnedVerifier
import Unseeded.WeightUnpinned
import UnpinnedLevels.UnpinnedShapeNumbers
import WideChildText.WideVerifierRun
/-! The text follows Pn.opu; the row rounds of a narrow shape (first half of wp_opening). -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs (IOP IP mle trunc)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE σ xw)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {H : Hl} {Ω : H.Ok ρ B} {dm q gf : ℕ}
theorem wp_srG (z : 0 < gf ∧ gf < 64) : ∀ n t c, Ω.Inv t → Wp ρ B (srG H gf n t c) fun o => Ω.Inv o.2.2.2 ∧ o.1.length = n ∧ (o.2.2.1.filter (!·.1)).length = 2 * n ∧ ∀ C l, C = ev ρ c → ∃ l', Fw Ω t (RecursiveVerifier.sr dE (chF gf) n C l) (vs ρ o.1, ev ρ o.2.1, l') o.2.2.2
  | 0, _, _, i => .pure ⟨i, rfl, rfl, fun _ l e => ⟨l, .ret (by rw [e]; rfl)⟩⟩
  | n + 1, t, c, i => by
    rw [srG]; wp wp_rd i _ _ with m, hm; wp wp_bits _ z.2.le with -, ⟨-, hb⟩; wp wp_mad .. with u, hu; wp wp_mad .. with c', hc; wp wp_srG z n _ _ (Ω.inv hm.2).1 with o, ⟨o1, o2, o3, o4⟩
    refine .pure ⟨o1, congrArg (· + 1) o2, by simp [o3]; omega, fun C l e => ?_⟩
    have x : ∀ y, Ω.Co m.2 y → chF gf y = some (ev ρ (el (H.st m.2).l 1)) := fun y h => by have := Ω.st h; rw [chF, min_eq_right z.1]; exact congrArg (some <| iF ·) (T.ext (congrArg (·.b) this) (congrArg (·.c) this) (congrArg (·.d) this))
    generalize el (H.st m.2).l 1 = r at *
    obtain ⟨l', p⟩ := o4 (nx C (dE ((vk ρ m.1).take 6) 0) (dE ((vk ρ m.1).take 6) 1) (ev ρ r)) (pl l (ev ρ r)) (by simp [hc, hu, nx_eq, e, el0, el3, dE, getElem?_take])
    exact ⟨l', fun _ _ _ _ _ y => Ω.coin hm.2 (.send (.send .coin)) (fun a g => by simp only [x a g]) (p.bind (f := fun o => .ret (ev ρ r :: o.1, o.2)) (.ret rfl) _ _ _ _ _ y)⟩
theorem wp_srF (z : gf < 64) (pd n t c) (i : Ω.Inv t) : Wp ρ B (srF H gf pd n t c) fun o => Ω.Inv o.2.2.2 ∧ o.1.length = n ∧ (o.2.2.1.filter (!·.1)).length = 2 * n ∧
    ∀ C l, C = ev ρ c → ∃ l', (pd → gf = 0 → l' = padv ρ o.2.2.1 l) ∧ Fw Ω t (RecursiveVerifier.sr dE (chF gf) n C l) (vs ρ o.1, ev ρ o.2.1, l') o.2.2.2 :=
  .ite (fun e => (wp_sr _ _ _ _ i).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun C l a => (h.2.2.2 C l a).imp fun _ b => ⟨fun p _ => b.1 p, e ▸ b.2⟩⟩)
    fun e => (wp_srG ⟨by omega, z⟩ _ _ _ i).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun C l a => (h.2.2.2 C l a).imp fun _ b => ⟨fun _ p => (e p).elim, b⟩⟩
theorem wp_rowsU {S L r} (h : FitU S ∧ S.gf < 64 ∧ (S.zk → S.gf = 0)) (mb) {m t c} (i : Ω.Inv t) : Wp ρ B (rowsU H S.gf (sp S dm) m t c) fun o => (Ω.Inv o.2.2 ∧ RowOk ρ S o.1) ∧
    (∀ x, x.length = (sp S dm).w0 → Wp ρ B (colU (sp S dm) o.2.1 x) fun y => ev ρ y = (S.builtIop mb).col (((vk ρ m).drop 4).take (sp S dm).nk) (vs ρ o.1.rr) (ev ρ o.1.l3) (vk ρ x)) ∧
    ∀ l, ∃ a l', (S.zk → l' = padv ρ o.1.P l) ∧ Fw Ω t ((RecursiveVerifier.sr dE (chF S.gf) S.k0 (ev ρ c) l).bind fun o => ((Shw.bU ⟨S, L, r⟩ mb).z3 o.2.1).bind fun y => .ret (o, y)) ((vs ρ o.1.rr, a, l'), ev ρ o.1.l3, ev ρ o.1.c) o.2.2 := by
  obtain ⟨⟨f1, f2, f3, f4, -, f14⟩, g1, g2⟩ := h
  unfold rowsU colU
  generalize he : ((vk ρ m).drop 4).take (sp S dm).nk = em
  wp wp_srF g1 _ _ _ _ i with rr, ⟨r1, r2, r3, r4⟩
  wp wp_eqT _ (show 0 < S.R by omega) with c0, ⟨lc, hc0⟩
  wp wp_zr r1 _ with q, ⟨q1, q2⟩
  generalize hl : (if (sp S dm).zk then (H.ch q.2) else O) = l3
  replace hl : (if S.zk then (H.ch q.2) else O) = l3 := hl
  dsimp only [sp] at r2 r3 lc hc0 ⊢
  rw [r2, f1, Nat.min_eq_left (show S.R ≤ 2 ^ 6 from f3)] at lc
  wp wp_mad .. with c1, h1
  wp wp_mad .. with c2, h2
  wp wp_mr (Q := fun i y => ev ρ y = ∑ a ∈ Finset.range S.R, TowerProofs.eqT (vs ρ rr.1) a * ek (em.getD (a + i) 0) + ∑ j ∈ Finset.range 3, ev ρ l3 * yF ^ j * ek (em.getD (S.R + j + i) 0)) _ (fun i l => (wp_dot0 _).mono fun y p => by
    have zk : S.zk = true := by by_contra z; have := f14 (by simpa using z); omega
    have v : ∀ a < S.R + 3, fn ρ ((m.drop (4 + i)).map k) a = ek (em.getD (a + i) 0) := fun a u => by
      rw [map_drop, fn_drop, fn_mapk, fk, v_gk, ← he]; simp only [getD, getElem?_take, getElem?_drop, Sp.nk, sp, zk, if_true]; rw [if_pos (by omega), show 4 + (a + i) = 4 + i + a by omega]
    rw [p, dv_zip _ _ (n := S.R + 3) (by simp [lc]), Finset.sum_range_add]
    refine congrArg₂ _ (Finset.sum_congr rfl fun a u => ?_) (Finset.sum_congr rfl fun a u => ?_) <;> have u := Finset.mem_range.1 u <;> rw [v _ (by omega), fn_app, lc]
    · rw [if_pos u, hc0, trunc, if_pos u]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left, show fn ρ [l3, l3.y, l3.y.y] a = ev ρ l3 * yF ^ a by interval_cases a <;> simp [fn, g] <;> ring]) with us, ⟨u1, u2⟩
  have w2 : Fw Ω rr.2.2.2 ((Shw.bU ⟨S, L, r⟩ mb).z3 (ev ρ rr.2.1)) (ev ρ l3, ev ρ c2) q.2 := by
    unfold NarrowIop.z3; dsimp only; rw [h2, h1]; split
    · rw [if_pos ‹_›] at q2 hl; subst hl; rw [g2 ‹_›]; exact .msg q2 (fun _ => co_ch) (.ret (Prod.ext rfl (by simp only [el0, el3]; ring)))
    · rw [if_neg ‹_›] at q2 hl; subst q2 hl; exact .ret (by simp [show ∀ i, el [] i = Z from fun _ => rfl])
  refine .pure ?_; dsimp only [NarrowIop.col]; refine ⟨⟨q1, r2, hc0, r3⟩, fun c lc' => (wp_dot0 _).mono fun y hy => ?_, fun l => ?_⟩; swap
  · obtain ⟨_, p, w1⟩ := r4 _ l rfl; exact ⟨_, _, fun z => p rfl (g2 z), w1.bind (w2.bind (.ret rfl))⟩
  have d0 : S.dc em (vk ρ c) 0 = ∑ i ∈ Finset.range 3, yF ^ i * S.un em (vk ρ c) (S.R + i) := by
    rw [Shp.dc, if_pos rfl]; split; rfl
    have := f14 (Bool.eq_false_iff.2 ‹_›); simp only [Sp.w0, *, if_false, Bool.false_eq_true] at lc'
    exact (Finset.sum_eq_zero fun i _ => by rw [Shp.un, this, getD_eq_default _ _ (by simp [vk]; omega)]; simp [TowerProofs.HiddenFolds.ek_0]).symm
  have := col_eq (vs ρ rr.1) (R := S.R) (by simpa [vs, r2, f1] using f3) S.ns (ev ρ l3) yF (fun i => ek (em.getD i 0)) fun i => ek ((vk ρ c).getD i 0)
  rw [d0, show (fun a => S.dc em (vk ρ c) (a + 1)) = trunc S.R (S.un em (vk ρ c)) from rfl]; unfold Shp.un; rw [this, hy, zip_append (by simp [u1, lc]), dv_app, dv_zip _ _ (n := S.ns + S.R) (by simp), Finset.sum_range_add]
  refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun a u => ?_) (Finset.sum_congr rfl fun a u => ?_)) (by rw [zip_cons_cons, dv_cons, ev_def (el _ _)]; simp [el, v_gk, Finset.sum_range_succ, Nat.add_assoc]; left; ring) <;> have u := Finset.mem_range.1 u <;>
    rw [fn_R, trunc, if_pos (by omega), fn_app, u1, ev_k, v_gk]
  · rw [if_pos u, ← u2 Z a u]; rfl
  · rw [if_neg (by omega), Nat.add_sub_cancel_left, hc0, trunc, if_pos u]
theorem wp_cloU (o a) : Wp ρ B (cloU o a) fun _ => ∃ kq, Kap kq (vs ρ o.rp) ∧ ev ρ o.c = mle (vs ρ o.ra) (fn ρ o.fin) * (ev ρ a + lv ρ o.lw kq (vs ρ o.rp) 0) :=
  (wp_kap' _).bind fun _ k => (wp_lvW ..).bind fun _ b => (wp_mle ..).bind fun _ y => (wp_is ..).mono fun _ e => ⟨_, k, by rw [← e, dv_cons, dv_nil, add_zero, ev_add, y, b, ev_Z]⟩
variable (Ω q) in
/-- sizes, and the layer has the trees of the levels -/
def Lvu : List Ln → Ln → ℕ → ℕ → Prop
  | [], n, l, W => Ω.Lv l n.d n.t W ∧ 0 < n.t ∧ n.k = q
  | U :: r, n, l, W => Ω.Lv l n.d n.t W ∧ n.m = U.R + U.m ∧ Lvu r U (l + 1) (3 * 2 ^ U.R)
attribute [local irreducible] RecursiveVerifier.sr in
theorem wp_opU {Q} [Fintype Q] {P : Pn KK FF Q (List K) Cell (List K)} (g : P.dE = dE ∧ P.ch = chF gf ∧ P.pK = ptE) (g6 : gf < 64) (ls) : ∀ (n : Ln) l W f root t c z de (V : List K → FF), Lvu Ω q ls n l W → Ω.Inv t → Ω.Rt z (D4 ρ root) →
    (∀ x, x.length = W → Wp ρ B (f x) fun y => ev ρ y = V (vk ρ x)) → Wp ρ B (opU H q gf (ls.map lq) (lq n) l W f root t c) fun o => Ω.Inv o.2 ∧ o.1.rp.length = n.m ∧ ∃ y, ∀ rs A kq a, length rs = l → Kap kq (vs ρ o.1.rp) →
      (∀ u, u + a * (vs ρ o.1.rp).prod = mle (vs ρ o.1.rp) A + lv ρ o.1.lw kq (vs ρ o.1.rp) a → ev ρ o.1.c = mle (vs ρ o.1.ra) (fn ρ o.1.fin) * u) → Ω.Kp o.2 t (rs ++ [z]) (P.opu RecursiveVerifier.ch (ls.map (·.lw dE)) (n.lw de) l V A (ev ρ c)) y := by
  induction' ls with U ls ih <;> intro n l W f root t c z de V lv i rt hf <;> simp only [map_cons, map_nil, opU, Pn.opu, g.1, g.2.1, g.2.2] <;>
    have op := fun t (i : Ω.Lst t) => Ω.opn (gr := n.g) lv.1 i (Q := fun X c y => ev ρ y.1 = V c ∧ vs ρ y.2 = R n.m (σ^[·] (ptE X))) rt (fun c p X lc hp => (hf c lc).bind fun y hy => .pure (a := (y, p.map k)) (by dsimp only; exact ⟨hy, (vs_k p).trans hp⟩))
  · wp wp_rd i _ _ with h, hh; wp op _ (Ω.inv hh.2).2 with A, ⟨Xf, X, cs, a1, a2, a3, a4⟩; wp wp_pows _ lv.2.1 with gm, ⟨lg, hg⟩; wp wp_dot .. with c', hc; wp wp_sr _ _ _ _ (Ω.inv hh.2).1 with r, ⟨r1, r2, -, r4⟩
    have pt := pt_of (P := A.1.map (·.2)) (n := n.t) (m := n.m) (x := fun j => ptE (X j)) ⟨by simp [a3], lg⟩ hg fun j l => (gmGetD ..).trans (a4 _ j l).2
    obtain ⟨_, -, w⟩ := r4 _ [] (hc.trans (congrArg _ (dv_pow (Z, []) a3 hg fun j l => (a4 _ j l).1))).symm
    refine .pure ⟨r1, r2, ([], vk ρ h.1), fun rs T kq a e k L => ask (f := .ret) (lv.2.2 ▸ hh) a1 (f' := .ret) rfl (reads (z := z) (by simp [← e]) _ _ (cs ·) _ (fun j => (a2 j).1 ▸ (a2 j).2) (w _ _ _ _ _ ?_))⟩
    have lr := (len_vs (ρ := ρ) _).trans r2
    rw [if_pos]; exact Ω.ret r1
    simp only [show ∀ j : Fin n.t, (ps n.t n.d Xf j : ℕ) = X j from fun j => (a2 j).1, lv.2.2, ← fn_els]; refine L _ ?_
    dsimp only at k ⊢; rw [mle_a, ← pt _ _ k lr, NodeText.lv, NodeText.lv, take_of_length_le lr.le]; ring
  wp wp_need _ with -, m0; replace m0 : 0 < n.m := of_decide_eq_true m0
  wp wp_rc i _ with rt1, ⟨-, t1, z1, t2, t3⟩; wp wp_iter (F := σ) (fun _ => wp_mad ..) .. with p, hp; wp wp_rd t1.1 _ _ with v, hv; wp op _ (Ω.inv hv.2).2 with A, ⟨Xf, X, cs, a1, a2, a3, a4⟩
  wp wp_pows _ (Nat.succ_pos _) with gm, ⟨lg, hg⟩; wp wp_dot .. with c', hc; wp wp_srF g6 _ _ _ _ (Ω.inv hv.2).1 with r, ⟨r1, r2, -, r4⟩; wp wp_eqT _ (Nat.two_pow_pos _) with e, ⟨-, he⟩
  have lr : (vs ρ r.1).length = U.R := (len_vs _).trans r2
  wp ih U _ _ _ _ _ _ z1 dE (fun s => mle (vs ρ r.1) (dE s)) lv.2.2 r1 t2 (fun x _ => (wp_dot0 _).mono fun y u => by
    rw [u, dv_zip _ _ (n := 2 ^ U.R) (by simp [els, lq]), he, fn_els, TowerProofs.mle_eq, TowerProofs.ip, lr]; exact Finset.sum_congr rfl fun i m => congrArg₂ _ (if_pos (Finset.mem_range.1 m)) (if_pos (Finset.mem_range.1 m))) with o, ⟨o0, o2, y, o4⟩
  have lp : (r.1 ++ o.1.rp).length = n.m := by rw [length_append, r2, o2, lv.2.1]; rfl
  have pt := pt_of (P := p :: A.1.map (·.2)) (n := n.t + 1) (m := n.m) (x := fun j => j.casesOn (ev ρ (H.ch rt1.2)) fun j => ptE (X j)) ⟨by simp [a3, lq], lg⟩ hg (by
    rintro (_ | j) l; exacts [hp.trans (by rw [show (lq n).m - 1 + 1 = n.m from Nat.sub_add_cancel m0]; rfl), (gmGetD ..).trans (a4 _ j (Nat.lt_of_succ_lt_succ l)).2])
  obtain ⟨_, -, w⟩ := r4 (ev ρ c + ev ρ A.2 * dE (vk ρ v.1) 0 + ∑ j : Fin n.t, ev ρ A.2 ^ (j.1 + 2) * V (cs j)) [] (by
    rw [hc, show el v.1 0 :: A.1.map (·.1) = ((el v.1 0, []) :: A.1).map (·.1) from rfl, dv_pow (Z, []) (v := fun j => j.casesOn (dE (vk ρ v.1) 0) fun j => V (cs j)) (congrArg (· + 1) a3) hg (by
      rintro (_ | j) l; exacts [el0 _, (a4 _ j (Nat.lt_of_succ_lt_succ l)).1]), Fin.sum_univ_succ, add_assoc]; simp; rfl)
  refine .pure ⟨o0, lp, (vs ρ r.1 :: y.1, y.2), fun rs T kq a e k L => ?_⟩
  have t4 := fun β k κ b => (t3 _ _ 0 RecursiveVerifier.ch _ β (fun _ => k) (fun _ => κ) o.2 (rs ++ [z]) (vs ρ r.1 :: y.1, y.2) (fun _ => co_ch) b).2
  refine t4 _ _ _ ?_
  refine ask hv a1 (f' := .ret) rfl ?_; refine reads (z := z) (by simp [← e]) _ _ (cs ·) _ (fun j => (a2 j).1 ▸ (a2 j).2) (w _ _ _ _ _ (Ω.map (fun k : List _ × List K => (vs ρ r.1 :: k.1, k.2)) ?_))
  rw [NodeText.lv] at L; dsimp only [lq] at k L pt ⊢; rw [vs_app r.1] at k L; rw [drop_left' lr, take_left' lr] at L
  replace pt := pt kq _ k (by rw [← vs_app, len_vs, lp]); generalize (List.sum _ : FF) = y at L pt
  refine o4 _ _ (kq.drop U.R) ((a + y) * (vs ρ r.1).prod) (by simp [e]) (by have := forall₂_drop U.R k; rwa [drop_left' lr] at this) fun V u => L V ?_
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, zero_add, pow_one, show ∀ j : Fin n.t, (ps n.t n.d Xf j : ℕ) = X j from fun j => (a2 j).1, lr, add_assoc, TowerProofs.OracleLayers.mle_app, mle_a, prod_append, Nat.reduceAdd] at pt u ⊢
  exact (by linear_combination u - pt)
#print axioms wp_opU
end RecursiveVerifier.NodeText.WideChildren
