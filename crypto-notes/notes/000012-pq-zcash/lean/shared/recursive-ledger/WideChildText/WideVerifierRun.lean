import WideChildText.WideFrontText
import WideChildText.PlainTextEnd
/-! Over any hash layer: the text of the wide verifier, with true claims, is an accepted run of Shw.VL. wp_pin is the second half of wp_opening. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs (IOP IP mle trunc)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE σ xw)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {H : Hl} {Ω : H.Ok ρ B} {S : Shp} {dm : ℕ}
def lq (n : Ln) : Lq := ⟨n.R, n.d, n.t, n.g, n.m⟩
variable (ρ) in
/-- the points Q give the table F at any point of m coins -/
def Pt (Q : List (List E × E)) (m : ℕ) (F : ℕ → FF) : Prop := ∀ kq rp, Kap kq rp → rp.length = m → (Q.map fun q => (zipWith (· + ·) (vs ρ q.1) kq).prod * ev ρ q.2).sum * rp.prod = mle rp F
theorem pt_of {P : List (List E)} {p : List E} {n m γ} {x : ℕ → FF} (l : P.length = n ∧ p.length = n + 1) (hp : ∀ i ≤ n, fn ρ p i = γ ^ i) (h : ∀ j < n, vs ρ (P.getD j []) = R m (σ^[·] (x j))) :
    Pt ρ (P.zip p.tail) m fun i => ∑ j : Fin n, γ ^ (j.1 + 1) * xw (x j) i := fun kq rp c e => by
  rw [← R_get (P.zip p.tail) ([], Z), map_R, sum_R, show (P.zip p.tail).length = n by simp [l], Finset.sum_range, Finset.sum_mul, mle_s]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (P.zip p.tail).getD j ([], Z) = (P.getD j [], g p (j + 1)) by simp [g, l], h _ j.2, ← hp _ j.2, mle_xw c, ← kp_zip _ _ (by simp [c.length_eq, e]), kp_cg fun b u => (get_R ..).trans (if_pos (e ▸ c.length_eq ▸ u)), fn]; ring
theorem vs_k (p) : vs ρ (p.map k) = (vk ρ p).map ek := by simp [vs, vk]
theorem gmGetD (A : List (E × List E)) (j) : vs ρ ((A.map (·.2)).getD j []) = vs ρ (A.getD j (Z, [])).2 := congrArg _ (getD_map A (Z, []) _)
variable (h : FitP S)
include h
theorem wp_pin {n : Ln} {l W t c z root f} {V : List K → FF} (lv : Ω.Lv l n.d n.t W ∧ Ω.Lv (l + 1) S.d1 S.t1 (3 * 2 ^ S.kk)) (f10 : 0 < n.t) (q1 : Ω.Inv t) (rt : Ω.Rt z (D4 ρ root)) (hf : ∀ x, x.length = W → Wp ρ B (f x) fun y => ev ρ y = V (vk ρ x)) :
    Wp ρ B (pin H (sp S dm) l (lq n) W root f t c) fun o => Ω.Inv o.2.2 ∧ ∃ d F, PinOk ρ S o.1 d ∧ Pt ρ o.2.1 n.m F ∧ ∀ rs (A : ℕ → FF), length rs = l → Last ρ S o.1 d (fun i => A i + F i) → Ω.Kp o.2.2 t (rs ++ [z]) (.commit 0 <|
      (IP.chal S.pn.seed fun s => .send (S.pn.k + S.r + 1) fun g => .ret (s, g)).andThen fun s => RecursiveVerifier.ask (qc n.g n.t n.d) (ps n.t n.d) l fun w cs =>
        S.pn.gad (l + 1) s.1 s.2 (fun i => A i + ∑ j : Fin n.t, w.2 ^ (j.1 + 1) * xw (S.pn.pK (ps _ _ w.1 j)) i) (ev ρ c + ∑ j : Fin n.t, w.2 ^ (j.1 + 1) * V (cs j))) () := by
  have f11 := h.2.2.2.2.1
  unfold pin; dsimp only [sp, lq]
  wp wp_rc q1 _ with rt1, ⟨-, t1, z1, t2, t3⟩; wp Ω.sq t1.2 _ true with sd, hsd; wp wp_rd t1.1 _ _ with gg, hg
  wp Ω.opn lv.1 (Ω.inv hg.2).2 (Q := fun X c y => ev ρ y.1 = V c ∧ vs ρ y.2 = R n.m (σ^[·] (ptE X))) rt (fun c p X lc hp => (hf c lc).bind fun y hy => .pure (by dsimp only; exact ⟨hy, (vs_k p).trans hp⟩)) with A, ⟨Xf, X, cs, a1, a2, a3, a4⟩
  wp wp_pows _ f10 with g0, ⟨lg0, hg0⟩
  wp wp_dot .. with c3, h3
  wp wp_sr _ _ _ _ (Ω.inv hg.2).1 with ra1, ⟨s1, s2, -, s4⟩
  wp wp_eqT _ (Nat.two_pow_pos _) with e1, ⟨le1, he1⟩
  wp wp_sr _ _ _ _ s1 with rb, ⟨b1, b2, -, b4⟩
  wp wp_rd b1 _ _ with hh, hh1
  wp wp_any _ with iv, -
  wp wp_is .. with -, hiv
  wp wp_iter (F := σ) (fun _ => wp_mad ..) .. with ze, hze
  wp wp_rd (Ω.inv hh1.2).1 _ _ with gt, hgt
  wp wp_need _ with -, nd
  replace nd : 2 ≤ S.mq ∧ S.H + 2 ≤ 2 ^ S.mq := of_decide_eq_true nd
  rw [show S.mq - 1 + 1 = S.mq by omega] at hze
  wp wp_tens (fun _ => True) (fun a b _ _ => (wp_mul a b).mono fun _ e => ⟨trivial, e⟩) (fun _ _ => trivial) hze with tb, htb
  wp htb _ with ta, hta
  wp htb _ with tc, htc
  wp wp_prod _ with pu, hpu
  wp wp_is .. with -, hck
  wp wp_mp (Q := fun y q => ev ρ q * (1 + ev ρ y) = 1) _ (fun y _ => (wp_div ..).mono fun q p => by simpa [add_comm] using p) with io, hio
  have uv := uv_eq (io := vs ρ io) (rb := vs ρ rb.1) (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 hio.flip))
  have gd : good (ev ρ (H.ch hh.2)) := good_of fun z => by simp [show (H.ch hh.2).c.v ρ = 0#64 from z, TowerProofs.HiddenFolds.ek_0] at hiv
  have dr : (vs ρ ra1.1 ++ vs ρ rb.1).drop S.kk = vs ρ rb.1 := drop_left' (by simp [vs, s2])
  wp Ω.opn lv.2 (Ω.inv hgt.2).2
    (Q := fun X c y => ev ρ y.1 = yF * oF (S.pn.es (vs ρ ra1.1 ++ vs ρ rb.1) (ev ρ (H.ch hh.2)) (ptK X) c) ∧ vk ρ y.2.1 = c ∧ c.length = 3 * 2 ^ S.kk ∧ (vk ρ y.2.2).map ek = R (S.mm + S.mq) (σ^[·] (ptE X))) t2 (fun c p X lc' hp =>
      (wp_dot0 _).bind fun v hv => (wp_prod _).bind fun u hu => (wp_any _).bind fun y _ => (wp_is ..).bind fun _ hy => (wp_mulk ..).bind fun y1 k1 => (wp_mulk ..).bind fun y2 k2 => .pure ⟨by
        have pp : ∀ i < S.mm + S.mq, ek ((gk p i).v ρ) = σ^[i] (ptE X) := fun i l => by rw [v_gk, ← getD_map (f := ek), hp, get_R, if_pos l]
        have li : io.length = S.mm := hio.length_eq.symm.trans b2
        have lp : p.length = S.mm + S.mq := by simpa [vk] using congrArg length hp
        rw [S.pn.es_eq (crd_eq gd) (e0 := iK (y.a.v ρ)) (e1 := iK (y.b.v ρ)) (e2 := iK (y.c.v ρ)), map_add, map_mul, map_add, map_mul, σ_map, show oF (ptK X) = _ from pt_eq X, show S.pn.mm = S.mm from rfl, ← pp _ (by omega)]
        · simp only [ev_def ⟨_, _, _⟩, v_xr, v_cs, TowerProofs.HiddenFolds.ek_xor, show ek 0 = 0 from TowerProofs.HiddenFolds.ek_0] at k2 ⊢; rw [k2, k1]; unfold ek; ring
        · rw [dr, take_left' (by simp [vs, s2]), uv.2, pt_eq, kp_eq, io_eq, io_eq, io_eq, ← ev_k y.a, ← hy]
          simp only [dv_cons, dv_nil, ev_add, ev_k, hu, hv, show ev ρ (g ze 1) = _ from congrFun (fn_of hze).2 1, trunc, if_pos (show 1 < S.mq by omega)]
          rw [dv_zip _ _ (n := 2 ^ S.kk) (by simp [els]), TowerProofs.mle_eq, TowerProofs.ip, vs_eq (zipWith ..), prod_R]; simp only [vs, length_map, length_zipWith, s2, li, lp, Nat.min_eq_left (Nat.le_add_right ..)]
          rw [Finset.prod_congr rfl (g := fun i => fn ρ (zipWith (· + k ·) io p) i) fun i l => by
              have l := Finset.mem_range.1 l; rw [← pp _ (by omega)]; simp [fn, g, gk, li, lp, l, show i < S.mm + S.mq by omega]; exact add_comm _ _,
            Finset.sum_congr rfl (g := fun i => fn ρ e1 i * fn ρ (els c (2 ^ S.kk)) i) fun i l => by
              rw [he1, fn_els, trunc, trunc, if_pos (Finset.mem_range.1 l), if_pos (Finset.mem_range.1 l)]; refine congrArg (_ * ·) ?_; simp only [Pn.row, Finset.sum_range_succ, Finset.sum_range_zero, dE, dF, iF, io_eq]; unfold ek; ring_nf]
          simp only [Function.iterate_one, σ]; linear_combination (-ek (y.c.v ρ) * ev ρ (H.ch hh.2)) * TowerField.f2, rfl, (length_map _).trans lc', hp⟩) with D, ⟨Yf, X1, cs1, d1, d2, d3, d4⟩
  wp wp_pows _ f11 with gp1, ⟨lg1, hg1⟩
  wp wp_dot .. with c4, h4
  wp wp_sr _ _ _ _ (Ω.inv hgt.2).1 with ri, ⟨i1, i2, -, i4⟩
  wp wp_sr _ _ _ _ i1 with ra, ⟨j1, j2, -, j4⟩
  refine .pure ⟨j1, ⟨fun j => (iK ((gk sd (2 * j)).v ρ), iK ((gk sd (2 * j + 1)).v ρ)), vk ρ gg.1, vk ρ gt.1, vk ρ hh.1, ev ρ A.2, ev ρ D.2, X, X1, cs1⟩, _,
    ⟨⟨rfl, rfl⟩, by simp [s2, b2], i2, j2, fn_els .., ⟨by simp [lg1], fun j l => (fn_tail ..).trans (hg1 _ l)⟩, fun _ => ⟨rfl, rfl⟩, fk_take .., fk_take .., d3, fun y j l => (d4 y j l).2⟩,
    pt_of ⟨(length_map _).trans a3, lg0⟩ hg0 (x := fun j => ptE (X j)) fun j l => (gmGetD ..).trans (a4 _ j l).2, fun rs Aw e L => ?_⟩
  have t4 := fun β k κ a b => (t3 Unit _ 0 (seed (S.r + 1)) (fun j => (iK ((gk sd (2 * j)).v ρ), iK ((gk sd (2 * j + 1)).v ρ))) β (fun _ => k) (fun _ => κ) ra.2.2.2 (rs ++ [z]) () a b).2
  refine t4 _ _ _ (fun c y => ?_) ?_
  swap; refine ask hg a1 (f' := .ret) rfl ?_; refine reads (z := z) (by simp [← e]) _ _ (cs ·) _ (fun j => (a2 j).1 ▸ (a2 j).2) ?_; swap
  · have := hsd c y; simp only [if_true] at this
    exact congrArg some (funext fun j => by have j2 := j.2; rw [this _ (by omega), this _ (by omega)])
  obtain ⟨_, -, w3⟩ := s4 _ [] (h3.trans (congrArg _ (dv_pow (Z, []) a3 hg0 fun j l => (a4 _ j l).1))).symm
  obtain ⟨_, -, w4⟩ := b4 _ _ rfl
  obtain ⟨_, -, w5⟩ := i4 _ [] (h4.trans (congrArg _ (dv_pow (Z, [], []) d3 hg1 fun j l => (d4 _ j l).1))).symm
  obtain ⟨_, -, w6⟩ := j4 _ [] rfl
  simp only [← fun j => (d2 j).1] at w5
  unfold Pn.gad; dsimp only; rw [bind_then, sr_add]
  refine Fw.two (q := fun o => RecursiveVerifier.sr dE ch S.mm o.2.1 o.2.2) (fun o p => (o.1 ++ p.1, p.2)) w3 w4 _ _ _ _ _ ?_
  dsimp only; rw [dr, IP.check, if_pos uv.1]
  refine ask hh1 (fun _ => co_ch) rfl ?_
  rw [IP.check, if_pos gd]
  refine ask hgt d1 (f' := .ret) (congrArg (IP.andThen · _) (if_pos (by
    simp only [dv_cons, dv_nil, add_zero, hta, htc, hpu, fn_R, fn_els, mul_comm (xw _ _), sum_trunc nd.2, sum_trunc (show S.H ≤ 2 ^ S.mq by omega), ev_k, v_gk, vs, map_map, Function.comp_def, ev_add, ev_O, add_comm _ (1 : FF)] at hck ⊢
    exact hck))) ?_
  refine reads (z := z1) (by simp [← e]) _ _ (cs1 ·) _ (fun j => (d2 j).1 ▸ (d2 j).2) ?_
  refine Fw.two (q := fun o => RecursiveVerifier.sr dE ch S.mq o.2.1 []) (fun i a => (i.1, a)) w5 w6 _ _ _ _ _ ?_
  rw [if_pos]; exact Ω.ret j1
  unfold Last at L
  simp only [← fun j => (d2 j).1, ← fun j => (a2 j).1, ← pt_eq, vs, map_append] at L ⊢
  exact L
omit h in
variable (Ω S) in
/-- the layer has the trees of the levels -/
def Lvs : List Ln → Ln → ℕ → ℕ → Prop
  | [], n, l, W => Ω.Lv l n.d n.t W ∧ Ω.Lv (l + 1) S.d1 S.t1 (3 * 2 ^ S.kk)
  | U :: r, n, l, W => Ω.Lv l n.d n.t W ∧ Lvs r U (l + 1) (3 * 2 ^ U.R)
attribute [local irreducible] Pn.gad Last pin RecursiveVerifier.sr in
theorem wp_opL (ls) : ∀ (n : Ln) l q W dc root t c z (de : List K → ℕ → FF), chain S ls n → Lvs Ω S ls n l W → Ω.Inv t → Ω.Rt z (D4 ρ root) → 0 < q ∧ q ≤ 2 ^ n.R → (∀ x, x.length = W → ∀ i < 2 ^ n.R, de (vk ρ x) i = trunc q (fn ρ (dc x)) i) →
    Wp ρ B (opL H (sp S dm) (ls.map lq) (lq n) l q W dc root t c) fun o => Ω.Inv o.2.2.2.2 ∧ o.1.length = n.R ∧ o.2.1.length = n.m ∧ ∃ d, PinOk ρ S o.2.2.2.1 d ∧ ∀ rs A kq a, length rs = l → Kap kq (vs ρ o.2.1) →
      (∀ U, mle (vs ρ (o.2.2.2.1.r1 ++ o.2.2.2.1.ra.take S.mh)) U + a * (vs ρ o.2.1).prod = mle (vs ρ o.2.1) (fun i => mle (vs ρ o.1) (A i)) + lv ρ o.2.2.1 kq (vs ρ o.2.1) a → Last ρ S o.2.2.2.1 d U) →
      Ω.Kp o.2.2.2.2 t (rs ++ [z]) (S.pn.opw (ls.map (·.lw dE)) (n.lw de) l A (ev ρ c)) () := by
  induction' ls with U ls ih <;> intro n l q W dc root t c z de ch lv i rt hq hd <;> have col : ∀ r e : List E, r.length = n.R → e.length = min q (2 ^ r.length) ∧ fn ρ e = trunc q (TowerProofs.eqT (vs ρ r)) → ∀ x, x.length = W → Wp ρ B (dot (e.zip (dc x))) fun y => ev ρ y = mle (vs ρ r) (de (vk ρ x)) := fun r e lr he x lx => (wp_dot0 _).mono fun y u => by
    rw [u, dv_zip _ _ (n := q) (by omega), mle_cg fun i m => hd x lx i (by simpa [lr] using m), mle_dot _ (by simpa [lr] using hq.2), he.2]; exact Finset.sum_congr rfl fun i m => by rw [trunc, if_pos (Finset.mem_range.1 m)]
  all_goals simp only [map_cons, map_nil, opL, Pn.opw]; wp wp_sr _ _ _ _ i with r, ⟨r1, r2, -, r4⟩; wp wp_eqT _ hq.1 with e, he; obtain ⟨_, -, w⟩ := r4 _ [] rfl
  · wp wp_pin h (V := fun c => mle (vs ρ r.1) (de c)) lv ch.1.1.2.1 r1 rt (col _ _ r2 he) with o, ⟨o0, d, F, o1, o2, o3⟩
    have lp : (o.1.r1 ++ o.1.ra.take S.mh).length = n.m := by have := h.1; rw [length_append, length_take, o1.r1, o1.ra, ch.2.2]; omega
    refine .pure ⟨o0, r2, lp, d, o1, fun rs A kq a e k L => w _ _ _ _ _ (o3 rs _ e (L _ ?_))⟩
    dsimp only [sp, lq] at k ⊢; rw [mle_a, ← o2 _ _ k ((len_vs _).trans lp), NodeText.lv, NodeText.lv, take_of_length_le ((len_vs _).trans lp).le]; ring
  wp wp_need _ with -, m0; replace m0 : 0 < n.m := of_decide_eq_true m0
  wp wp_rc r1 _ with rt1, ⟨-, t1, z1, t2, t3⟩; wp wp_iter (F := σ) (fun _ => wp_mad ..) .. with p, hp; wp wp_rd t1.1 _ _ with v, hv
  wp Ω.opn lv.1 (Ω.inv hv.2).2 (Q := fun X c y => ev ρ y.1 = mle (vs ρ r.1) (de c) ∧ vs ρ y.2 = R n.m (σ^[·] (ptE X))) rt (fun c p X lc hp => (col _ _ r2 he c lc).bind fun y hy => .pure (by dsimp only; exact ⟨hy, (vs_k p).trans hp⟩)) with A, ⟨Xf, X, cs, a1, a2, a3, a4⟩
  wp wp_pows _ (Nat.succ_pos _) with gm, ⟨lg, hg⟩; wp wp_dot .. with c', hc
  wp ih U _ _ _ _ _ _ _ z1 dE ch.2.2.2.2 lv.2 (Ω.inv hv.2).1 t2 ⟨Nat.two_pow_pos _, le_rfl⟩ (fun x _ i m => by rw [fn_els]; exact ((if_pos m).trans (if_pos m)).symm) with o, ⟨o0, o1, o2, d, o3, o4⟩
  have lp : (o.1 ++ o.2.1).length = n.m := by rw [length_append, o1, o2, ch.2.2.1]
  have pt := pt_of (P := p :: A.1.map (·.2)) (n := n.t + 1) (m := n.m) (x := fun j => j.casesOn (ev ρ (H.ch rt1.2)) fun j => ptE (X j)) ⟨by simp [a3, lq], lg⟩ hg (by
    rintro (_ | j) l; exacts [hp.trans (by rw [show (lq n).m - 1 + 1 = n.m from Nat.sub_add_cancel m0]; rfl), (gmGetD ..).trans (a4 _ j (Nat.lt_of_succ_lt_succ l)).2])
  refine .pure ⟨o0, r2, lp, d, o3, fun rs T kq a e k L => w _ _ _ _ _ ?_⟩
  have t4 := fun β k κ b => (t3 Unit _ 0 RecursiveVerifier.ch _ β (fun _ => k) (fun _ => κ) o.2.2.2.2 (rs ++ [z]) () (fun _ => co_ch) b).2
  refine t4 _ _ _ ?_
  refine ask hv a1 (f' := .ret) rfl ?_; refine reads (z := z) (by simp [← e]) _ _ (cs ·) _ (fun j => (a2 j).1 ▸ (a2 j).2) ?_
  have lr : (vs ρ o.1).length = U.R := (len_vs _).trans o1
  rw [NodeText.lv] at L; dsimp only [lq] at k L pt ⊢; rw [vs_app o.1] at k L; rw [drop_left' lr, take_left' lr] at L
  replace pt := pt kq _ k (by rw [← vs_app, len_vs, lp]); generalize (List.sum _ : FF) = y at L pt
  rw [show ev ρ c' = ev ρ r.2.1 + ev ρ A.2 * dE (vk ρ v.1) 0 + ∑ j : Fin n.t, ev ρ A.2 ^ (j.1 + 2) * mle (vs ρ r.1) (de (cs j)) by
    rw [hc, show el v.1 0 :: A.1.map (·.1) = ((el v.1 0, []) :: A.1).map (·.1) from rfl, dv_pow (Z, []) (v := fun j => j.casesOn (dE (vk ρ v.1) 0) fun j => mle (vs ρ r.1) (de (cs j))) (congrArg (· + 1) a3) hg (by
      rintro (_ | j) l; exacts [el0 _, (a4 _ j (Nat.lt_of_succ_lt_succ l)).1]), Fin.sum_univ_succ, add_assoc]; simp; rfl] at o4
  refine o4 _ _ (kq.drop U.R) ((a + y) * (vs ρ o.1).prod) (by simp [e]) (by have := forall₂_drop U.R k; rwa [drop_left' lr] at this) fun V u => L V ?_
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, zero_add, pow_one, show ∀ j : Fin n.t, (ps n.t n.d Xf j : ℕ) = X j from fun j => (a2 j).1, show S.pn.pK = ptE from funext pt_eq, lr, add_assoc, TowerProofs.OracleLayers.mle_app, mle_a, prod_append, Nat.reduceAdd] at pt u ⊢
  exact (by linear_combination u - pt)
omit h
variable {w : Shw} (o : w.ok) (z : 0 < w.s.H ∧ 0 < w.s.R ∧ w.s.R ≤ 2 ^ w.l0.R) (lv : Lvs Ω w.s w.ls w.l0 0 w.s.R) (kl : ℕ → ℕ → List ℕ) (xs : List Tm)
include o z lv
theorem wp_tailW {m r} (m1 : Ω.Inv m.2 ∧ Ω.Lst m.2) (m2 : Ω.Rt r (D4 ρ (q4 m.1 0))) : Wp ρ B (tailW H (sp w.s dm) (lq w.l0) (w.ls.map lq) xs m) fun y => (y.2.1.length = w.s.nb + 8 ∧ Ω.Inv y.2.2.2) ∧
    ∃ c, (∀ u, Ω.Co m.2 u → c0 u = some c) ∧ ev ρ y.1.mu = c.2.2 ^ 2 ^ (w.s.nb + 2) ∧ ∀ G, let N := w.N kl G (vk ρ xs); let lt := w.s.nb - 11; let e := 2 ^ (8 - w.l0.R)
      FvOk ρ N lt y.1 ∧ (V1W ρ N lt y.1 → V2W ρ N lt y.1 y.2.1 y.2.2.1 → Ω.Kp y.2.2.2 m.2 [r] ((frontY (wf N lt) (fk ρ xs) c).andThen fun a =>
        (w.s.pn.opw (w.ls.map (·.lw dE)) (w.l0.lw w.d0) 0 (fun i j => a.1 (i % e + e * (j + 2 ^ w.l0.R * (i / e)))) a.2.1).bind fun _ => .ret (vk ρ xs)) (vk ρ xs)) := by
  obtain ⟨⟨q, -, ⟨-, f1, f2, f3, f4⟩, -⟩, ch, ⟨r8, lm⟩, ⟨-, -, nb⟩, -⟩ := o
  have h : FitP w.s := ⟨f1, f2, f3, by omega, q.2.1, z.1⟩
  unfold tailW
  wp wp_frontW (Nat.sub_add_cancel nb).symm (fun q r => mbL (kl q r)) xs m1 with f, ⟨f1, y, f2, fm, f3⟩
  wp wp_opL h _ _ _ _ _ _ _ _ _ r w.d0 ch lv f1 m2 z.2 (fun x _ i _ => by rw [fn_mapk, Shw.d0, funext fun j => congrArg ek (v_gk x j).symm]; rfl) with p, ⟨p0, p1, p2, d, p3, p4⟩
  have lw : (p.2.1.take (8 - w.l0.R) ++ p.1 ++ p.2.1.drop (8 - w.l0.R)).length = w.s.nb + 8 := by simp [p1, p2, lm]; omega
  wp wp_any _ with v2, -; wp Wp.all fun Mg => wp_weightW (f3 Mg).1 (lw.trans (by omega)) _ with a, ha; wp wp_kap' _ with kq, hk; wp wp_lvW .. with b, hb; wp wp_closW h p3 with -, hc
  refine .pure ⟨⟨lw, p0⟩, y, f2, fm, fun G => ⟨(f3 _).1, fun v1 v2 => (f3 _).2 v1 _ _ _ _ _ (Ω.map (fun _ => _) (p4 [] _ _ 0 rfl hk fun U u => hc U ?_))⟩⟩
  rw [ev_add, ha _ v2, hb, ev_Z, vs_app, vs_app, vs_take, vs_drop]; rw [zero_mul, add_zero] at u
  exact (congrArg (· + _) (NarrowIop.mle_ix (Z := { w.s.builtIop (fun _ _ _ => false) with k0 := w.l0.R, lo := 8 - w.l0.R }) (by simp [p2, lm]) (by simp [p1]) _).symm).trans u.symm
omit o z lv in
/-- the rules keep any J that steps keep -/
def Hl.Ok.mid (Ω : H.Ok ρ B) (J : H.Ts → Prop) (j : ∀ t m f u, Ω.St t m f u → J t → J u) : H.mid.Ok ρ B :=
  { Ω with
    Inv := fun t => Ω.Inv t ∧ J t, St := fun t m f u => Ω.St t m f u ∧ J u, start := fun _ => (wp_need _).bind nofun, ab := fun i m f => (Ω.ab i.1 m f).mono fun _ s => ⟨s, j _ _ _ _ s i.2⟩
    rd := fun i n f => (Ω.rd i.1 n f).mono fun _ s => ⟨s.1, s.2, j _ _ _ _ s.2 i.2⟩, inv := fun s => ⟨⟨(Ω.inv s.1).1, s.2⟩, (Ω.inv s.1).2⟩, coin := fun s => Ω.coin s.1, root := fun s => Ω.root s.1, ret := fun s => Ω.ret s.1 }
/-- z: three sizes that Shw.ok leaves open; u = the state after the first root -/
theorem wp_verW (ky) : Wp ρ B (verW H (sp w.s dm) (lq w.l0) (w.ls.map lq) ky xs) fun y => (y.2.1.length = w.s.nb + 8 ∧ Ω.Inv y.2.2.2) ∧ ∃ t, Ω.Ini ky t ∧
    (∃ v m u, Ω.St t (vk ρ xs) false v ∧ Ω.St v m true u ∧ Relation.ReflTransGen (fun a b => ∃ m f, Ω.St a m f b) u y.2.2.2 ∧ ∀ c, Ω.Co u c → ev ρ y.1.mu = RecursiveVerifier.el c 4 ^ 2 ^ (w.s.nb + 2)) ∧
    ∀ G, let N := w.N kl G (vk ρ xs); let lt := w.s.nb - 11
      FvOk ρ N lt y.1 ∧ (V1W ρ N lt y.1 → V2W ρ N lt y.1 y.2.1 y.2.2.1 → Ω.Kp y.2.2.2 t [] (w.VL kl G) (vk ρ xs, [])) := by
  unfold verW
  wp Ω.start _ with t0, ⟨i0, i1⟩; wp wp_need _ with -, l8; wp Ω.ab i0 _ _ with t, t1; wp (wp_rc (Ω.inv t1).1 _).and (wp_rd (Ω.inv t1).1 _ _) with m, ⟨⟨-, m1, r, m2, m3⟩, -, m4⟩
  have : ∀ J j ls n l W, Lvs Ω w.s ls n l W → Lvs (Ω.mid J j) w.s ls n l W := fun J j ls => by induction ls with | nil => exact fun _ _ _ => id | cons _ _ i => exact fun _ _ _ h => ⟨h.1, i _ _ _ h.2⟩
  refine (wp_tailW (Ω := Ω.mid (Relation.ReflTransGen _ m.2) fun _ _ _ _ s a => a.tail ⟨_, _, s⟩) o z (this _ _ _ _ _ _ lv) kl xs ⟨⟨m1.1, .refl⟩, m1.2⟩ m2).mono fun y ⟨⟨a, b⟩, c, f2, fm, f3⟩ =>
    ⟨⟨a, b.1⟩, t0, i1, ⟨t, _, _, t1, m4, b.2, fun u e => by rw [fm, ← Option.some.inj (f2 u e)]⟩, fun G => ⟨(f3 G).1, fun v1 v2 => Ω.map (·, []) (Ω.coin t1 (.send .coin) (fun _ _ => rfl) ?_)⟩⟩
  rw [take_of_length_le (l := vk ρ xs) (by simpa [vk] using (of_decide_eq_true l8).le)]; beta_reduce; rw [← show fk ρ xs = fun j => ek ((vk ρ xs).getD j 0) from funext fun j => congrArg ek (v_gk ..)]
  exact (m3 _ _ 0 c0 c _ (fun _ => frontY _ _) (fun _ => _) _ [] _ f2 ((f3 G).2 v1 v2)).2
#print axioms wp_verW
end RecursiveVerifier.NodeText.WideChildren
