import TowerProofs.MaskedLayers
/-! Masked reference: lane, tail, end batching, folds. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
namespace Mk
variable (k : Mk)
def secK : GM (LV × List LV × LV × M) := do
  let f := k.f; let nf := f.fac.length; let r0 ← f.coins 4 (lg f.clm.length); let V0 ← k.rv 1 1
  let p ← [2, 1, 0, 5, 4, 3, 7, 6].foldlM (fun s j => do let r ← k.rounds 1 (f.gb j) s.2; pure (s.1.set j r.1, r.2)) (List.replicate 8 [] ++ [r0], gm V0 0)
  let c ← f.coins 5 (f.sp + 1); let v ← k.dt [(g c f.sp, gm V0 0)] p.2; let fm ← k.rv 1 (nf + 2); let gr ← f.GS.foldlM (k.grp fm (f.cfT p.1 r0)) ([], [])
  k.az ((g c f.sp, gm fm nf) :: (fr (g c f.sp) 1, gm fm (nf + 1)) :: gr.1) v; let bp := pw (← f.ch (lg (nf + 1))) (nf + 2); let v ← k.ipm bp.tail fm (gm fm (nf + 1)); pure (c, p.1, bp, v)
def secT (c : LV) (kv : LV → Tm) (v : M) : GM (LV × LV × LV × M) := do
  let f := k.f
  let s ← (R f.sp).foldlM (fun s _ => do let m ← k.rv 2 3; let r ← f.ch 2; pure (s.1 ++ [r], ← k.dt [(r, s.2 + gm m 1 + gm m 2), (fr r 1, ← k.dt [(r, gm m 2)] (gm m 1))] (gm m 0))) ([], v)
  let m0 ← rcv 2; let m := m0.map (fun x : Tm => (x : M)) ++ (← k.rv 2 2)
  k.az [(f.omega c s.1, ← k.dt [(gm m 0, gm m 1)] (gm m 2)), (kv s.1, gm m 3)] s.2
  let sg := eqt (← f.coins 1 2); let r ← k.rounds 2 (10 + lg f.nu) (← k.ipm sg m); pure (s.1, sg, r.1, r.2)
def secB (S : LV) (L : List (Cl × M)) (CL : List M) (t : LV × LV × LV × M) : GM (LV × LV × LV × LV) := do
  let f := k.f; let p := pw (← f.ch 3) 6; let b ← k.rounds 2 11 (← k.ipm p (t.2.2.2 :: z :: CL)); let y ← k.rv 2 6
  k.az ((↑(g p 0 * f.uM t.2.1 t.1 t.2.2.1 b.1), ← k.dt [(↑(f.pwT t.2.2.1), ↑(pK (f.pubs S []) b.1))] (gm y 0)) :: L.zipIdx.map fun (c, l) => (↑(g p (l + 2) * uL l c.1 b.1), gm y (l + 2))) b.2
  let NK := pw (← f.ch 3) 6; let s32 ← rcv 32; k.az [] ((ip (eqt ([3, 4, 8, 9, 10].map (g b.1))) s32 : M) + (← k.ipm NK y)); let si ← f.coins 0 32; pure (b.1, NK, s32, si)
def secF (q : Lv) (P : List LV × LV × LV) (v : Tm) : GM (LV × M × LV × Tm × LV) := do
  let f := k.f
  let s ← (R (q.fb + 6)).foldlM (fun s i => do
    let c ← k.rv 2 2; let d ← (if i = 0 then pure P.2.2 else rcv q.np : G LV); let r ← f.ch q.gf
    pure (s.1 ++ [r], ← k.quad s.2.1 c r, (R q.np).map fun j => dot [(r + g (P.1.getD j []) i, g d j)] (g s.2.2 j))) ([], (v : M), P.2.1)
  let v ← k.res s.2.1; let c ← rcv 2; let d ← rcv q.np; let Zm ← f.ch q.gf; pure (s.1, v, c, Zm, (R q.np).map fun j => dot [(Zm + g (P.1.getD j []) (f.LN + 16), g d j)] (g s.2.2 j))
end Mk
namespace Cx
open Mk
variable {Msg Cell γ : Type} [Fintype Cell] {C : Cx Msg Cell} {k : Mk} {S : (ℕ → Q) × Q × Q → Prop} {D : Pads} {N : ℕ}
local notation "S0" => C.c.src k.f.X
local notation "sw" => fun i => IndexMaps.brev k.f.sp (D.lw i)
local notation "spp" => fun i j => IndexMaps.brev k.f.sp (D.lp i j)
theorem mpt_tr {n w j'} {A : Clms Q} (o : ℕ → ℕ) : ∀ m i (s : List LV × M) (t : MS) (fl : LV) V, (∀ j < i + m, A.gb j = k.f.gb (o j)) → C.Rr S s.2 V →
    C.PadOK n S k w (j' + 2 * fl.length) 1 (cnt 1 t) (2 * ∑ j ∈ range m, A.gb (i + j)) →
    C.Tr γ (((List.range' i m).map o).foldlM (m := GM) (fun s j => do let r ← k.rounds 1 (k.f.gb j) s.2; pure (s.1.set j r.1, r.2)) s t)
      (roundsL (1 + k.f.X + 64) ((S0).ch 1) (fun _ => 4) (fun rs (v : AV Q n) m r => AV.M w (j' + 2 * rs.length) (C.dK m) 0 + r • (v + AV.M w (j' + 2 * rs.length) (C.dK m) 1 + r • AV.M w (j' + 2 * rs.length) (C.dK m) 1))
        (∑ j ∈ range m, A.gb (i + j)) (C.dl fl) V)
      fun x b => ∃ a : ℕ → LV, (∀ j < m, (a j).length = A.gb (i + j)) ∧ b.1 = C.dl (fl ++ (List.range m).flatMap a) ∧ C.Rr S x.1.2 b.2 ∧
        x.1.1 = (List.range m).foldl (fun p j => p.set (o (i + j)) (a j)) s.1 ∧ x.2 = adv 1 t (2 * ∑ j ∈ range m, A.gb (i + j))
  | 0, _, _, _, _, _, _, x, _ => tr_ret ⟨fun _ => [], nofun, by simp, x, rfl, (adv_0 ..).symm⟩
  | m + 1, i, s, t, fl, V, h, x, p => by
    rw [sum_range_succ', add_comm (∑ _ ∈ _, _), add_zero, h i (by omega)] at p ⊢
    rw [List.range'_succ, List.map_cons, List.foldlM_cons, gm_bind, gm_bind, G.assoc, rounds_add]
    refine Tr.bind (mrounds (p.sub 0 ⟨by omega, rfl, rfl⟩) fl rfl x) ?_
    rintro ⟨⟨r, v⟩, _⟩ ⟨_, V⟩ ⟨rfl, l, y, rfl⟩
    simp only [← add_assoc, add_right_comm i _ 1] at p l ⊢
    refine TK.mono (mpt_tr o m (i + 1) (s.1.set (o i) r, v) (adv 1 t (2 * k.f.gb (o i))) (fl ++ r) V (fun j t => h j (by omega)) y (p.sub (2 * k.f.gb (o i)) ⟨by omega, by simp; omega, cnt_adv ..⟩)) ?_
    rintro x _ ⟨a, u, e, y, w, z⟩
    refine ⟨fun j => j.casesOn r a, fun j t => by cases j; exacts [l.trans (h i (by omega)).symm, by simpa [add_assoc, add_comm 1] using u _ (by omega)], ?_, y, ?_, by rw [z, adv_adv, mul_add]⟩
    · simp [e, List.range_succ_eq_map, List.flatMap_map]
    · simp [w, List.range_succ_eq_map, List.foldl_map, add_assoc, add_comm 1]
variable {St e y w1 A zc fl q L} (h : C.HM k.f D k.po St e y w1 A zc fl q L)
variable (C k D y A zc fl) in
noncomputable def preY (k1 ln : ℕ) : IP Msg Cell ((List Q × Ev Q × AV Q k.f.sp) × List (AV Q k.f.sp)) := let k2 := k1 + 1 + 2 * A.off 8
  chalL (4 + k.f.X + 64 * A.kv) (C.c.rd (4 + k.f.X) fun w => (fun i : Fin A.kv => w (k.f.gg + i), fun i : Fin ln => w i)) fun c => send 2 fun V =>
  (mqX C.dK S0 k.f.X sw (k1 + 1) (A.off 8) (AV.M sw k1 (C.dK V) 0)).bind fun a => chalL (5 + k.f.X + 64 * (k.f.sp + 1)) (C.c.rd (5 + k.f.X) fun w => (fun i : Fin k.f.sp => w i, w k.f.sp)) fun x =>
  send (2 * (A.nf + 2 + D.rl.length)) fun f => let M' := AV.M sw k2 (C.dK f); let p := fun c => pv sw spp k2 (C.dK f) (fl c).1 (fl c).2
  chalL (lg (k.f.fac.length + 1) + k.f.X + 64) ((S0).ch (lg (k.f.fac.length + 1))) fun be => .ret ((List.ofFn x.1, fun r => ∑ m ∈ range (A.nf + 1), be ^ (m + 1) * y.kt (List.ofFn c.1) a.1 m r, (AV.sum (A.nf + 1) fun m => be ^ (m + 1) • M' m) + M' (A.nf + 1)),
    (D.rl.map fun t => M' t.1 + AV.mul sw spp k2 (C.dK f) t.2.1 t.2.2) ++ [a.2 + x.2 • AV.M sw k1 (C.dK V) 0 + ((AV.sum (2 ^ A.kv) fun i => eqT (List.ofFn c.1) i • zc i a.1 • (p i).1) + x.2 • M' A.nf + x.2 ^ 2 • M' (A.nf + 1))])
theorem tr_seg {α β σ} {R : α → β → Prop} {a tot} {X : LV → G σ} {F : LV → σ → G α} {K} (h : ∀ n, Only (n + a) (X (vars n a) (n + a)).2.2 (X (vars n a) (n + a)).2.1 ∧ (X (vars n a) (n + a)).2.1 = n + tot ∧
    C.Tr γ (F (vars n a) (X (vars n a) (n + a)).1) (K (C.enc (C.vals n tot))) R) : C.Tr γ (rcv a >>= fun m => X m >>= F m) (.send (2 * tot) K) R := fun n k l o x => by
  have := Only.run (h n).1 rfl (h n).2.1 (.snd (k := fun m => (K m).andThen k) ((h n).2.2 _ k l o x))
  rwa [← List.append_assoc] at this
theorem pw_tail (x n) {i} (l : i < n) : C.D (g (pw x (n + 1)).tail i) = C.D x ^ (i + 1) := by rw [← (pw_spec x n.succ_pos).2 (i + 1) (by omega)]; simp [g]
include h
attribute [local irreducible] Mk.rounds Mk.grp Fmt.ch eqt pw tabT dvM Fmt.GS Fmt.cfT Mk.dt mkM List.foldlM roundsL in
theorem mpre_tr (H : ∀ c < N, ∀ s, S s → trunc (2 ^ k.f.sp) s.1 (IndexMaps.brev k.f.sp (k.po + c)) = C.wt k s 1 c) (g0 : k.f.gg = 0) {k1 ln sn ce} {t : MS}
    (p1 : ∀ i < 1 + 2 * A.off 8 + (A.nf + 2), D.lw (k1 + i) = k.po + (t.1.size + i)) (p2 : t.1.size + (1 + 2 * A.off 8 + (A.nf + 2)) ≤ N)
    (p3 : simG D k.po (k1 + 1 + 2 * A.off 8) A.nf N (A.nf + 2 + D.rl.length) (k.f.GS.map ksT) ([], t.1.size + (1 + 2 * A.off 8 + (A.nf + 2)), A.nf + 2, D.rl) = some (sn, ce, A.nf + 2 + D.rl.length, [])) :
    C.Tr γ (k.secK t) (C.preY k D y A zc fl k1 ln) fun a b => k.f.sp ≤ a.1.1.length ∧ b.1.1 = (C.dl a.1.1).take k.f.sp ∧ (∀ rho : LV, rho.length = k.f.sp → b.1.2.1 (C.dl rho) = C.D (k.f.kapT a.1.2.1 a.1.2.2.1 rho)) ∧
      C.Rr S a.1.2.2.2 b.1.2.2 ∧ ∃ nw, a.2.2 = (t.2.1, t.2.2 ++ nw) ∧ List.Forall₂ (C.Rr S) nw b.2 ∧ b.2.length = D.rl.length + 1 := by
  obtain ⟨n1, n2, n4⟩ := h.num
  have p := padRun H p1 p2
  simp only [secK, preY, mqX, gm_bind, gm_liftM, gm_pure, G.assoc, G.pure_bind, rv_eq, az_eq, dt1, ipm_eq, g0, zero_add, ← n2, coins]
  refine tr_raw fun r0 l w hw => tr_snd (n := 1) fun V l0 => ?_
  have b0 := (p.sub 0 (c := cnt 1 t) (b := 1) ⟨by omega, rfl, rfl⟩).rr (l0 ▸ one_pos) one_pos (dK_enc V 0)
  rw [ofFn_0 _ l hw n1.le, List.take_of_length_le (by rw [dl_len]; omega)]
  have := mpt_tr (γ := γ) (j' := k1 + 1) (A := A) ([2, 1, 0, 5, 4, 3, 7, 6].getD · 0) 8 0 (List.replicate 8 [] ++ [r0], _) (adv 1 t V.length) [] _ n4 b0 (p.sub 1 ⟨by simp only [zero_add]; unfold Clms.off; omega, rfl, by rw [cnt_adv, l0]; rfl⟩)
  simp only [zero_add] at this
  refine Tr.bind (by exact this) ?_
  rintro ⟨⟨pt, v⟩, _⟩ ⟨_, U⟩ ⟨a, la, rfl, x, ep, rfl⟩
  obtain rfl : pt = [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, r0] := ep
  dsimp only at x ⊢
  refine tr_raw fun c l1 w1 h1 => ?_
  simp only [ofFn_0 _ l1 h1 (Nat.le_succ _), h1 _ (Nat.lt_succ_self _), List.nil_append]
  generalize ht : adv 1 (adv 1 t V.length) (2 * ∑ j ∈ range 8, A.gb j) = u
  refine tr_seg fun n => ?_
  have hu : cnt 1 u = t.1.size + (1 + 2 * A.off 8) ∧ u.2 = t.2 := by rw [← ht, cnt_adv, cnt_adv, l0]; exact ⟨add_assoc .., rfl⟩
  have hμ : ∀ i < A.nf + 2 + D.rl.length, C.dK (C.enc (C.vals n (A.nf + 2 + D.rl.length))) i = C.ρ (n + i) := fun i l => by rw [C.dec]; simp [vals, l]
  generalize hm : C.dK (C.enc (C.vals n (A.nf + 2 + D.rl.length))) = μ at hμ
  have lv : (vars n (A.nf + 2)).length = A.nf + 2 := by simp [vars]
  have W : ∀ i < A.nf + 2, C.Wd k S D (k1 + 1 + 2 * A.off 8) μ (gm (k.mkM 1 u (vars n (A.nf + 2))) i) i := fun i l =>
    have e : μ i = C.D (g (vars n (A.nf + 2)) i) := by rw [hμ i (by omega), D_g, dl_vars]; simp [vals, l]
    ⟨⟨(mkM_h (by omega)).1, by rw [(mkM_h (by omega)).2, e]⟩, (p.sub (1 + 2 * A.off 8) ⟨le_rfl, by omega, hu.1⟩).rr (by omega) l e⟩
  obtain ⟨o1, ⟨i1, -, -, dn, nw, i4, i5, i6⟩, ys, o2, o3⟩ := outer H (fun i l => W i (by omega)) hμ (k.f.cfT [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, r0] r0) _ _ _ [] [] (adv 1 u (vars n (A.nf + 2)).length) (n + (A.nf + 2)) p3
    (t0 := t.2) ⟨rfl, (cnt_adv 1 u _).trans (by rw [hu.1, lv, add_assoc]), .nil, [], [], rfl, hu.2.trans (by simp), .nil⟩
  rw [List.append_nil] at i4; subst i4
  refine ⟨o1, i1, ?_⟩
  clear o1 i1
  generalize List.foldlM (k.grp _ _) _ _ _ _ = O at o2 i5
  have z : ∀ x ∈ ys, x.1.h = false ∧ C.Z x.2 := by clear o2; generalize k.f.GS = gs at o3; induction o3 with
    | nil => nofun
    | cons a _ i => exact List.forall_mem_cons.mpr ⟨⟨by rw [a.1], a.2.1⟩, i⟩
  have w1 := (W A.nf (by omega)).2; have w2 := (W (A.nf + 1) (by omega)).2
  rw [o2, List.nil_append, dt_lin _ (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨rfl, fun x m => (z x m).1⟩⟩), G.pure_bind]
  refine tr_ch fun be => tr_ret ⟨l1 ▸ Nat.le_succ _, rfl, fun rho t => n2 ▸ h.kap a r0 rho be la (by omega) t, ⟨w2.1.lin _, fun s x => ?_⟩, nw ++ [_],
    by show (O.1.2.2.1, O.1.2.2.2 ++ [_]) = _; rw [congrArg Prod.fst i5, congrArg Prod.snd i5, List.append_assoc], List.rel_append (List.forall₂_map_right_iff.mpr i6)
      (.cons (.lin (List.forall_mem_cons.mpr ⟨⟨rfl, w1.1⟩, List.forall_mem_cons.mpr ⟨⟨rfl, w2.1⟩, z⟩⟩) (x.1.lin _) fun s c => ?_) .nil), by simp⟩
  · rw [ev_ipm s _ _ _ (A.nf + 1) (Z_mkM _ _ _) (by simp [(pw_spec (C := C) be (show 0 < A.nf + 2 by omega)).1]), AV.add_v, AV.sum_v, w2.2 s x]
    exact congrArg (· + _) (sum_congr rfl fun i m => by rw [AV.smul_v, (W i (by have := mem_range.mp m; omega)).2.2 s x, pw_tail _ _ (mem_range.mp m)])
  · have e : (ys.map fun x => C.D x.1.p * C.ev s x.2).sum = _ := Eq.trans (by clear o2 z; generalize k.f.GS = gs at o3; induction o3 with
      | nil => rfl
      | cons a _ i => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, i, a.1, a.2.2 s c]) (h.gr a r0 (fun u => (pv (n := k.f.sp) sw spp (k1 + 1 + 2 * A.off 8) μ u.1 u.2).1.1 s.1) la (by omega)).symm
    rw [ev_lin s (by simp [b0.1])]
    simp only [AV.add_v, AV.smul_v, AV.sum_v, List.map_cons, List.sum_cons, e, w1.2 s c, w2.2 s c, x.2 s c, show (AV.M sw k1 _ 0).1 s.1 = _ from b0.2 s c, D_fr, List.map_nil, List.sum_nil]; ring
variable {nv : ℕ} {sq : ℕ → ℕ} (H : C.PadOK nv S k sq 0 2 0 N)
include H
theorem mtail_tr {c : LV} {kv v V κ j} {t : MS} {Φ : LV → Prop} (a : k.f.sp ≤ c.length) (x : C.Rr S v V) (z : t.2.1 = j ∧ 2 ≤ j ∧ j + 3 * k.f.sp + 22 + 2 * lg k.f.nu ≤ N) (u : ∀ rho : LV, rho.length = k.f.sp → Φ rho → κ (C.dl rho) = C.D (kv rho)) :
    C.Tr γ (k.secT c kv v t) (mtailX (n := nv) C.dK S0 k.f.X sq k.f.sp (10 + lg k.f.nu) y j ((C.dl c).take k.f.sp) κ V) fun a b => ∃ (o : LV) (r : M) (F : AV Q nv), o.length = 2 ∧ a.1.2.1 = eqt o ∧
      a.1.1.length = k.f.sp ∧ a.1.2.2.1.length = 10 + lg k.f.nu ∧ b.1.1 = (⟨0, y.F (C.dl o).reverse (C.dl a.1.1) (C.dl a.1.2.2.1), y.w (C.dl a.1.2.2.1) [], y.pb (C.dl a.1.2.2.1) []⟩, C.dl a.1.2.2.1) ∧
      C.Rr S a.1.2.2.2 b.1.2 ∧ a.2.2 = (j + 3 * k.f.sp + 22 + 2 * lg k.f.nu, t.2.2 ++ [r]) ∧ b.2 = [F] ∧ (Φ a.1.1 → C.Rr S r F) := by
  obtain ⟨rfl, z1, z2⟩ := z
  simp only [secT, mtailX, mqX, resid, PrePcsSections.assoc, IP.bind, chal_bind, gm_bind, gm_liftM, gm_pure, G.assoc, G.pure_bind, rv_eq, az_eq, dt2, ipm_eq]
  refine Tr.bind (mrep (d := 3) (pl := 2) (j := t.2.1) (F := fun _ v m r => dvM [(pb r, v + gm m 1 + gm m 2), (pb (fr r 1), dvM [(pb r, gm m 2)] (gm m 1) [])] (gm m 0) []) (H.sub t.2.1 ⟨by omega, by omega, (zero_add _).symm⟩) []
    (fun x i s => by simp only [gm_bind, gm_liftM, G.assoc, G.pure_bind, gm_pure, rv_eq]; rfl) (fun i rs v V ms m r l a b => ?_) x) ?_
  · have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega)
    simp only [List.length_nil, zero_add] at l; rw [l]
    exact .lin (by simp [(a.1.add b1.1).add b2.1, b1.1.lin]) b0.1 fun s x => by
      simp only [AV.add_v, AV.smul_v, a.2 s x, b0.2 s x, b1.2 s x, b2.2 s x, List.map_cons, ev_lin (C := C) s (p := [(pb r, gm ms 2)]) (by simp [b2.1])]; simp; ring
  rintro ⟨⟨rho, v⟩, _⟩ ⟨_, V⟩ ⟨rfl, l1, x, rfl⟩
  dsimp only at x l1
  refine tr_snd2 (n := 2) (n' := 2) fun m0 m1 l2 l3 => ?_
  have b := fun i (u : i < 2) => (H.sub (t.2.1 + 3 * k.f.sp) (c := cnt 2 (adv 2 t (3 * k.f.sp))) (b := 2) ⟨by omega, rfl, (zero_add _).symm⟩).rr (w := fun i => C.D (g m1 i)) (l3 ▸ u) u rfl
  obtain ⟨m, m', rfl⟩ := List.length_eq_two.mp l2
  generalize hm : k.mkM 2 (adv 2 t (3 * k.f.sp)) m1 = ms at b
  have zz : ∀ x ∈ ms, C.Z x := hm ▸ Z_mkM _ _ _
  have lm : ms.length = 2 := by rw [← hm, mkM_len, l3]
  have b' : ∀ i < 2, ∀ s, S s → (AV.M (n := nv) sq (t.2.1 + 3 * k.f.sp - 2) (C.dK (C.enc (C.dl ([m, m'] ++ m1)))) (i + 2)).1 s.1 = C.ev s (gm ms i) := fun i u s x => by
    rw [← (b i u).2 s x, AV.M_v, AV.M_v, pm, pm, dK_enc, show t.2.1 + 3 * k.f.sp - 2 + (i + 2) = 0 + (t.2.1 + 3 * k.f.sp) + i by omega]; rfl
  show C.Tr γ (k.dt [(pb m, pb m')] (gm ms 0) _ >>= _) _ _
  rw [dt1, G.pure_bind]
  refine tr_raw (b := 1 + k.f.X) (n := 2) (π := fun w (i : Fin 2) => w (if 1 = 1 then 2 - 1 - i else i)) fun o l4 w hw => ?_
  have e : (List.ofFn fun i : Fin 2 => w (if 1 = 1 then 2 - 1 - i else i)) = (C.dl o).reverse := by
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp l4; simp [hw, dl, g]
  rw [e]
  refine Tr.bind (mrounds (j := t.2.1 + 3 * k.f.sp + 2) (H.sub (t.2.1 + 3 * k.f.sp + 2) ⟨by omega, by omega, by simp [cnt, Mk.push, adv, l3]⟩) [] rfl ⟨(Z_pub 0).lin _, fun s x => ?_⟩) ?_
  · have q := fun i u => (eqt_full (C := C) o).2 i (show i < 2 ^ o.length by rw [l4]; exact u)
    rw [ev_ipm s _ _ _ 4 (by simpa [Z_pub] using zz) (by simp [lm]), AV.sum_v]
    simp only [Nat.reducePow, sum_range_succ, range_zero, sum_empty, AV.smul_v, Nat.reduceLT, if_true, if_false, lt_irrefl, AV.c_v, b' 0 two_pos s x, b' 1 one_lt_two s x, dK_enc, q, et, ev_z]
    simp [gm, g]
  rintro ⟨⟨rc, v2⟩, _⟩ ⟨_, V2⟩ ⟨rfl, l5, x2, rfl⟩
  refine tr_ret ⟨o, _, _, l4, rfl, l1, l5, rfl, x2, Prod.ext (by simp [Mk.push, adv, l3]; omega) rfl, rfl, fun φ => .lin (List.forall_mem_cons.mpr ⟨⟨rfl, (b 0 two_pos).1.lin _⟩, List.forall_mem_singleton.mpr ⟨rfl, (b 1 one_lt_two).1⟩⟩) x.1 fun s c => ?_⟩
  simp only [AV.add_v, AV.smul_v, AV.c_v, Nat.reduceLT, if_false, lt_irrefl, b' 0 two_pos s c, b' 1 one_lt_two s c, x.2 s c, List.nil_append, h.om _ _ a l1, u _ l1 φ, dK_enc, List.map_cons,
    ev_lin (C := C) s (p := [(pb m, pb m')]) (by simp [Z_pub])]
  simp [gm, g]; ring
theorem mbatch_tr {x0 x1 x2 x3 : Cl × M} {u0 u1 u2 u3 : M} {o rho rc : LV} {v j} {CL : ℕ → AV Q nv} {P : ℕ → ClX Q} {TF : ℕ → Q} {t : MS} (tf : ∀ i < 32, TF i = k.f.TF i) (z : t.2.1 = j ∧ j + 28 ≤ N)
    (l : o.length = 2 ∧ rho.length = k.f.sp ∧ rc.length = 10 + lg k.f.nu) (c : ∀ i < 6, C.Rr S (gm [v, Mk.z, u0, u1, u2, u3] i) (CL i))
    (p0 : P 0 = ⟨0, y.F (C.dl o).reverse (C.dl rho) (C.dl rc), y.w (C.dl rc) [], y.pb (C.dl rc) []⟩) (p1 : P 1 = ⟨0, fun _ => 0, w1 (C.dl rc), fun _ => 0⟩)
    (k0 : C.RLM k.f 0 x0.1 (P 2)) (k1 : C.RLM k.f 1 x1.1 (P 3)) (k2 : C.RLM k.f 2 x2.1 (P 4)) (k3 : C.RLM k.f 3 x3.1 (P 5)) :
    C.Tr γ (k.secB St [x0, x1, x2, x3] [u0, u1, u2, u3] (rho, eqt o, rc, v) t) (mbatchX C.dK S0 k.f.X sq (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) TF j 6 CL P) fun a b =>
      b.1.2 = C.D (k.f.v0 a.1.2.2.1 a.1.2.2.2) ∧ (∀ GV : LV, GV.length = k.f.LN + 16 → b.1.1 (C.dl GV) = C.D (k.f.cjM [x0.1, x1.1, x2.1, x3.1] a.1.2.1 a.1.2.2.2 a.1.1 rc GV)) ∧
      ∃ r1 r2 F1 F2, a.2.2 = (j + 28, t.2.2 ++ [r1] ++ [r2]) ∧ b.2 = [F1, F2] ∧ C.Rr S r1 F1 ∧ C.Rr S r2 F2 := by
  obtain ⟨rfl, z⟩ := z
  have pw6 := fun y => pw_spec (C := C) y (show 0 < 6 by omega)
  simp only [secB, mbatchX, mqX, resid, PrePcsSections.assoc, IP.bind, chal_bind, gm_bind, gm_liftM, gm_pure, G.assoc, G.pure_bind, rv_eq, az_eq, dt0, dt1, ipm_eq, List.zipIdx, List.map_cons, List.map_nil]
  refine tr_ch fun mu => Tr.bind (mrounds (j := t.2.1) (H.sub t.2.1 ⟨by omega, by omega, (zero_add _).symm⟩) [] rfl ⟨(Z_pub 0).lin _, fun s x => ?_⟩) ?_
  · rw [ev_ipm s _ _ _ 6 (fun x m => by obtain ⟨i, a, rfl⟩ := List.getElem_of_mem m; exact List.getD_eq_getElem _ Mk.z a ▸ (c i a).1) (by simp), AV.sum_v, ev_z, add_zero]
    exact sum_congr rfl fun i m => by rw [AV.smul_v, (c i (mem_range.mp m)).2 s x, (pw6 mu).2 i (mem_range.mp m)]
  rintro ⟨⟨r, v⟩, _⟩ ⟨_, V⟩ ⟨rfl, l1, x, rfl⟩
  dsimp only at x l1
  refine tr_snd (n := 6) fun a l2 => ?_
  have b := fun i (u : i < 6) => (H.sub (t.2.1 + 22) (j' := t.2.1 + 22) (c := cnt 2 (adv 2 t (2 * 11))) (b := 6) ⟨by omega, by omega, (zero_add _).symm⟩).rr (l2 ▸ u) u (dK_enc a i)
  rw [dt_lin _ (by simp), G.pure_bind]
  refine tr_ch fun nu => tr_snd (n := 32) fun s ls => tr_raw (b := 0 + k.f.X) (n := 32) (π := fun w (i : Fin 32) => w (if 0 = 1 then 32 - 1 - i else i)) fun sg l3 w hw => tr_ret
    ⟨?_, fun GV l4 => ?_, _, _, _, _, Prod.ext (by simp [Mk.push, adv, l2]) rfl, rfl, .lin (by simp [fun i u => (b i u).1, (b 0 (by omega)).1.lin]) x.1 fun s c => ?_,
      .lin (fun _ m => by cases m) ((Z_pub _).add ((Z_pub 0).lin _)) fun u c => ?_⟩
  · simp only [v0, D_dot, List.map_map, Function.comp_def, D_sum, D_sc, D_fr, D_0, add_zero, dK_enc, zero_ne_one, if_false]
    rw [sum_idx fun y j => C.D y * ((s.zipIdx).map fun x => k.f.TF x.2 * C.D x.1 ^ 2 ^ j).sum, l3, sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [hw _ j.2, sum_idx fun y i => k.f.TF i * C.D y ^ 2 ^ (0 + j.1), ls]
    exact congrArg _ (sum_congr rfl fun i u => by rw [tf i (mem_range.mp u)]; simp)
  · have l5 : (GV.drop 6).length = k.f.LN + 10 := by simp [l4]
    simp only [cjM, zero_ne_one, if_false, List.nil_append]
    rw [D_dot, D_0, add_zero, List.map_map, sum_R, sum_range]
    refine sum_congr rfl fun j _ => ?_
    have e : tenE j (eqP (IndexMaps.pick 0 (C.dl r) [7, 6, 5, 2, 1, 0])) ((C.dl GV).take 6) = C.E j ([0, 1, 2, 5, 6, 7].map (g r)) GV := (tenE_take j _ _).trans (by simp [E, ee, dl, IndexMaps.pick, D_g])
    rw [e, show (C.dl GV).drop 6 = C.dl (GV.drop 6) from List.map_drop.symm]
    simp only [sum_range_succ, range_zero, sum_empty, p0, p1, h.w _ j.2 _ _ l.2.2 l5, k0.2 _ j.2 _ l5, k1.2 _ j.2 _ l5, k2.2 _ j.2 _ l5, k3.2 _ j.2 _ l5, hw _ j.2, Function.comp_def, Nat.reduceAdd,
      D_m, D_dot, D_mul, D_fr, List.zipIdx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceLT, (pw6 nu).2, D_0, D_1, mul_pow]
    ring1
  · simp only [AV.add_v, AV.sum_v, AV.smul_v, AV.c_v, sum_range_succ, range_zero, sum_empty, fun i u => (b i u).2 s c, Nat.reduceLT, Nat.reduceAdd, x.2 s c, List.nil_append, p0, p1, h.U _ _ _ _ l.1 l.2.1 l.2.2 l1,
      k0.1 _ l1, k1.1 _ l1, k2.1 _ l1, k3.1 _ l1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_mul, (pw6 mu).2, ev_lin (C := C) s (p := [(pb _, pb _)]) (by simp [Z_pub]), ev_pub]
    ring
  · rw [ev_add, ev_pub, ev_ipm u _ _ _ 6 (Z_mkM _ _ _) (by simp [(pw6 nu).1]), D_ip _ _ _ _ 32 (by omega), AV.add_v, AV.sum_v, AV.c_v, ev_z, D_0, List.map_nil, List.sum_nil, zero_add, add_zero, add_zero, add_comm]
    exact congrArg₂ _ (sum_congr rfl fun i t => by rw [dK_enc, pow_zero, pow_one]; exact congrArg (· * _) (((eqt_full (C := C) [g r 3, g r 4, g r 8, g r 9, g r 10]).2 i (mem_range.mp t)).trans (by simp [et, dl, IndexMaps.pick, D_g])).symm)
      (sum_congr rfl fun i t => by rw [AV.smul_v, (b i (mem_range.mp t)).2 u c, (pw6 nu).2 i (mem_range.mp t)])
theorem mfold_tr {ky P d v A0 j} {rs : ℕ → Val Q} {r0 r1 r2 : M} {t : MS} (nv' : (L ky).nv = nv) (fb : q.fb = 1) (z : t.2 = (j, [r0, r1, r2]) ∧ j + 14 ≤ N) (s0 : S (0, 0, 0))
    (p : ∀ i < q.np, C.Eta k.f (d.eta i) (P.1.getD i []) ∧ d.al i = C.D (g P.2.1 i) ∧ d.de i = C.D (g P.2.2 i)) (c : ∀ i < 3, C.Z (gm [r0, r1, r2] i) ∧ ∀ s, S s → rs i s.1 = C.ev s (gm [r0, r1, r2] i)) :
    C.Tr γ (k.secF q P v t) (mfoldX C.dK k.f.X sq (L ky) (C.c.rd (2 + k.f.X) (· 0)) j d A0 (C.D v) rs) fun a b => a.1.1.length = 7 ∧ b.1 = C.dl a.1.1 ++ [C.D a.1.2.2.2.1] ∧
      (∃ F : Val Q, (∀ s, S s → F s.1 = C.ev s a.1.2.1) ∧ b.2.1 = fun r => A0 (C.dl a.1.1 ++ r) + C.D a.1.2.2.2.1 * (F (eqT r) + F 0 - A0 (C.dl a.1.1 ++ r))) ∧
      b.2.2.1 = C.D (Fmt.quad a.1.2.1.p a.1.2.2.1 a.1.2.2.2.1) ∧ ∀ i < q.np, b.2.2.2 i = C.D (g a.1.2.2.2.2 i) := by
  obtain ⟨-, n2, -, -, -, n6⟩ := h.lv ky
  simp only [secF, mfoldX, gm_bind, gm_liftM, gm_pure, G.assoc, G.pure_bind, res_eq, fold_R, fb, n2, n6, nv', rv_eq, Mk.quad, dt2, show 4 + 2 * q.np = 2 * (2 + q.np) by omega]
  refine Tr.bind (tr_rep (I := fun i (a : (LV × M × LV) × MS) (b : List Q × Val Q × (ℕ → Q)) => a.1.1.length = i ∧ b.1 = C.dl a.1.1 ∧ (i ≤ 7 → C.Z a.1.2.1 ∧ (∀ s, S s → b.2.1 s.1 = C.ev s a.1.2.1) ∧
    (∀ u < q.np, b.2.2 u = C.D (g a.1.2.2 u)) ∧ a.2.2 = (j + 2 * i, [r0, r1, r2]))) ?_ 7 0 _ _ _ ⟨rfl, rfl, fun _ => ⟨Z_pub _, fun s _ => (ev_pub s v).symm, fun u l => (p u l).2.1, z.1⟩⟩) ?_
  · rintro _ ⟨⟨zs, u, al⟩, t⟩ ⟨_, U, bl⟩ ⟨rfl, rfl, e⟩
    dsimp only at e
    have fin : ∀ (c dd : LV) r (m : ℕ → Q), c.length = 2 → (∀ i < 2, m i = C.D (g c i)) → (∀ j < q.np, (if C.dl zs = [] then d.de j else m (2 + j)) = C.D (g dd j)) →
        (zs ++ [r]).length = zs.length + 1 ∧ C.dl zs ++ [C.D r] = C.dl (zs ++ [r]) ∧ (zs.length + 1 ≤ 7 → let x := dvM [(pb r, u + gm (k.mkM 2 t c) 1), (pb (fr r 1), gm (k.mkM 2 t c) 1)] (gm (k.mkM 2 t c) 0) []
          C.Z x ∧ (∀ s, S s → quad (U s.1) (pm nv sq (j + 2 * (C.dl zs).length) m s.1 0) (pm nv sq (j + 2 * (C.dl zs).length) m s.1 1) (C.D r) = C.ev s x) ∧ (∀ i < q.np,
          bl i + (C.D r - (d.eta i).getD (C.dl zs).length 0) * (if C.dl zs = [] then d.de i else m (2 + i)) = C.D (g ((ReferenceVerifier.R q.np).map fun i => dot [(r + g (P.1.getD i []) zs.length, g dd i)] (g al i)) i)) ∧
          (adv 2 t c.length).2 = (j + 2 * (zs.length + 1), [r0, r1, r2])) := fun c dd r m l a w => ⟨by simp, by simp [dl], fun o => by
      obtain ⟨e1, e2, e3, e4⟩ := e (by omega)
      have b := fun i (u : i < 2) => (H.sub (j + 2 * zs.length) (j' := j + 2 * zs.length) (c := cnt 2 t) (b := 2) ⟨by omega, by omega, by simp [cnt, e4]⟩).rr (l ▸ u) u (a i u)
      have b0 := b 0 two_pos; have b1 := b 1 one_lt_two
      refine ⟨b0.1.lin _, fun s x => ?_, fun i t => ?_, by simp [adv, e4, l]; omega⟩
      · rw [ev_lin s (by simp [e1.add b1.1, b1.1]), dl_len, e2 s x, show pm _ _ _ _ _ 0 = _ from b0.2 s x, show pm _ _ _ _ _ 1 = _ from b1.2 s x]; simp [quad, tw, CharTwo.sub_eq_add]; ring
      · rw [ReferenceVerifier.R, g_map _ t, w i t, dl_len, (p i t).1.1 _ (by omega), e3 i t, CharTwo.sub_eq_add]; simp; ring⟩
    cases zs with
    | nil =>
      refine tr_snd (n := 2) fun c l => ?_
      rw [if_pos List.length_nil, G.pure_bind]
      exact tr_ch fun r => tr_ret (fin c _ r _ l (fun _ _ => dK_enc _ _) fun j t => (p j t).2.2)
    | cons y zs => exact tr_snd2 fun c dd lc _ => tr_ch fun r => tr_ret (fin c dd r _ lc (fun i u => (dK_enc _ _).trans (by rw [g_left _ (by omega)])) fun j t => (dK_enc _ _).trans (by rw [← lc, g_app]))
  rintro ⟨⟨zs, u, al⟩, t1, _⟩ ⟨_, U, bl⟩ ⟨l, rfl, e⟩
  obtain ⟨e1, e2, e3, rfl⟩ := e le_rfl
  dsimp only at e1 e2 e3 l
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, show lg 3 = 2 by decide]
  refine tr_ch fun be => tr_snd2 fun m dd lc _ => tr_ch fun zm => ?_
  have key : ∀ s, S s → comb (C.D be) U 3 rs s.1 = C.ev s (dvM (((pw be (3 + 1)).tail.map pb).zip [r0, r1, r2]) u []) := fun s x => by
    rw [ev_ipm s _ _ _ 3 (by simpa using ⟨(c 0 (by omega)).1, (c 1 (by omega)).1, (c 2 (by omega)).1⟩) (by simp), comb, e2 s x]
    exact congrArg (· + _) (sum_congr rfl fun i m => by rw [(c i (mem_range.mp m)).2 s x, pw_tail _ _ (mem_range.mp m)])
  refine tr_ret ⟨l, rfl, ⟨_, key, rfl⟩, ?_, fun i t => ?_⟩
  · have k0 := key _ s0
    simp only [ev, zero_mul, add_zero] at k0
    dsimp only; rw [← D_quad, k0, dK_enc, dK_enc, g_left dd (show 0 < m.length by omega), g_left dd (show 1 < m.length by omega)]
  · simp only; rw [ReferenceVerifier.R, g_map _ t, (p i t).1.2.1, e3 i t, dK_enc, ← lc, g_app, CharTwo.sub_eq_add]; simp; ring
end Cx
end TowerProofs.ReferenceVerifier
