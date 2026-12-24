import TowerProofs.MaskedTopClients
import TowerProofs.TopComputableTerm
import TowerProofs.MaskedVerifier
/-! The masked TOP with true labels and evaluators, at the fixed format: safeMT. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV IndexMaps
section
variable {K Msg Cell S : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K) (s : Src K Cell) (X : ℕ) {n : ℕ} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ)
def mptreeX (kt kp : ℕ → ℕ) : ℕ → List K → AV K n → IP Msg Cell ((List K × AV K n) × List (AV K n))
  | 0, x, v => .ret ((x, v), [])
  | k + 1, x, v => (roundsL (1 + X + 64) (s.ch 1) (fun _ => 4) (fun rs v m r => let M := M sw (kt k + 2 * rs.length) (dK m); v + x.getD rs.length 0 • (M 0 + M 1) + r • (M 0 + r • M 1)) x.length [] v).bind fun r => send 4 fun m =>
      resid (r.2 + mul sw sp (kp k) (dK m) 0 1) <| chalL (X + 64) (s.ch 0) fun t => mptreeX kt kp k (r.1 ++ [t]) (M sw (kp k) (dK m) 0 + t • (M sw (kp k) (dK m) 0 + M sw (kp k) (dK m) 1))
def mtailGX (pn no : ℕ) (e : SlotE K) (k : ℕ) (om : Ev K) (rp : List K) (κ : Ev K) (v : AV K n) : IP Msg Cell (((ClX K × List K) × AV K n) × List (AV K n)) :=
  (roundsL (2 + X + 64) (s.ch 2) (fun _ => 6) (fun rs v m r => let M := M sw (k + 3 * rs.length) (dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) pn [] v).bind fun r => send 8 fun m =>
  let M := fun i => if i < 2 then AV.c (dK m i) else M sw (k + 3 * pn - 2) (dK m) i
  resid (r.2 + (om r.1 • (AV.c (dK m 0 * dK m 1) + M 2) + κ r.1 • M 3)) <| chalL (1 + X + 128) (s.chv 1 2) fun t =>
  (mqX dK s X sw (k + 3 * pn + 2) no (AV.sum (2 ^ 2) fun i => eqT (List.ofFn t) i • M i)).bind fun c => .ret (((⟨0, e.F (List.ofFn t) r.1 c.1, e.w c.1 rp, e.pb c.1 rp⟩, c.1), c.2), [])
def mpostX (ln pn no : ℕ) (e : SlotE K) (w0 w1 : List K) (o0 o1 κ : Ev K) (b : K) (v : AV K n) : IP Msg Cell (((ClX K × List K) × AV K n) × List (AV K n)) :=
  (roundsL (2 + X + 64) (s.ch 2) (fun _ => 6) (fun rs v m r => let M := M sw (4 + 3 * rs.length) (dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) ln [] v).bind fun r =>
  mtailGX dK s X sw pn no e (4 + 3 * ln) (fun p => ee 0 w0 r.1 * o0 p + b * ee 0 w1 r.1 * o1 p) r.1 (fun p => ee 0 w0 r.1 * κ p) r.2
namespace MkT
variable {P : Slot K} (Z : MkT K Cell P) (ns : ℕ → ℕ) (e : PlE K) (g : SlotE K) (om : List K → Ev K) (w1 : List K → ℕ → Ev K) (nv : ℕ) (xg xc : List K → List K) (TF : ℕ → K)
def midX (L : ℕ → K × K) : IP Msg Cell ((Ev K × K) × List (AV K nv)) :=
  (chalL 0 Z.top fun t => mlayersX dK s X Z.sw Z.sp Z.ni ns e Z.kl 3 (List.ofFn t) (c 0)).bind fun l => chalL 0 Z.c0 fun f =>
  (mptreeX dK s X Z.sw Z.sp Z.kt Z.kp (P.ln + Z.lb) [] (c (∏ i ∈ range (2 ^ (P.ln + Z.lb)), (f 0 + (L i).1 + f 1 * (L i).2)))).bind fun t => send 8 fun u => check ((l.2 ++ t.2).length + 5 ≤ Z.nr) <| chalL 0 Z.c1 fun b =>
  let r := (l.2 ++ t.2).length; let F : AV K P.n := AV.sum (r + 5) fun i => b.1.1 ^ (i + 1) • if i < r then (l.2 ++ t.2).getD i (c 0) else if i < r + 4 then (l.1 (i - r)).2 else t.1.2 + c (f 0)
  bindR (mpostX dK s X Z.sq P.ln P.n P.no g (List.ofFn b.2) (t.1.1.take P.ln) (om (List.ofFn b.1.2)) (tenE 0 (swT Z.a (t.1.1.drop P.ln) (f 1))) (fun p => F.1 (eqT p) + F.1 0) (b.1.1 ^ (r + 5))
    (c (F.1 0) + AV.sum (r + 5) fun i => b.1.1 ^ (i + 1) • if i < r then c 0 else if i < r + 4 then M Z.sq 0 (dK u) (i - r) else c 0)) fun y =>
  mbatchX dK s X Z.sq xg xc TF Z.k3 6 (fun i => if i = 0 then y.2 else if i = 1 then c 0 else M Z.sq 0 (dK u) (i - 2))
    fun i => if i = 0 then y.1.1 else if i = 1 then ⟨0, fun _ => 0, w1 y.1.2, fun _ => 0⟩ else (l.1 (i - 2)).1
def VX (g : S → SlotE K) (dL : S → ℕ → K × K) (L0 L1 : LvX K Cell S) (Lr : List (LvX K Cell S)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  L0.comX dK fun D => .commit 1 <| .read 1 0 fun x => .send 28 fun _ => ((Z.midX dK s X ns e (g x) om w1 L0.nv xg xc TF (dL x)).bind fun b => check (b.2.length ≤ 3) (.ret b)).andThen fun b =>
    ((mfoldX dK X Z.sq L0 Z.cb2 Z.k4 D b.1.1 b.1.2 fun i => (b.2.getD i (c 0)).1).andThen fun a => L1.comX dK fun D' => L0.qryX 0 D a.1 (fun r => a.2.1 (r.drop 8)) a.2.2.1 a.2.2.2 fun A v =>
      (opnX dK s X Lr L1 2 3 D' A v).bind fun o => .ret (a.1 :: o.1, o.2)).bind fun o => .ret (x, o)
end MkT
variable [Fintype Cell] {dK s X sw sp}
theorem mptreeX_sim {kt kp} : ∀ k x (v : AV K n), Sim (RR fun a b => a = b ∧ a.1.length = x.length + k) (mptreeX dK s X sw sp kt kp k x v) (mptree dK s sw sp kt kp k x v)
  | 0, _, _ => sim_ret ⟨⟨rfl, rfl⟩, rfl⟩
  | k + 1, x, v => by
    rw [mptreeX, mptree]
    exact sim_rounds fun r l => sim_send fun _ => sim_resid rfl (sim_chal fun t => by simpa [l, add_assoc, add_comm 1] using mptreeX_sim k (r.1 ++ [t]) _)
theorem MkT.vx_sim {P : Slot K} {Z : MkT K Cell P} {N : Core K Msg Cell S} {dX dL e om w1 ε} {g : S → SlotE K} (pn : P.n = Z.a + (Z.lb + 1)) (he : e.Exact N.Y Z.ni Z.fi N.nJ)
    (hg : ∀ x, (g x).Exact P (dX x) N.nJ) (ho : ∀ ν, ν.length = P.n → Ext P.n (om ν) fun p => ∑ q ∈ range (2 ^ P.n), eqT ν q * Z.Mx q p)
    (hw : ∀ r j, r.length = P.no → Ext N.nJ (w1 r j) fun J => Z.w1 r J ^ 2 ^ j) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6)
    {L0 L1 : LvX K Cell S} {Lr} (e0 : N.L0 = L0.toLv) (R8 : L0.R = 8 ∧ 7 + L0.nv = 6 + N.nJ) (hL : ∀ L ∈ L0 :: L1 :: Lr, L.Exact) (ch : Chain ε L0.toLv ((L1 :: Lr).map (·.toLv))) :
    OSim (Z.VX N.dK N.s X N.Y.ns e om w1 N.sp.xg N.sp.xc N.TF g dL L0 L1 Lr) (Z.V N dX dL L1.toLv (Lr.map (·.toLv))) := by
  obtain ⟨dK, s, _, sp, TF, _, Y, _, _, _, nJ, _, _⟩ := N
  subst e0; unfold MkT.VX MkT.V mopn
  refine LvX.com_sim (hL L0 (by simp)) fun D hD => osim_stmt fun x => osim_skip (Sim.andThen (R := RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2)
    (Sim.bind (R := RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2) ?_ fun a b y => sim_check (y.2 ▸ id) fun _ => sim_ret y) fun a b y => OSim.bind (Sim.andThen (R := fun a b => a.1.length = 8 ∧ Ext L0.nv a.2.1 b.2.1 ∧ a.1 = b.1 ∧ a.2.2 = b.2.2) ?_ ?_) _)
  · unfold MkT.midX MkT.mid
    refine (sim_chal fun t => mlayersX_sim he 3 _ _).bind fun l l' y => sim_chal fun f => (mptreeX_sim _ _ _).bind ?_
    rintro ⟨a, ar⟩ ⟨_, _⟩ ⟨⟨rfl, z⟩, rfl⟩
    simp only [← y.2, ← fun j => (y.1 j).2]
    refine sim_send fun u => sim_check id fun _ => sim_chal fun b => Sim.bindR (R := fun a b => a.1.1.Rep nJ 0 b.1.1.U b.1.1.w b.1.1.pb ∧ a.1.2.length = P.no ∧ a.1.2 = b.1.2 ∧ a.2 = b.2) ?_ fun t t' w => ?_
    · unfold mpostX Slot.mpost mtailGX Slot.mtailG mqX mq
      exact sim_rounds fun v hv => sim_rounds fun r hr => sim_send fun _ => sim_resid (by
        simp only [ee]; rw [mle_lin, mle_cmul, ho _ (by simp) _ hr, eqP_ext 0 (by simp [hv]), eqP_ext 0 (by simp at z; simp [hv, z]), tenE_eq 0 _ _ (by simp at z; simp [swT, eqP, hr, z, pn]), cfx _ _ hr]; simp only [pow_zero, pow_one])
        (sim_chal fun _ => sim_rounds fun _ hc => sim_ret ⟨⟨⟨rfl, (hg x).F _ _ _ (by simp) hr hc, fun j => (hg x).w _ _ j hc hv, (hg x).pb _ _ hc hv⟩, hc, rfl, rfl⟩, rfl⟩)
    · rw [← w.2.2.1, ← w.2.2.2]
      refine mbatchX_sim hx fun k => ?_
      split_ifs; exacts [⟨w.1, rfl⟩, ⟨⟨rfl, fun r _ => by simp [mle_eq, ip], fun j => hw _ j w.2.1, fun r _ => by simp [mle_eq, ip]⟩, rfl⟩, ⟨(y.1 _).1, rfl⟩]
  · unfold mfoldX mfold; rw [← y.2, ← y.1.2]
    refine (sim_inv (by congr!) (fun s => Aff L0.nv s.1) (fun _ _ _ r i => i.quad (Aff.pm _ _ _ _ _) (Aff.pm _ _ _ _ _) r) 7 [] _ (Aff.const _ _)).bind ?_
    rintro t _ ⟨rfl, l, i⟩
    refine sim_chal fun be => sim_send fun _ => sim_chal fun z => sim_ret ⟨by simp [l], fun r hr => ?_, rfl, rfl⟩
    have := cf_ext ((Aff.sum (range 3) fun j => (a.2.getD j (c 0)).2.cmul (be ^ (j + 1))).add i) r hr
    simp only [CharTwo.sub_eq_add, y.1.1 (t.1 ++ r) (by have := R8.2; simp [l, hr]; omega), mle, mle_add, folds_append]
    exact congrArg _ (((mle_cmul r z _).trans (congrArg _ ((mle_add _ _ _).trans (congrArg (· + _) this.symm)))).symm)
  · rintro ⟨z, B, v⟩ ⟨_, B', _⟩ ⟨l, eB, rfl, rfl⟩
    have fo : ∀ z : List K, z.length = 8 → folds z (fun i => B' (i / 2 ^ 8)) = B' := fun z l => funext fun i => by
      have := mle_cmul z (B' i) fun _ => 1
      rw [mle_one, mul_one, mle_eq, ip] at this
      rw [folds_eq, ← this]; exact sum_congr rfl fun j m => by rw [l] at m ⊢; have := mem_range.mp m; congr 2; omega
    refine LvX.com_sim (hL L1 (by simp)) fun D' hD' => ?_
    have := LvX.qry_sim (l := 0) (v := v.1) (al := v.2) (A := fun r => B (r.drop 8)) (A' := fun i => B' (i / 2 ^ 8)) (hL L0 (by simp)) hD (l.trans R8.1.symm) (fun r hr => by
      rw [R8.1] at hr; rw [mle, ← List.take_append_drop 8 r, folds_append, fo _ (by simp; omega), List.take_append_drop]; exact eB _ (by simp; omega))
      fun A A' v e => (opn_sim (dK := dK) (s := s) (X := X) Lr L1 (fun a m => hL a (List.mem_cons_of_mem _ m)) ch.2.2.2 (l := 2) (n := 3) (v := v) hD' (ch.2.1 ▸ e)).bind fun o => .ret (z :: o.1, o.2)
    rwa [fo _ l] at this
theorem wKo_ext {o g C H ub nJ} (sh : ∀ a al U, blk g a al U + o = blk g a al (U + 4)) {c rp : List K} (j) (hc : c.length = 10 + ub) (hr : rp.length = g) (n : 9 + g ≤ nJ) : Ext nJ (wKm g C H ub c rp j) fun J =>
    push (range (2 ^ (10 + ub)) ×ˢ range (2 ^ g)) (fun y => eqT c y.1 * eqT rp y.2) (fun y => (plK g C H ub y.2 y.1).map (· + o)) J ^ 2 ^ j := fun p l => by
  rw [← push_ext _ _ _ _ _ p l, wKm, ← ee_sum j hr (by simp; omega), ← ee_sum j (n := 9) (by simp; omega) rfl, ← sum_et rp hr fun x i => x ^ 2 ^ j * eqT _ i,
    ← sum_et (c.take 9) (by simp; omega) fun x i => x ^ 2 ^ j * eqT _ i, ← sum_et (c.drop 9) (by simp; omega) fun x i => x ^ 2 ^ j * (unit C H 0 (4 * C) i).elim 0 _]
  have := sum_app (c.take 9) (c.drop 9) (m := 9) (n := ub + 1) (by simp; omega) fun x i => ∑ k ∈ range (2 ^ g), (x * eqT rp k) ^ 2 ^ j * rd1 nJ (eqT p) ((plK g C H ub k i).map (· + o))
  rw [List.take_append_drop, show 9 + (ub + 1) = 10 + ub by omega] at this
  simp only [sum_product, this, mul_sum, sum_mul]
  refine sum_congr rfl fun y m => sum_congr rfl fun x k => sum_congr rfl fun a _ => ?_
  rw [rd1_eq l, plK, pow_add 2 9, ← Nat.div_div_eq_div_mul, show 512 = 2 ^ 9 by norm_num, (dm (mem_range.mp k) y).1, (dm (mem_range.mp k) y).2, ← brev_top _ _ (mem_range.mp m)]
  cases unit C H 0 (4 * C) (brev (ub + 1) y) with
  | none => simp
  | some U => simp only [Option.map_some, Option.elim_some]; rw [sh, blk_eq _ _ (by omega) (brev_lt 9 _) (brev_lt _ _)]; ring
theorem wEo_eq {o g neu} (sh : ∀ a al U, blk g a al U + o = blk g a al (U + 4)) {re b p : List K} (j) {a} (ha : a < 512) (hg : g ≤ re.length) (hn : neu ≤ 2 ^ (re.length - g)) (hb : b.length ≤ 2) (l : 11 + g ≤ p.length) :
    ∑ s ∈ range (2 ^ b.length), ∑ E ∈ range (2 ^ re.length), (eqT b s * et re E) ^ 2 ^ j *
      ((if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev b.length s)) else none).map (· + o)).elim 0 (eqT p) = eqT (ic p) a * wEm g neu re b j p := by
  have := fun F => sum_app (re.drop (re.length - g)).reverse (re.take (re.length - g)).reverse (m := g) (n := re.length - g) (by simp; omega) F
  rw [← List.reverse_append, List.take_append_drop, Nat.add_sub_cancel' hg] at this
  rw [wEm, ← ee_sum j (n := g) (by simp; omega) (by simp; omega), ← sum_et b rfl fun x i => x ^ 2 ^ j * eqT _ i]
  simp only [mul_sum, sum_mul]; rw [sum_comm (s := range neu)]
  refine sum_congr rfl fun s _ => (this fun x E => (eqT b s * x) ^ 2 ^ j * ((if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev b.length s)) else none).map (· + o)).elim 0 (eqT p)).trans ?_
  rw [← sum_subset (range_mono hn) fun u _ m => sum_eq_zero fun x k => by rw [(dm (mem_range.mp k) u).2, if_neg (mt mem_range.mpr m)]; simp]
  refine sum_congr rfl fun u m => sum_congr rfl fun x k => ?_
  have e := eqT_add ((p.drop (9 + g)).take 2) ((p.drop (9 + g)).drop 2) (n := 2) (by simp; omega) ((brev_lt b.length s).trans_le (Nat.pow_le_pow_right two_pos hb)) (u + 1)
  rw [List.take_append_drop, List.drop_drop, show 9 + g + 2 = 11 + g by omega] at e
  rw [(dm (mem_range.mp k) u).1, (dm (mem_range.mp k) u).2, if_pos (mem_range.mp m), Option.map_some, Option.elim_some, sh, blk_eq _ _ (by omega) ha (mem_range.mp k), show 4 * u + brev b.length s + 4 = brev b.length s + 2 ^ 2 * (u + 1) by ring, e]
  simp only [et]; ring
theorem wPo_ext {o g ne neu nt nJ l} (sh : ∀ a al U, blk g a al U + o = blk g a al (U + 4)) {r b : List K} (j) (hr : r.length = 9 + nt) (hb : b.length = ns l) (h : 4 ≤ ne ∧ nt ≤ ne ∧ g ≤ nt ∧ neu ≤ 2 ^ (nt - g) ∧ 11 + g ≤ nJ) :
    Ext nJ (wPm g neu nt r b j) fun J => push (range (2 ^ ns l) ×ˢ range (2 ^ (9 + nt))) (fun x => eqT b x.1 * eqT r x.2)
      (fun x => (plL g ne neu l (fiP ne (9 + nt) x.2).1 (fiP ne (9 + nt) x.2).2.1 (fiP ne (9 + nt) x.2).2.2 x.1).map (· + o)) J ^ 2 ^ j := fun p e => by
  obtain ⟨k, rfl⟩ : ∃ k, ne = k + 4 := ⟨ne - 4, by omega⟩
  have lr : ((r.drop 3).take nt).length = nt := by simp; omega
  rw [← push_ext _ _ _ _ _ p e, wPm, ← ee_sum j (n := 9) (by simp; omega) rfl]
  simp only [sum_product, plL, fiP, Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.mod_add_div, rd1_eq e, show 9 + nt - 6 = 3 + nt by omega,
    eN_inv ((brev_lt nt _).trans_le (Nat.pow_le_pow_right two_pos h.2.1))]
  rw [sum_congr rfl fun s _ => sum_fi hr fun v a E => (eqT b s * v) ^ 2 ^ j * ((if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev (ns l) s)) else none).map (· + o)).elim 0 (eqT p), sum_comm, sum_mul]
  refine sum_congr rfl fun a m => ?_
  have w := wEo_eq (g := g) (neu := neu) sh (re := (r.drop 3).take nt) (b := b) (p := p) j (mem_range.mp m) (by omega) (lr.symm ▸ h.2.2.2.1) (hb ▸ ns_le l) (by omega)
  rw [lr, hb] at w
  rw [mul_assoc, ← w]; simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end
namespace ReferenceVerifier
open WeightExact Fmt
attribute [local irreducible] instFintypeQ
section
variable (o : ℕ)
def soS (P : Slot Q) : Slot Q := { P with pl := fun j c => (P.pl j c).map (· + o) }
def soY (Y : Sys Q) : Sys Q := { Y with pl := fun l i d e s => (Y.pl l i d e s).map (· + o) }
def soW (n : ℕ) (W : T2 Q) : T2 Q := fun J => rd n W (some (J + o))
theorem rd_so (n) (W : T2 Q) (x u) : rd n W (x.map (· + o)) u = rd n (soW o n W) x u := by
  cases x with
  | none => rfl
  | some J => simp only [Option.map_some, rd, soW]; split_ifs <;> first | rfl | omega
theorem low_so (Y n W) : ∀ l, (soY o Y).low n W l = Y.low n (soW o n W) l
  | 0 => rfl
  | l + 1 => by
    have : (soY o Y).wv n W l = Y.wv n (soW o n W) l := by funext _ _ _ _; exact rd_so ..
    funext i d e x; simp only [Sys.low, Sys.form, this, low_so Y n W l]; rfl
theorem val_so (P x n W j) : (soS o P).val ((soS o P).env x n W j) = P.val (P.env x n (soW o n W) j) := by
  rw [show (soS o P).env x n W j = P.env x n (soW o n W) j by funext _ _; exact congrArg (· + _) (rd_so ..)]; funext k p; rw [Slot.val_eq, Slot.val_eq]; rfl
end
variable {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK un : Msg → ℕ → Q) (f : Fmt) (P : SlotProgramsModel.Prog) (TB : T2 Q) (D : Pads) (lb : ℕ)
def ktT (k : ℕ) : ℕ := klp f 0 + 2 * (9 + f.NT) + 33 + (f.gg + lb - 1 - k) * (f.gg + lb - 2 - k)
def kpT (k : ℕ) : ℕ := 4096 + 2 * (f.gg + lb - 1 - k)
def nrT : ℕ := max f.sp (12 + f.gg + lb)
/-- the mask block -/
def bmT : ℕ := 2 ^ f.gg * (f.nU - 1)
noncomputable def mkT : MkT Q Cell (soS (2048 * 2 ^ f.gg) ((kl f).slot P.z12)) where
  ni := 9 + f.NT
  a := f.sp - 1 - lb
  lb := lb
  k3 := 26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu
  k4 := 54 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu
  nr := nrT f lb
  fi I := fiP f.NE (9 + f.NT) (tau (3 + f.NT) I)
  sw i := brev f.sp (D.lw i)
  sp i j := brev f.sp (D.lp i j)
  sq i := 256 * bmT f + i
  kl := klp f
  kt := ktT f lb
  kp := kpT f lb
  Mx := (kl f).MT P
  w1 r := push (range 128) (fun a => et (r.take 9) (384 + a)) fun a => some (blk 0 (384 + a) 0 (bmT f))
  top := c.rd (5 + f.X) fun w i => w i
  c0 := c.rd (f.gg + lb + f.X) fun w i => w i
  c1 := c.rd (lg (f.gg + nrT f lb) + f.X) fun w => ((w (f.sp + f.gg), fun i => w i), fun i => w (f.sp + i))
  cb2 := c.rd (2 + f.X) (· 0)
structure GoodT (q u : Lv) (r : List Lv) (p v : LvC) (s : List LvC) : Prop where
  lv : p.ok = true ∧ (p.mn = 1 ∧ p.md = p.n) ∧ 10 ≤ p.nv ∧ Num f q p.X p.R p.nv p.n p.k p.t p.gq p.gf ∧ p.R = 8 ∧ p.nv = f.LN + 9 ∧ Up f p.k p.nv (u :: r) (v :: s)
  two : p.n + (p.D + 4 + ∑ h ∈ range p.R, max 1 (p.th.getD h 1)) * (p.d + 1) ≤ 2 ^ p.gf * (p.d + 1)
  ok : f.CB = cbQ ∧ (kl f).OK P.z12 (clms f TB) TB
  num : lb + 1 ≤ f.sp ∧ f.X ≤ 12 ∧ f.sp + f.gg ≤ 30 ∧ f.NT ≤ 10 ∧ lg (f.gg + nrT f lb) ≤ 64 ∧ P.cls.getD 12 0 % 2 ^ 12 = 0 ∧ P.cls.getD 12 0 ≤ P.cls.getD 11 0 ∧ P.cls.getD 12 0 ≤ P.cls.getD 0 0
  x : GoodX f P.z12
  lf : (∀ l < 4, Leaf f P.z12 D (klp f l + 2 * (9 + f.NT + 13)) (klp f l + 2 * (9 + f.NT + 13) + 1)) ∧ ∀ j < f.gg + lb, Leaf f P.z12 D (kpT f lb j) (kpT f lb j + 1)
/-- the masked TOP; un decodes a column (sealed under a key sent before, or not) -/
noncomputable def VMT (q u : Lv) (r : List Lv) (p v : LvC) (s : List LvC) := (mkT c f P D lb).VX dK (c.src f.X) f.X IndexMaps.ns (plM f P.z12).rot (KL.omS (kl f) P) (w1s (bmT f)) (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ
  (fun x => slotM f P.z12 TB (words dK f x)) (fun x i => (dK x (2 * i), dK x (2 * i + 1))) (lvM c un f q p) (c.lvU v (u.lk + lg u.nco) fun m => decQ f 1 v.R (dK m)) (lvs c dK f 2 r s)
variable {c f P TB D lb}
theorem leaf_errT {A o P} (h : (kl f).OK P A TB) {i j} (l : Leaf f P D i j) {ρ} (z : ∀ q < 2 ^ f.sp, P.cls.getD 0 0 ≤ q → (soS o ((kl f).slot P)).err ((soS o ((kl f).slot P)).val ρ) (brev f.sp q) = 0) :
    AV.err f.sp (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) ((soS o ((kl f).slot P)).val ρ 3) i j = 0 := by
  obtain ⟨a, b, d, q, q1, q2, e, e'⟩ := l
  have ql : q < 2 ^ f.sp := q2.trans_le h.cls.1
  have rq := (KL.row_eq h (s := 0) q1 q2 12 le_rfl (by omega)).2
  have := z _ ql q1
  unfold Slot.err at this
  change ∑ p ∈ range (2 ^ f.sp), _ = _ at this
  rw [sum_eq_single (brev f.sp q) (fun p m n => if_neg fun y => n ?_) (fun n => absurd (mem_range.mpr (brev_lt _ _)) n), if_pos ⟨by simpa [soS, KL.slot, kl, brev_brev ql] using q2, rfl⟩] at this
  · simp only [AV.err, trunc, brev_lt, if_true, Slot.val_eq, soS, KL.slot, kl, brev_brev ql, brev_brev a, brev_brev b, brev_brev d, e, CharTwo.sub_eq_add] at this ⊢
    rcases e' with e' | e' <;> simp only [e'] at this <;> linear_combination this
  · simp only [soS, KL.slot, kl, brev_brev ql, rq, decide_eq_true_eq, pow_zero, Nat.div_one, mul_one] at y m
    replace y := And.intro (of_decide_eq_true y.1) y.2
    obtain ⟨t, k, b1, b2⟩ := KL.cls_ex h y.1
    have r2 := KL.row_eq h b1 b2 12 le_rfl (by omega)
    have := Nat.div_mul_le_self (brev f.sp p) (2 ^ t)
    have := (KL.row_eq h (s := 0) (show P.cls.getD 0 0 ≤ brev f.sp p by omega) y.1 12 le_rfl (by omega)).2
    rw [← brev_brev (mem_range.mp m)]; congr 1; rw [y.2, pow_zero, Nat.div_one, mul_one] at this; exact this.symm
variable {q u r p v s} (h : GoodT f P TB D lb q u r p v s) (m : 4096 ≤ c.n)
include h
theorem neuT : f.C ≤ 2 ^ (f.NT - f.gg) ∧ f.gg ≤ f.NT := ⟨by rw [NT, Nat.add_sub_cancel, show f.neu = f.C from h.x.fit.e.2.2.2.2.2.1]; exact le_lg _, Nat.le_add_left _ _⟩
include m
theorem lvT_ok : (lvM c un f q p).toLv.OK (1 / 2 ^ (128 + f.X)) (fun h => (max 1 (p.th.getD h 1) : ℕ) / 2 ^ 128) ∧ Draw (1 / 2 ^ (128 + f.X))
    ((((2 ^ (q.lk + lg q.nco) : ℕ) : ℝ) / (p.d + 1) + p.D + 2) / Fintype.card Q + ∑ h ∈ range 8, ((max 1 (p.th.getD h 1) : ℕ) : ℝ) / 2 ^ 128 + 2 / Fintype.card Q) (c.rd (p.gf + p.X) (· 0)) := by
  obtain ⟨a, b, d, e, R8, nv, up⟩ := h.lv
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, fa, fb⟩ := e.fit m
  have n := h.num; have hs := c.src_ok n.2.1 (show 64 ≤ c.n by omega); have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  have pin := c.draw (π := fun w (a : Fin 14) => ((fun i : Fin (8 + 8) => w (pix p.nv i + (8 + p.nv) * a)), fun i : Fin (p.nv - 10) => w (17 + i + (8 + p.nv) * a)))
    (fun x : Fin 14 × (Fin (8 + 8) ⊕ Fin (p.nv - 10)) => x.2.elim (fun i : Fin (8 + 8) => pix p.nv i) (fun i : Fin (p.nv - 10) => 17 + i.1) + (8 + p.nv) * x.1)
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _)) (fun _ => rfl) (by
      rintro ⟨a, i | i⟩ ⟨b, j | j⟩ e <;> simp only [Sum.elim_inl, Sum.elim_inr, pix] at e <;> (try split_ifs at e) <;> have := Coin.ix (by omega) (by omega) e <;> first | omega | (congr <;> omega))
    (by rintro ⟨a, i | i⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, pix] <;> have := Nat.mul_le_mul (R8 ▸ f9) a.2.le <;> (try split_ifs) <;> omega) f8 (by positivity) (Coin.df _ _)
  have o := Lv.ok_of_cert card_Q p a (lvM c un f q p).toLv ⟨R8.symm, e', f1.symm, rfl, rfl, rfl, rfl, rfl⟩ (Nat.succ_ne_zero _) (rs_dist cantorQ (Nat.pow_le_pow_right two_pos f3) (e'.symm ▸ f5))
    (fun η k (l : k < 14) => by simp [lvM, Coin.lv, etaC, l]; omega) (psQ_len f6) (fun h l g s z => kill_C (np := 14) (R := 8) (a := 8) (b := p.nv - 10) (w := om cbQ)
      (fun a x b y => om_inj cantorQ 5 (by norm_num) a (by simp at x; omega) b (by simp at y; omega)) (e'.symm ▸ f5) l (by rw [card_Q]; omega) s z)
    (fun a l I i => by rw [b.1, b.2, f1, Nat.cast_one, mul_one_div]; exact psQ_pr f6 ⟨f2, f3⟩ a l I i) f4 pin (c.one (by omega) f8 (by positivity) (Coin.df _ _)) (c.dq ⟨f6, by omega, f7, fa⟩)
  rw [← e.1]
  refine ⟨o, c.one (by omega) f8 (by positivity) (le_trans ?_ (Coin.df p.gf p.X))⟩
  have := h.two; rw [R8, f1] at this
  rw [card_Q, Nat.cast_pow 2 128, Nat.cast_ofNat, ← sum_div, ← add_div, ← add_div]; gcongr
  rw [add_assoc, add_assoc, add_assoc, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
  exact le_of_eq_of_le (by push_cast; ring) ((Nat.cast_le (α := ℝ)).mpr this |>.trans (by push_cast; rfl))
theorem mkT_ok (L0) : (mkT c f P D lb).OK (c.core f.X dK (soY (2048 * 2 ^ f.gg) ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))) (1 / 2 ^ (128 + f.X)) := by
  set N := c.core f.X dK (soY (2048 * 2 ^ f.gg) ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))
  have n := h.num; have hs := c.src_ok n.2.1 (show 64 ≤ c.n by omega); have ne4 : 4 ≤ f.NE := h.ok.2.ne.1
  have d0 := c.draw (g := f.gg + lb + f.X) (π := fun w (i : Fin 2) => w i) (fun i : Fin 2 => i.1) (Equiv.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity) (Coin.dd (f.gg + lb) _ (a := (2 ^ (f.gg + lb) : ℕ)) (by norm_num))
  have d1 := c.draw (g := lg (f.gg + nrT f lb) + f.X) (π := fun w => ((w (f.sp + f.gg), fun i : Fin f.sp => w i), fun i : Fin f.gg => w (f.sp + i))) (Sum.elim (Sum.elim (fun _ : Unit => f.sp + f.gg) fun i : Fin f.sp => i.1) fun i : Fin f.gg => f.sp + i)
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.funUnique _ _).prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))) (fun _ => rfl)
    (by rintro ((a | a) | a) ((b | b) | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | rfl | omega | (congr; omega)) (by rintro ((a | a) | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
    (by omega) (by positivity) (Coin.dd _ _ (a := nrT f lb + f.gg) (by exact_mod_cast (Nat.add_comm _ _).trans_le (le_lg (f.gg + nrT f lb))))
  have d3 := c.one (g := 2 + f.X) (by omega) (by omega) (by positivity) (Coin.dd 2 _ (a := (3 : ℕ)) (by norm_num))
  refine ⟨⟨by show f.sp = f.sp - 1 - lb + (lb + 1); omega, le_max_left _ _⟩, ⟨by convert d0 <;> rfl, d1, d3⟩, fun ρ z => ?_, fun W w => ?_⟩
  · have k := fun i j (l : Leaf f P.z12 D i j) => leaf_errT (ρ := ρ) (o := 2048 * 2 ^ f.gg) h.ok.2 l fun q a b => Eq.trans (sum_congr rfl fun p _ => by
      rw [z12_cls, if_neg (by omega)] at b
      simp only [mkT, KL.MT]; rw [show brev (kl f).n (brev f.sp q) = q from brev_brev a, if_neg (show ¬ (_ ∧ _ / 2 ^ 12 = _) by omega), sub_zero, ite_mul, one_mul, zero_mul]; exact if_congr Iff.rfl rfl rfl) (z _ (brev_lt f.sp q))
    refine ⟨fun l => ?_, fun j l => k _ _ (h.lf.2 j l)⟩
    by_cases y : l < 4
    · exact k _ _ (h.lf.1 l y)
    · have := k _ _ (h.lf.1 3 (by norm_num))
      rwa [show klp f 3 = klp f l by simp [klp, show 3 - l = 0 by omega]; omega] at this
  · have su : ∀ {u}, (∃ I < 2 ^ (9 + f.NT), fiP f.NE (9 + f.NT) I = u) → ∃ I < 2 ^ (9 + f.NT), fiP f.NE (9 + f.NT) (tau (3 + f.NT) I) = u := fun ⟨I, l, e⟩ => by
      have a : I / 2 ^ (3 + f.NT) < 2 ^ 6 := Nat.div_lt_of_lt_mul (by rwa [← pow_add, show 3 + f.NT + 6 = 9 + f.NT by omega])
      have b := Nat.mod_lt I (Nat.two_pow_pos (3 + f.NT))
      exact ⟨I / 2 ^ (3 + f.NT) + 2 ^ 6 * (I % 2 ^ (3 + f.NT)), by rw [show 9 + f.NT = 6 + (3 + f.NT) by omega, pow_add 2 6]; omega, by rw [tau, (dm a _).1, (dm a _).2, Nat.mod_add_div, e]⟩
    refine Sys.plain_safe' id hs (fun l i a d b y m z => su (Coin.fiP_surj ne4 i a d b y m (by_contra fun q => z ?_))) ?_ w
    · have dead : ¬ eN f.NE y / 2 ^ f.gg < f.C := fun t => q (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity)).mp t) ((Nat.mul_le_mul_right _ (neuT h).1).trans (by rw [← pow_add, Nat.sub_add_cancel (neuT h).2])))
      have ct : P.ct.size ≤ 128 * f.C := h.ok.2.ct
      have w : ∀ l, N.Y.wv N.nJ W l i d y = 0 ∧ N.Y.ct l i d y = 0 := fun l => ⟨funext fun _ => by simp only [N, Coin.core, soY, Sys.wv, KL.sys, n4, kl, if_neg dead]; rfl, funext fun u => by
        simp only [N, Coin.core, soY, KL.sys, n4, kl]; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; split_ifs <;> simp [Rows.plane, toK]⟩
      clear z
      induction l with
      | zero => rfl
      | succ l ih => funext u; simp only [Sys.low, Sys.form, w, ih, TowerProofs.ip, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
    · have := c.draw (g := 5 + f.X) (π := fun w (i : Fin (9 + f.NT + 13)) => w i) (fun i : Fin (9 + f.NT + 13) => i.1) (Equiv.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity)
        (Coin.dd 5 _ (a := (9 + f.NT + 13 : ℕ)) (by exact_mod_cast (by omega : 9 + f.NT + 13 ≤ 2 ^ 5)))
      exact this
theorem safeMT : IOP.Safe (1 / 2 ^ (128 + f.X)) (fun T o => let N := c.core f.X dK (soY (2048 * 2 ^ f.gg) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) []
    (T[1]?.bind fun t => t 0) = some o.1 ∧ Coin.TopR (kl f) P lb (pubV f (words dK f o.1)) (fun i => (dK o.1 (2 * i), dK o.1 (2 * i + 1)))
      ((kl f).cl (soW (2048 * 2 ^ f.gg) (f.LN + 10) (N.bits (lo (ext T o.2.2 ((lvs c dK f 1 (u :: r) (v :: s)).map (·.toLv)) N.L0 0 2 o.2.1)))))) (VMT c dK un f P TB D lb q u r p v s) [] := by
  have n := h.num; have l := h.lv; have g := h.x; have z := g.fit.n; have nt := g.nt; have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  dsimp only [kl] at z
  have sh : ∀ a al U, blk f.gg a al U + 2048 * 2 ^ f.gg = blk f.gg a al (U + 4) := fun a al U => by unfold blk; ring
  have o := lvs_ok dK m 1 (u :: r) (v :: s) (lvM c un f q p).toLv (by show Up f p.k (8 + 2 + (p.nv - 10)) _ _; rw [e']; exact l.2.2.2.2.2.2)
  have d : 2 ^ 12 ∣ P.cls.getD 12 0 ∧ _ := ⟨Nat.dvd_of_mod_eq_zero n.2.2.2.2.2.1, n.2.2.2.2.2.2.1⟩
  have k := mkT_ok dK h m (lvM c un f q p); have o' := lvT_ok un h m
  have R8 : (lvM c un f q p).R = 8 ∧ 7 + (lvM c un f q p).nv = 6 + (f.LN + 10) := ⟨rfl, by show 7 + (8 + 2 + (p.nv - 10)) = _; omega⟩
  have ex : (plM f P.z12).Exact (soY (2048 * 2 ^ f.gg) ((kl f).sys P)) (9 + f.NT) (fiP f.NE (9 + f.NT)) (f.LN + 10) :=
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ j a b => wPo_ext sh j a b ⟨h.ok.2.ne.1, nt, (neuT h).2, (neuT h).1, by omega⟩⟩
  have sim := MkT.vx_sim (X := f.X) (Z := mkT c f P D lb) (N := c.core f.X dK (soY (2048 * 2 ^ f.gg) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) []) (dX := fun x => (kl f).x (pubV f (words dK f x)))
    (dL := fun x i => (dK x (2 * i), dK x (2 * i + 1))) (w1 := w1s (bmT f)) (g := fun x => slotM f P.z12 TB (words dK f x)) k.n.1 ex.rot
    (fun x => have k := slotE_exact (words dK f x) h.ok.2 ⟨z.1, by show 9 + f.gg ≤ f.LN + 10; omega, z.2.2.2.2⟩ g.up g.run fun q m => ⟨(g.fit.k.2.2.2 q m).1, (g.fit.k.2.2.2 q m).2.1⟩
      ⟨k.1.om, k.1.F, fun _ _ j a b => wKo_ext sh j a b (by show _ ≤ f.LN + 10; omega), k.1.pb⟩) (fun _ => KL.omT_ext h.ok.2 d z.1 g.up)
    (fun r j (a : r.length = 10 + lg f.nu) => w1_ext j (by omega) (by show _ ≤ f.LN + 10; omega)) (fun _ _ => rfl) rfl R8
    (List.forall_mem_cons.mpr ⟨⟨fun x k => ge_ext _ _ _ _ (k.trans_le (Nat.pow_le_pow_right two_pos (l.2.2.2.1.fit m).2.2.1)), fun η k (l : k < 14) => by simp [lvM, Coin.lv, etaC, l]; omega⟩, o.2⟩) o.1
  refine IOP.Safe.mono le_rfl (fun T a _ y => ⟨y.1, fun al t => KL.joinT _ h.ok.2 d (fun _ _ => rd_bit (fun _ _ => Coin.cdQ_ok.1 _ _) _ _) t ?_ ?_, y.2.2.2.trans (Multiset.map_congr rfl fun J t => ?_)⟩)
    (sim _ _ _ (MkT.sound _ _ k (c.src_ok n.2.1 (by omega)) ⟨tfQ_indep, Coin.cdQ_ok⟩ o'.1 R8 o'.2 (rs_fix cantorQ _ _ _)
      (fun t ρ l => ⟨by simp [Coin.core, lvM, Coin.lv], by simp only [Coin.core, lvM, Coin.lv, if_pos l]; exact decQ_fix f h.ok.1 7 _ _⟩) o.1))
  · have := y.2.1; simp only [Coin.core, Sys.Rows, low_so] at this; exact this
  · have := y.2.2.1 _ (brev_lt _ al); rw [val_so] at this; exact this
  · refine Eq.trans ?_ (KL.pair_eq _ h.ok.2 (fun _ _ => rd_bit (fun _ _ => Coin.cdQ_ok.1 _ _) _ _) k.n.1 (mem_range.mp t))
    rw [Slot.pair, val_so]; rfl
#print axioms safeMT
end ReferenceVerifier
end TowerProofs
