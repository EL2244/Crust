import TowerProofs.ListPhaseLift
import TowerProofs.MaskedTopFixedFormat
/-! The masked top (mask, any unit shift, fixed runs, lift) with true labels and evaluators, at the concrete format: safeML. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV IndexMaps
structure CmX (K : Type) where
  c : List K
  (o κ : Ev K)
section
variable {K Msg Cell S : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K) (s : Src K Cell) (X : ℕ) {n : ℕ} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ)
def CmX.Rep (ln n : ℕ) (a : CmX K) (b : Cm K) : Prop := a.c = b.c ∧ a.c.length = ln ∧ Ext n a.o b.o ∧ Ext n a.κ b.κ
def mpostGX (ln pn no : ℕ) (e : SlotE K) (t : ℕ) (b : ℕ → K) (m : ℕ → CmX K) (v : AV K n) : IP Msg Cell (((ClX K × List K) × AV K n) × List (AV K n)) :=
  (roundsL (2 + X + 64) (s.ch 2) (fun _ => 6) (fun rs v m r => let M := M sw (4 + 3 * rs.length) (dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) ln [] v).bind fun r =>
  mtailGX dK s X sw pn no e (4 + 3 * ln) (fun p => ∑ k ∈ range t, b k * ee 0 (m k).c r.1 * (m k).o p) r.1 (fun p => ∑ k ∈ range t, b k * ee 0 (m k).c r.1 * (m k).κ p) r.2
def mliftX (ln a lb la : ℕ) (L T : ℕ → K × K) (c0 : Cell → Option (K × (Fin (ln + lb) → K))) (k1 : ℕ) (kt kp : ℕ → ℕ) : IP Msg Cell ((ℕ → CmX K × AV K n) × List (AV K n)) :=
  chalL 0 c0 fun c => send 2 fun y => (mqX dK s X sw (k1 + 1) la (M sw k1 (dK y) 0)).bind fun q => send 2 fun w =>
  resid (q.2 + mle q.1 (fun i => (T i).1 + c.1 * (T i).2) • M sw (k1 + 1 + 2 * la) (dK w) 0) <| bindR (mptreeX dK s X sw sp kt kp 4 (List.ofFn c.2) (M sw (k1 + 1 + 2 * la) (dK w) 0)) fun t =>
  let E := fun e => (⟨(List.ofFn c.2).take ln, tenE 0 (swT (a + 2) ((List.ofFn c.2).drop ln ++ [e]) c.1), fun _ => 0⟩ : CmX K)
  .ret (fun k => if k = 0 then (E 0, AV.c (mle (List.ofFn c.2) fun J => (L J).1 + c.1 * (L J).2)) else if k = 1 then (E 1, M sw k1 (dK y) 0) else
    (⟨t.1.take ln, fun _ => 0, ee 0 (List.replicate a 0 ++ t.1.drop ln)⟩, t.2 + AV.c (mle (t.1.drop (ln + lb)) fun w => kc la q.1 (brev 4 w))), [])
namespace MkG
variable {P : Slot K} (Z : MkG K Cell P) (ns : ℕ → ℕ) (e : PlE K) (g : SlotE K) (om : List K → Ev K) (w1 : List K → ℕ → Ev K) (nv : ℕ) (xg xc : List K → List K) (TF : ℕ → K)
def midX (pre : IP Msg Cell ((ℕ → CmX K × AV K P.n) × List (AV K P.n))) : IP Msg Cell ((Ev K × K) × List (AV K nv)) :=
  (chalL 0 Z.top fun t => mlayersX dK s X Z.sw Z.sp Z.ni ns e Z.kl 3 (List.ofFn t) (c 0)).bind fun l => pre.bind fun t => send 8 fun u => check ((l.2 ++ t.2).length + 4 + Z.nc ≤ Z.nr) <| chalL 0 Z.c1 fun b =>
  let r := (l.2 ++ t.2).length; let F : AV K P.n := AV.sum (r + 4 + Z.nc) fun i => b.1.1 ^ (i + 1) • if i < r then (l.2 ++ t.2).getD i (c 0) else if i < r + 4 then (l.1 (i - r)).2 else (t.1 (i - (r + 4))).2
  bindR (mpostGX dK s X Z.sq P.ln P.n P.no g (Z.nc + 1) (fun k => if k < Z.nc then b.1.1 ^ (r + 4 + k + 1) else 1)
    (fun k => if k < Z.nc then (t.1 k).1 else ⟨List.ofFn b.2, om (List.ofFn b.1.2), fun p => F.1 (eqT p) + F.1 0⟩)
    (c (F.1 0) + AV.sum (r + 4 + Z.nc) fun i => b.1.1 ^ (i + 1) • if i < r then c 0 else if i < r + 4 then M Z.sq 0 (dK u) (i - r) else c 0)) fun y =>
  mbatchX dK s X Z.sq xg xc TF Z.k3 6 (fun i => if i = 0 then y.2 else if i = 1 then c 0 else M Z.sq 0 (dK u) (i - 2))
    fun i => if i = 0 then y.1.1 else if i = 1 then ⟨0, fun _ => 0, w1 y.1.2, fun _ => 0⟩ else (l.1 (i - 2)).1
def VX (g : S → SlotE K) (pre : S → IP Msg Cell ((ℕ → CmX K × AV K P.n) × List (AV K P.n))) (L0 L1 : LvX K Cell S) (Lr : List (LvX K Cell S)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  L0.comX dK fun D => .commit 1 <| .read 1 0 fun x => .send 28 fun _ => ((Z.midX dK s X ns e (g x) om w1 L0.nv xg xc TF (pre x)).bind fun b => check (b.2.length ≤ 3) (.ret b)).andThen fun b =>
    ((mfoldX dK X Z.sq L0 Z.cb2 Z.k4 D b.1.1 b.1.2 fun i => (b.2.getD i (c 0)).1).andThen fun a => L1.comX dK fun D' => L0.qryX 0 D a.1 (fun r => a.2.1 (r.drop 8)) a.2.2.1 a.2.2.2 fun A v =>
      (opnX dK s X Lr L1 2 3 D' A v).bind fun o => .ret (a.1 :: o.1, o.2)).bind fun o => .ret (x, o)
end MkG
def wKh (g C H ub h : ℕ) (c rp : List K) (j : ℕ) (p : List K) : K := ee j rp.reverse ((p.drop 9).take g) * ee j (c.take 9).reverse (ic p) *
  ∑ u ∈ range (2 ^ (ub + 1)), et (c.drop 9) u ^ 2 ^ j * (unit C H 0 (4 * C) u).elim 0 fun U => eqT (p.drop (9 + g)) (U + h)
def wEh (g neu h : ℕ) (re b : List K) (j : ℕ) (p : List K) : K := ee j (re.drop (re.length - g)).reverse ((p.drop 9).take g) *
  ∑ s ∈ range (2 ^ b.length), ∑ u ∈ range neu, (et b s * et (re.take (re.length - g)) u) ^ 2 ^ j * eqT (p.drop (9 + g)) (4 * u + s + h)
def wPh (g neu nt h : ℕ) (r b : List K) (j : ℕ) (p : List K) : K := ee j (r.drop (3 + nt) ++ r.take 3).reverse (ic p) * wEh g neu h ((r.drop 3).take nt) b j p
variable [Fintype Cell] {dK s X sw sp}
theorem ext0 : Ext n (fun _ : List K => 0) 0 := fun r _ => by simp [mle_eq, ip]
theorem ee_ext {a : List K} (l : a.length = n) : Ext n (ee 0 a) (eqT a) := fun r h => by simpa [ee] using eqP_ext 0 (h.trans l.symm)
theorem mliftX_sim {P : Slot K} {a lb la L T c0 k1 kt kp} (e : P.n = a + (lb + 4)) : Sim (RR fun x y => ∀ k, (x k).1.Rep P.ln P.n (y k).1 ∧ (x k).2 = (y k).2)
    (mliftX (n := n) dK s X sw sp P.ln a lb la L T c0 k1 kt kp) (P.mlift a lb la L T dK s c0 sw sp k1 kt kp) := by
  unfold mliftX Slot.mlift mqX mq
  refine sim_chal fun c => sim_send fun y => sim_rounds fun q _ => sim_send fun w => sim_resid rfl ((mptreeX_sim _ _ _).bindR ?_)
  rintro t _ ⟨rfl, l⟩
  have E : ∀ b, CmX.Rep P.ln P.n ⟨(List.ofFn c.2).take P.ln, tenE 0 (swT (a + 2) ((List.ofFn c.2).drop P.ln ++ [b]) c.1), fun _ => 0⟩ (P.cmE a (List.ofFn c.2) c.1 b) := fun b =>
    ⟨rfl, by simp, fun r h => by simpa [Slot.cmE] using tenE_eq 0 _ r (by simp [swT, eqP, h, e]; omega), ext0⟩
  refine sim_ret ⟨fun k => ?_, rfl⟩
  dsimp only; split_ifs; exacts [⟨E 0, rfl⟩, ⟨E 1, rfl⟩, ⟨⟨rfl, by simp [l]; omega, ext0, ee_ext (by simp [l, e]; omega)⟩, rfl⟩]
theorem mpostGX_sim {P : Slot K} {e : SlotE K} {x nJ t b m m'} {v : AV K n} (he : e.Exact P x nJ) (h : ∀ k, (m k).Rep P.ln P.n (m' k)) :
    Sim (RR fun a b => a.1.1.Rep nJ 0 b.1.1.U b.1.1.w b.1.1.pb ∧ a.1.2.length = P.no ∧ a.1.2 = b.1.2 ∧ a.2 = b.2) (mpostGX dK s X sw P.ln P.n P.no e t b m v) (P.mpostG dK s sw x t b m' v) := by
  unfold mpostGX Slot.mpostG mtailGX Slot.mtailG mqX mq
  exact sim_rounds fun v hv => sim_rounds fun r hr => sim_send fun _ => sim_resid (by
    simp only [mle.eq_1 r.1, folds_sum, ee_ext (h _).2.1 _ hv, (h _).2.2.1 _ hr, (h _).2.2.2 _ hr, ← (h _).1])
    (sim_chal fun _ => sim_rounds fun _ hc => sim_ret ⟨⟨⟨rfl, he.F _ _ _ (by simp) hr hc, fun j => he.w _ _ j hc hv, he.pb _ _ hc hv⟩, hc, rfl, rfl⟩, rfl⟩)
theorem MkG.vx_sim {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX pre pre' e om w1 ε} {g : S → SlotE K} (he : e.Exact N.Y Z.ni Z.fi N.nJ)
    (hp : ∀ x, Sim (RR fun x y => ∀ k, (x k).1.Rep P.ln P.n (y k).1 ∧ (x k).2 = (y k).2) (pre x) (pre' x))
    (hg : ∀ x, (g x).Exact P (dX x) N.nJ) (ho : ∀ ν, ν.length = P.n → Ext P.n (om ν) fun p => ∑ q ∈ range (2 ^ P.n), eqT ν q * Z.Mx q p)
    (hw : ∀ r j, r.length = P.no → Ext N.nJ (w1 r j) fun J => Z.w1 r J ^ 2 ^ j) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6)
    {L0 L1 : LvX K Cell S} {Lr} (e0 : N.L0 = L0.toLv) (R8 : L0.R = 8 ∧ 7 + L0.nv = 6 + N.nJ) (hL : ∀ L ∈ L0 :: L1 :: Lr, L.Exact) (ch : Chain ε L0.toLv ((L1 :: Lr).map (·.toLv))) :
    OSim (Z.VX N.dK N.s X N.Y.ns e om w1 N.sp.xg N.sp.xc N.TF g pre L0 L1 Lr) (Z.V N dX pre' L1.toLv (Lr.map (·.toLv))) := by
  obtain ⟨dK, s, _, sp, TF, _, Y, _, _, _, nJ, _, _⟩ := N
  subst e0; unfold MkG.VX MkG.V mopn
  refine LvX.com_sim (hL L0 (by simp)) fun D hD => osim_stmt fun x => osim_skip (Sim.andThen (R := RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2)
    (Sim.bind (R := RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2) ?_ fun a b y => sim_check (y.2 ▸ id) fun _ => sim_ret y) fun a b y => OSim.bind (Sim.andThen (R := fun a b => a.1.length = 8 ∧ Ext L0.nv a.2.1 b.2.1 ∧ a.1 = b.1 ∧ a.2.2 = b.2.2) ?_ ?_) _)
  · unfold MkG.midX MkG.mid
    refine (sim_chal fun t => mlayersX_sim he 3 _ _).bind fun l l' y => (hp x).bind fun a a' z => ?_
    simp only [← y.2, ← z.2, ← fun j => (y.1 j).2, ← fun j => (z.1 j).2]
    refine sim_send fun u => sim_check id fun _ => sim_chal fun b => (mpostGX_sim (hg x) fun k => ?_).bindR fun t t' w => ?_
    · split_ifs; exacts [(z.1 k).1, ⟨rfl, by simp, ho _ (by simp), cfx _⟩]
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
theorem wKh_ext {o h g C H ub nJ} (sh : ∀ a al U, blk g a al U + o = blk g a al (U + h)) {c rp : List K} (j) (hc : c.length = 10 + ub) (hr : rp.length = g) (n : 9 + g ≤ nJ) : Ext nJ (wKh g C H ub h c rp j) fun J =>
    push (range (2 ^ (10 + ub)) ×ˢ range (2 ^ g)) (fun y => eqT c y.1 * eqT rp y.2) (fun y => (plK g C H ub y.2 y.1).map (· + o)) J ^ 2 ^ j := fun p l => by
  rw [← push_ext _ _ _ _ _ p l, wKh, ← ee_sum j hr (by simp; omega), ← ee_sum j (n := 9) (by simp; omega) rfl, ← sum_et rp hr fun x i => x ^ 2 ^ j * eqT _ i,
    ← sum_et (c.take 9) (by simp; omega) fun x i => x ^ 2 ^ j * eqT _ i, ← sum_et (c.drop 9) (by simp; omega) fun x i => x ^ 2 ^ j * (unit C H 0 (4 * C) i).elim 0 _]
  have := sum_app (c.take 9) (c.drop 9) (m := 9) (n := ub + 1) (by simp; omega) fun x i => ∑ k ∈ range (2 ^ g), (x * eqT rp k) ^ 2 ^ j * rd1 nJ (eqT p) ((plK g C H ub k i).map (· + o))
  rw [List.take_append_drop, show 9 + (ub + 1) = 10 + ub by omega] at this
  simp only [sum_product, this, mul_sum, sum_mul]
  refine sum_congr rfl fun y m => sum_congr rfl fun x k => sum_congr rfl fun a _ => ?_
  rw [rd1_eq l, plK, pow_add 2 9, ← Nat.div_div_eq_div_mul, show 512 = 2 ^ 9 by norm_num, (dm (mem_range.mp k) y).1, (dm (mem_range.mp k) y).2, ← brev_top _ _ (mem_range.mp m)]
  cases unit C H 0 (4 * C) (brev (ub + 1) y) with
  | none => simp
  | some U => simp only [Option.map_some, Option.elim_some]; rw [sh, blk_eq _ _ (by omega) (brev_lt 9 _) (brev_lt _ _)]; ring
theorem wEh_eq {o h g neu} (sh : ∀ a al U, blk g a al U + o = blk g a al (U + h)) {re b p : List K} (j) {a} (ha : a < 512) (hg : g ≤ re.length) (hn : neu ≤ 2 ^ (re.length - g)) (_ : b.length ≤ 2) (l : 11 + g ≤ p.length) :
    ∑ s ∈ range (2 ^ b.length), ∑ E ∈ range (2 ^ re.length), (eqT b s * et re E) ^ 2 ^ j *
      ((if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev b.length s)) else none).map (· + o)).elim 0 (eqT p) = eqT (ic p) a * wEh g neu h re b j p := by
  have := fun F => sum_app (re.drop (re.length - g)).reverse (re.take (re.length - g)).reverse (m := g) (n := re.length - g) (by simp; omega) F
  rw [← List.reverse_append, List.take_append_drop, Nat.add_sub_cancel' hg] at this
  rw [wEh, ← ee_sum j (n := g) (by simp; omega) (by simp; omega), ← sum_et b rfl fun x i => ∑ u ∈ range neu, (x * et (re.take (re.length - g)) u) ^ 2 ^ j * eqT _ (4 * u + i + h)]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => (this fun x E => (eqT b s * x) ^ 2 ^ j * ((if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev b.length s)) else none).map (· + o)).elim 0 (eqT p)).trans ?_
  rw [← sum_subset (range_mono hn) fun u _ m => sum_eq_zero fun x k => by rw [(dm (mem_range.mp k) u).2, if_neg (mt mem_range.mpr m)]; simp]
  refine sum_congr rfl fun u m => sum_congr rfl fun x k => ?_
  rw [(dm (mem_range.mp k) u).1, (dm (mem_range.mp k) u).2, if_pos (mem_range.mp m), Option.map_some, Option.elim_some, sh, blk_eq _ _ (by omega) ha (mem_range.mp k)]
  simp only [et]; ring
theorem wPh_ext {o z g ne neu nt nJ l} (sh : ∀ a al U, blk g a al U + o = blk g a al (U + z)) {r b : List K} (j) (hr : r.length = 9 + nt) (hb : b.length = ns l) (h : 4 ≤ ne ∧ nt ≤ ne ∧ g ≤ nt ∧ neu ≤ 2 ^ (nt - g) ∧ 11 + g ≤ nJ) :
    Ext nJ (wPh g neu nt z r b j) fun J => push (range (2 ^ ns l) ×ˢ range (2 ^ (9 + nt))) (fun x => eqT b x.1 * eqT r x.2)
      (fun x => (plL g ne neu l (fiP ne (9 + nt) x.2).1 (fiP ne (9 + nt) x.2).2.1 (fiP ne (9 + nt) x.2).2.2 x.1).map (· + o)) J ^ 2 ^ j := fun p e => by
  obtain ⟨k, rfl⟩ : ∃ k, ne = k + 4 := ⟨ne - 4, by omega⟩
  have lr : ((r.drop 3).take nt).length = nt := by simp; omega
  rw [← push_ext _ _ _ _ _ p e, wPh, ← ee_sum j (n := 9) (by simp; omega) rfl]
  simp only [sum_product, plL, fiP, Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.mod_add_div, rd1_eq e, show 9 + nt - 6 = 3 + nt by omega,
    eN_inv ((brev_lt nt _).trans_le (Nat.pow_le_pow_right two_pos h.2.1))]
  rw [sum_congr rfl fun s _ => sum_fi hr fun v a E => (eqT b s * v) ^ 2 ^ j * ((if E / 2 ^ g < neu then some (blk g a (E % 2 ^ g) (4 * (E / 2 ^ g) + brev (ns l) s)) else none).map (· + o)).elim 0 (eqT p), sum_comm, sum_mul]
  refine sum_congr rfl fun a m => ?_
  have w := wEh_eq (g := g) (neu := neu) sh (re := (r.drop 3).take nt) (b := b) (p := p) j (mem_range.mp m) (by omega) (lr.symm ▸ h.2.2.2.1) (hb ▸ ns_le l) (by omega)
  rw [lr, hb] at w
  rw [mul_assoc, ← w]; simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end
attribute [local irreducible] instFintypeQ
namespace KL
open SlotProgramsModel Rows
/-- item i of a client: listed words, anchor words against the table T -/
def Item (P : SlotProgramsModel.Prog) (la : ℕ) (T : ℕ → Q × Q) (w : ℕ → Q) (i : ℕ) (y : Q × Q) : Prop := let X := fun t => P.fv w P.sx (16 * i + brev 4 (brev 4 t)); let r := (List.range la).map X
  y = (gv P w (4 * i), gv P w (4 * i + 1)) ∧ (gv P w (4 * i + 2), gv P w (4 * i + 3)) = rest la X • (mle r fun a => (T (brev la a)).1, mle r fun a => (T (brev la a)).2)
theorem lift_eq {L : KL} {P : SlotProgramsModel.Prog} {A TB W} (pub) (h : L.OK P.z12 A TB) (hW : ∀ J u, Bit (W J u)) {a lb la} {l T : ℕ → Q × Q} (n : L.n = a + (lb + 4))
    (y : (L.slot P.z12).Lift (fun j => (L.slot P.z12).val ((L.slot P.z12).env (L.x pub) L.nJ W j)) a lb la (fun J => l (brev (L.g + lb) J)) fun i => T (brev la i)) {al i} (u : al < 2 ^ L.g) (v : i < 2 ^ lb) :
    Item P la T (wd (L.cl W al) (pub al)) i (l (2 ^ lb * al + i)) := by
  have a1 := brev_lt L.g al; have a2 := brev_lt lb i
  have k : ∀ {b m} k w, L.n = b + (lb + m) → w < 2 ^ m → (L.slot P.z12).val ((L.slot P.z12).env (L.x pub) L.nJ W (brev L.g al)) k (2 ^ b * (brev lb i + 2 ^ lb * w)) = P.z12.fv (wd (L.cl W al) (pub al)) (sel P.z12 k) (2 ^ m * i + brev m w) := fun {b m} k w e t => by
    have z : brev L.n (2 ^ b * (brev lb i + 2 ^ lb * w)) = 2 ^ m * i + brev m w := by
      rw [e, ProgramTables.brev_add, Nat.mul_mod_right, brev_zero, Nat.mul_div_cancel_left _ (by positivity), ProgramTables.brev_add, (dm a2 w).1, (dm a2 w).2, brev_brev v, mul_zero, zero_add]
    rw [← z, ← val_eq pub h hW u k (brev_lt _ _), brev_brev (by rw [e, pow_add, pow_add]; exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity))]
  have g : ∀ w < 2 ^ 2, Slot.G ((L.slot P.z12).val ((L.slot P.z12).env (L.x pub) L.nJ W (brev L.g al))) (2 ^ (a + 2) * (brev lb i + 2 ^ lb * w)) = gv P (wd (L.cl W al) (pub al)) (4 * i + brev 2 w) := fun w t => by
    rw [Slot.G, k 0 w (by omega) t, k 1 w (by omega) t, k 2 w (by omega) t]; rfl
  obtain ⟨y1, y2⟩ := y (brev L.g al + 2 ^ L.g * brev lb i) (by show _ < 2 ^ (L.g + lb); rw [pow_add]; nlinarith)
  have x : (L.slot P.z12).xw (fun j => (L.slot P.z12).val ((L.slot P.z12).env (L.x pub) L.nJ W j)) a lb (brev L.g al + 2 ^ L.g * brev lb i) = fun t => P.fv (wd (L.cl W al) (pub al)) P.sx (16 * i + brev 4 (brev 4 t)) :=
    funext fun t => by rw [Slot.xw, show (L.slot P.z12).ln = L.g from rfl, (dm a1 _).1, (dm a1 _).2]; exact k 3 _ n (brev_lt _ _)
  rw [Slot.anc, x] at y2
  simp only [Slot.pr2, show (L.slot P.z12).ln = L.g from rfl, pow_add 2 L.g, add_assoc (brev L.g al), ← mul_add (2 ^ L.g), dm a1, ProgramTables.brev_add, brev_brev u, brev_brev v] at y1 y2
  exact ⟨y1.trans (Prod.ext (g 0 (by omega)) (g 2 (by omega))), Eq.trans (Prod.ext ((g 1 (by omega)).symm.trans (by rw [mul_one])) ((g 3 (by omega)).symm.trans (by rw [show 2 ^ lb * 3 = 2 ^ lb + 2 ^ (lb + 1) by omega, add_assoc]))) y2⟩
end KL
namespace ReferenceVerifier
open WeightExact Fmt
variable {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK un : Msg → ℕ → Q) (f : Fmt) (P : SlotProgramsModel.Prog) (TB : T2 Q) (D : Pads) (lb la : ℕ)
/-- units below the program's -/
def shU : ℕ := f.nU - 1 - (4 * f.C + f.H)
def shO : ℕ := 512 * 2 ^ f.gg * shU f
def k1L : ℕ := klp f 0 + 2 * (9 + f.NT) + 33
def ktL (k : ℕ) : ℕ := k1L f + 2 + 2 * la + (3 - k) * (2 * (f.gg + lb) + (2 - k))
noncomputable def mkL : MkG Q Cell (soS (shO f) ((kl f).slot P.z12)) := let Z := mkT c f P D 4
  { Z with nc := 3, nr := max f.sp 19, c1 := c.rd (lg (f.gg + max f.sp 19) + f.X) fun w => ((w (f.sp + f.gg), fun i => w i), fun i => w (f.sp + i)) }
noncomputable def plH : PlE Q := { plE (kl f) P f.NT with w := fun _ => wPh f.gg f.C f.NT (shU f) }
noncomputable def slotH (S : List Q) : SlotE Q := { slotE f (kl f) P TB S with w := wKh f.gg f.C f.H (lg f.nu) (shU f) }
/-- pair i of a statement; the list comes first, then the anchors -/
def prS (x : Msg) (i : ℕ) : Q × Q := (dK x (2 * i), dK x (2 * i + 1))
noncomputable def preL (x : Msg) := mliftX (n := f.sp) dK (c.src f.X) f.X (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) f.gg (f.sp - 4 - lb) lb la (fun J => prS dK x (brev (f.gg + lb) J)) (fun i => prS dK x (2 ^ (f.gg + lb) + brev la i))
  (c.rd (5 + f.X) fun w => (w (f.gg + lb), fun i => w i)) (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
noncomputable def VML (q u : Lv) (r : List Lv) (p v : LvC) (s : List LvC) := (mkL c f P D).VX dK (c.src f.X) f.X IndexMaps.ns (plH f P.z12).rot (KL.omS (kl f) P) (w1s (bmT f)) (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ
  (fun x => slotH f P.z12 TB (words dK f x)) (preL c dK f D lb la) (lvM c un f q p) (c.lvU v (u.lk + lg u.nco) fun m => decQ f 1 v.R (dK m)) (lvs c dK f 2 r s)
variable {c f P TB D lb la} {q u r p v s} (h : GoodT f P TB D 4 q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp 19) ≤ 64) (m : 4096 ≤ c.n)
include h y m
theorem mkL_ok (L0) (L T : Msg → ℕ → Q × Q) : (mkL c f P D).OK (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg)))
    (fun x => (soS (shO f) ((kl f).slot P.z12)).mlift (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) (c.rd (5 + f.X) fun w => (w (f.gg + lb), fun i => w i)) (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k))
    (fun x V => (soS (shO f) ((kl f).slot P.z12)).Lift V (f.sp - 4 - lb) lb la (L x) (T x)) (1 / 2 ^ (128 + f.X)) := by
  set N := c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))
  have n := h.num; have hs := c.src_ok n.2.1 (show 64 ≤ c.n by omega); have ne4 : 4 ≤ f.NE := h.ok.2.ne.1
  have d0 := c.draw (g := 5 + f.X) (π := fun w => (w (f.gg + lb), fun i : Fin (f.gg + lb) => w i)) (Sum.elim (fun _ : Unit => f.gg + lb) fun i : Fin (f.gg + lb) => i.1)
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.funUnique _ _).prodCongr (Equiv.refl _))) (fun _ => rfl)
    (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | rfl | omega | (congr; omega)) (by rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
    (by omega) (by positivity) (Coin.dd 5 _ (a := 1 + (f.gg + lb : ℕ)) (by exact_mod_cast (by omega : 1 + (f.gg + lb) ≤ 2 ^ 5)))
  have d1 := c.draw (g := lg (f.gg + (max f.sp 19 : ℕ)) + f.X) (π := fun w => ((w (f.sp + f.gg), fun i : Fin f.sp => w i), fun i : Fin f.gg => w (f.sp + i))) (Sum.elim (Sum.elim (fun _ : Unit => f.sp + f.gg) fun i : Fin f.sp => i.1) fun i : Fin f.gg => f.sp + i)
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.funUnique _ _).prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))) (fun _ => rfl)
    (by rintro ((a | a) | a) ((b | b) | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | rfl | omega | (congr; omega)) (by rintro ((a | a) | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
    (by omega) (by positivity) (Coin.dd _ _ (a := (max f.sp 19 : ℕ) + f.gg) (by exact_mod_cast (Nat.add_comm _ _).trans_le (le_lg (f.gg + (max f.sp 19 : ℕ)))))
  have d3 := c.one (g := 2 + f.X) (by omega) (by omega) (by positivity) (Coin.dd 2 _ (a := (3 : ℕ)) (by norm_num))
  have k := fun ρ (z : ∀ q < 2 ^ f.sp, (soS (shO f) ((kl f).slot P.z12)).Rg ((kl f).MT P q) ((soS (shO f) ((kl f).slot P.z12)).val ρ) = 0) i j (l : Leaf f P.z12 D i j) => leaf_errT (ρ := ρ) (o := shO f) h.ok.2 l fun q a b => Eq.trans (sum_congr rfl fun p _ => by
      rw [z12_cls, if_neg (by omega)] at b
      simp only [KL.MT]; rw [show brev (kl f).n (brev f.sp q) = q from brev_brev a, if_neg (show ¬ (_ ∧ _ / 2 ^ 12 = _) by omega), sub_zero, ite_mul, one_mul, zero_mul]; exact if_congr Iff.rfl rfl rfl) (z _ (brev_lt f.sp q))
  refine ⟨le_max_left _ _, ⟨d1, d3⟩, fun ρ z l => ?_, fun W w => ?_, fun x ρ z w => Slot.mlift_safe _ dK (by show f.sp = _; omega) hs y.2.1 d0 (fun j l => k _ z _ _ (h.lf.2 _ (by omega))) w⟩
  · by_cases y : l < 4
    · exact k _ z _ _ (h.lf.1 l y)
    · have := k _ z _ _ (h.lf.1 3 (by norm_num))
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
/-- every client meets the rows of P; item i of client al holds the pair 2^lb al + i of the statement, and its anchor words are read from the table -/
theorem safeML : IOP.Safe (1 / 2 ^ (128 + f.X)) (fun T o => let N := c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) []
    let W := (kl f).cl (soW (shO f) (f.LN + 10) (N.bits (lo (ext T o.2.2 ((lvs c dK f 1 (u :: r) (v :: s)).map (·.toLv)) N.L0 0 2 o.2.1))))
    (T[1]?.bind fun t => t 0) = some o.1 ∧ ∀ al < 2 ^ f.gg, let w := SlotProgramsModel.wd (W al) (pubV f (words dK f o.1) al)
      ((∀ c d, P.ct[SlotProgramsModel.ctq P.inb c]? = some d → Rows.NPlaneb ((W al).cal c) d) ∧ P.Sat w) ∧ ∀ i < 2 ^ lb, KL.Item P la (fun a => prS dK o.1 (2 ^ (f.gg + lb) + a)) w i (prS dK o.1 (2 ^ lb * al + i))) (VML c dK un f P TB D lb la q u r p v s) [] := by
  have n := h.num; have l := h.lv; have g := h.x; have z := g.fit.n; have nt := g.nt; have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  dsimp only [kl] at z
  have sh : ∀ a al U, blk f.gg a al U + shO f = blk f.gg a al (U + shU f) := fun a al U => by unfold blk shO; ring
  have o := lvs_ok dK m 1 (u :: r) (v :: s) (lvM c un f q p).toLv (by show Up f p.k (8 + 2 + (p.nv - 10)) _ _; rw [e']; exact l.2.2.2.2.2.2)
  have d : 2 ^ 12 ∣ P.cls.getD 12 0 ∧ _ := ⟨Nat.dvd_of_mod_eq_zero n.2.2.2.2.2.1, n.2.2.2.2.2.2.1⟩
  have k := mkL_ok dK h y m (lvM c un f q p) (fun x J => prS dK x (brev (f.gg + lb) J)) fun x i => prS dK x (2 ^ (f.gg + lb) + brev la i); have o' := lvT_ok un h m
  have R8 : (lvM c un f q p).R = 8 ∧ 7 + (lvM c un f q p).nv = 6 + (f.LN + 10) := ⟨rfl, by show 7 + (8 + 2 + (p.nv - 10)) = _; omega⟩
  have pn : f.sp = f.sp - 4 - lb + (lb + 4) := by omega
  have ex : (plH f P.z12).Exact (soY (shO f) ((kl f).sys P)) (9 + f.NT) (fiP f.NE (9 + f.NT)) (f.LN + 10) :=
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ j a b => wPh_ext sh j a b ⟨h.ok.2.ne.1, nt, (neuT h).2, (neuT h).1, by omega⟩⟩
  have sim := MkG.vx_sim (X := f.X) (Z := mkL c f P D) (N := c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) []) (dX := fun x => (kl f).x (pubV f (words dK f x)))
    (pre := preL c dK f D lb la) (w1 := w1s (bmT f)) (g := fun x => slotH f P.z12 TB (words dK f x)) ex.rot (fun x => mliftX_sim (P := soS (shO f) ((kl f).slot P.z12)) pn)
    (fun x => have k := slotE_exact (words dK f x) h.ok.2 ⟨z.1, by show 9 + f.gg ≤ f.LN + 10; omega, z.2.2.2.2⟩ g.up g.run fun q m => ⟨(g.fit.k.2.2.2 q m).1, (g.fit.k.2.2.2 q m).2.1⟩
      ⟨k.1.om, k.1.F, fun _ _ j a b => wKh_ext sh j a b (by show _ ≤ f.LN + 10; omega), k.1.pb⟩) (fun _ => KL.omT_ext h.ok.2 d z.1 g.up)
    (fun r j (a : r.length = 10 + lg f.nu) => w1_ext j (by omega) (by show _ ≤ f.LN + 10; omega)) (fun _ _ => rfl) rfl R8
    (List.forall_mem_cons.mpr ⟨⟨fun x k => ge_ext _ _ _ _ (k.trans_le (Nat.pow_le_pow_right two_pos (l.2.2.2.1.fit m).2.2.1)), fun η k (l : k < 14) => by simp [lvM, Coin.lv, etaC, l]; omega⟩, o.2⟩) o.1
  refine IOP.Safe.mono le_rfl (fun T a _ y => ⟨y.1, fun al t => ⟨KL.joinT _ h.ok.2 d (fun _ _ => rd_bit (fun _ _ => Coin.cdQ_ok.1 _ _) _ _) t ?_ ?_,
      fun i b => KL.lift_eq _ h.ok.2 (fun _ _ => rd_bit (fun _ _ => Coin.cdQ_ok.1 _ _) _ _) pn ?_ t b⟩⟩)
    (sim _ _ _ (MkG.sound _ k (c.src_ok n.2.1 (by omega)) ⟨tfQ_indep, Coin.cdQ_ok⟩ o'.1 R8 o'.2 (rs_fix cantorQ _ _ _)
      (fun t ρ l => ⟨by simp [Coin.core, lvM, Coin.lv], by simp only [Coin.core, lvM, Coin.lv, if_pos l]; exact decQ_fix f h.ok.1 7 _ _⟩) o.1))
  · have := y.2.1; simp only [Coin.core, Sys.Rows, low_so] at this; exact this
  · have := y.2.2.1 _ (brev_lt _ al); rw [val_so] at this; exact this
  · have := y.2.2.2; simp only [val_so] at this; exact this
#print axioms safeML
end ReferenceVerifier
end TowerProofs
