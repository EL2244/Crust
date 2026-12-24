import TowerZeroKnowledge.MaskedNodeClaims
import TowerZeroKnowledge.PadCensus
import TowerZeroKnowledge.NodeSideConditions
import TowerProofs.MaskedVerifier
import TowerProofs.NlLeafSubfields
/-! The side conditions of hiding at the format of VMX: places (mz), re-pads (mrp), and a builder for every honest table from the census (bdM). -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
namespace TowerProofs.ReferenceVerifier
open PT WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} {dK : Msg → ℕ → Q} {f : Fmt} {P : SlotProgramsModel.Prog} {adv role prod} {s0 nx : ℕ}
theorem brev_injM {n a b} (x : a < 2 ^ n) (y : b < 2 ^ n) (e : brev n a = brev n b) : a = b := by rw [← brev_brev x, e, brev_brev y]
theorem blk_injM {g a a' l l' U U'} (x : a < 512) (x' : a' < 512) (y : l < 2 ^ g) (y' : l' < 2 ^ g) (e : blk g a l U = blk g a' l' U') : a = a' ∧ U = U' := by
  have : l + 2 ^ g * U = l' + 2 ^ g * U' ∧ a = a' := by clear y y'; unfold blk at e; generalize l + 2 ^ g * U = A, l' + 2 ^ g * U' = B at e ⊢; omega
  exact ⟨this.2, by rw [← (dm y U).2, this.1, (dm y' U').2]⟩
theorem cidx_injM {L : KL} {o s o' s'} (x : o / 512 < 2 ^ L.ub) (y : o' / 512 < 2 ^ L.ub) (e : L.cidx o s = L.cidx o' s') : o = o' ∧ s = s' := by
  have a := L.cidx_dec o s; have b := L.cidx_dec o' s'; rw [e] at a
  have := brev_injM (n := 9) (by unfold KL.in9; omega) (by unfold KL.in9; omega) (a.1.symm.trans b.1)
  have := brev_injM x y (a.2.1.symm.trans b.2.1)
  exact ⟨by unfold KL.in9 at *; omega, a.2.2.1.symm.trans b.2.2.1⟩
def bvM {n} (role : ℕ → ℕ) (α : (Fin n → Q) × (Fin 2 → Q)) (w : ℕ) : Q := if role w = 1 then α.2 0 else if role w = 2 then α.2 1 else if role w = 0 then 0 else ex0 α.1 (role w - 3)
theorem blk_inM {a al U} (w : f.gg = 0) (x : a < 512) (y : al < 2 ^ f.gg) (z : U + 5 ≤ f.nU - 1) : 2048 ≤ blk f.gg a al U + 2048 ∧ blk f.gg a al U + 2048 < 512 * (f.nU - 1) := by
  rw [w] at y ⊢; unfold blk; omega
theorem cenM {A TB} (h : (kl f).OK P A TB) {Z : MkG Q Cell (shS ((kl f).slot P))} {lw : ℕ → ℕ} (e : (Z.Mx = fun q p => if ((kl f).slot P).us p ∧ ((kl f).slot P).rw p = ((kl f).slot P).rw q then 1 else 0) ∧ (Z.sw = fun i => brev f.sp (lw i)) ∧
      Z.fi = fiP f.NE (9 + f.NT)) {L0 : LvX Q Cell Msg} (k : (4 * f.C + f.H + 5 ≤ f.nU ∧ f.gg = 0 ∧ 256 * (f.nU - 1) + 256 ≤ L0.c.k) ∧ 2 * L0.c.k ≤ 2 ^ (f.LN + 10) ∧ s0 < 2 ^ f.sp) {pub : Msg → ℕ → ℕ → Q} {Rel Y x}
    (r : ∀ V V' : ℕ → T2 Q, (∀ j < 2 ^ f.gg, ∀ q < 2 ^ f.sp, Slot.G (V j) q = Slot.G (V' j) q ∧ (brev f.sp q < nx → V j 3 q = V' j 3 q)) → Y.E V V' ∧ (Rel x V → Rel x V')) :
    let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))
    PadCensus.cenB P f.C f.H adv role prod f.sp s0 nx ((Z.I1 N Y).map lw) = true → ∃ rd val, Z.Cen (ι := {n // PadCensus.fw f.C f.H adv n = true}) N (fun x => (kl f).x (pub x)) Rel Y x (brev f.sp s0)
      (fun w => (kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) (fun w i => brev 11 (ppos (w.1 % 4096) i % 2048)) (fun i => Q.of (2 ^ i)) (fun a i => toK (a.bit i)) rd val := fun t => by
  simp only [PadCensus.cenB, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.isEmpty_iff, PadCensus.slot, decide_eq_true_eq, Option.any_eq_true] at t
  obtain ⟨⟨t0, t1⟩, t2⟩ := t
  obtain ⟨⟨k1, k0, k2⟩, k3, k4⟩ := k
  have nu : 2 * f.C + f.H ≤ 2 * (f.nu - 1) ∧ f.nu - 1 < 2 ^ lg f.nu := h.nu
  have fw : ∀ n, PadCensus.fw f.C f.H adv n = true → 20 ≤ n % 4096 ∧ n % 4096 < 52 ∧ f.C ≤ n / 4096 / 512 ∧ 2 * (n / 4096 / 512) + (n % 4096 - 20) / 16 < 2 * f.C + f.H := fun n a => by simp [PadCensus.fw] at a; omega
  have rf : ∀ k s n, PadCensus.rd P f.C f.H adv k s = some n → PadCensus.fw f.C f.H adv n = true := fun k s n a => by
    obtain ⟨u, a', rfl⟩ := Option.map_eq_some_iff.mp a; exact List.find?_some (p := fun t : ℕ × ℕ × Q => PadCensus.fw f.C f.H adv t.1) a'
  let rd := fun k q => (PadCensus.rd P f.C f.H adv k (brev f.sp q)).bind fun n => if a : PadCensus.fw f.C f.H adv n = true then some (⟨n, a⟩ : {n // PadCensus.fw f.C f.H adv n = true}) else none
  have r1 : ∀ k q n (a : PadCensus.rd P f.C f.H adv k (brev f.sp q) = some n), rd k q = some ⟨n, rf _ _ _ a⟩ := fun k q n a => by simp only [rd, a, Option.bind_some, dif_pos (rf _ _ _ a)]
  have r0 : ∀ k q, PadCensus.rd P f.C f.H adv k (brev f.sp q) = none → rd k q = none := fun k q a => by simp only [rd, a, Option.bind_none]
  have pp : ∀ n i, PadCensus.fw f.C f.H adv n = true → ppos (n % 4096) i = (n % 4096 - 20) * 128 + i := fun n i a => if_neg (by have := fw n a; omega)
  have rw3 : ∀ q, (PadCensus.rd P f.C f.H adv 0 (brev f.sp q) = none ∧ PadCensus.rd P f.C f.H adv 1 (brev f.sp q) = none ∧ PadCensus.rd P f.C f.H adv 2 (brev f.sp q) = none ∧ brev f.sp q ≠ s0) ∨ ∃ a b d,
      PadCensus.rd P f.C f.H adv 0 (brev f.sp q) = some a ∧ PadCensus.rd P f.C f.H adv 1 (brev f.sp q) = some b ∧ PadCensus.rd P f.C f.H adv 2 (brev f.sp q) = some d ∧ prod a = none ∧ prod b = none ∧ prod d = some (a, b) ∧
      P.cls.getD 0 0 ≤ brev f.sp q ∧ brev f.sp q < P.ns ∧ if brev f.sp q = s0 then role a = 1 ∧ role b = 2 else role a ≠ 1 ∧ role a ≠ 2 ∧ role b ≠ 1 ∧ role b ≠ 2 := fun q => by
    have := (t1 _ (brev_lt f.sp q)).1.2
    split at this
    exacts [.inl ⟨‹_›, ‹_›, ‹_›, of_decide_eq_true this⟩, .inr ⟨_, _, _, ‹_›, ‹_›, ‹_›, of_decide_eq_true this⟩, by cases this]
  refine ⟨rd, fun α w => (prod w.1).elim (bvM role α w.1) fun y => bvM role α y.1 * bvM role α y.2, ⟨fun _ _ => toK_bit _, fun a => (KL.apl_eq _ a 128).symm.trans (Q.apl_id a)⟩, fun w i l => ?_, fun a l => ?_, fun w j l => ?_,
    fun k q => ⟨fun w a b u => ?_, fun a w i l => ?_⟩, fun q lq => ?_, fun j => ?_, fun α δ i q lq => ?_, fun V V' y => r V V' fun j l q lq => ⟨(y j l q lq).1, fun a => (y j l q lq).2 (r0 _ _ ((t1 _ (brev_lt f.sp q)).2 a))⟩⟩
  · have := fw _ w.2
    refine ⟨((kl f).cidx_dec _ _).2.2.2 (by omega), brev_lt _ _, fun w' i' l' a b => ?_⟩
    have := fw _ w'.2
    have := cidx_injM (L := kl f) (show _ < 2 ^ lg f.nu by omega) (show _ < 2 ^ lg f.nu by omega) a
    have := brev_injM (n := 11) (by omega) (by omega) b
    rw [pp _ _ w.2, pp _ _ w'.2] at this
    exact ⟨Subtype.ext (by omega), by omega⟩
  · exact ⟨(u_bij.1 a l).2.1, fun a' l' (x : ug a = ug a') (y : uc a = uc a') => by rw [← (u_bij.1 a l).2.2, x, y, (u_bij.1 a' l').2.2]⟩
  · have := fw _ w.2
    have s2 : (w.1 % 4096 - 20) / 16 < 2 := by omega
    generalize w.1 / 4096 = o, (w.1 % 4096 - 20) / 16 = s at *
    have cd := (kl f).cidx_dec o s; have i9 : KL.in9 o < 2 ^ 9 := by unfold KL.in9; omega
    have ou : o / 512 < 2 ^ lg f.nu := by omega
    dsimp only [kl] at cd
    have bi := blk_inM k0 (a := KL.in9 o) i9 (brev_lt f.gg j) (U := 4 * f.C + (2 * (o / 512) + s - 2 * f.C)) (by omega)
    refine ⟨_, show _ < 2 ^ (f.LN + 10) from by omega, ?_, show blk f.gg (KL.in9 o) (brev f.gg j) (4 * f.C + (2 * (o / 512) + s - 2 * f.C)) + 2048 < 2 * L0.c.k by omega, fun j' _ b (lb : b < 2 ^ (10 + lg f.nu)) y => ?_,
      fun a => by simp only [KL.x, kl, cd, brev_brev ou]; exact if_neg (by omega), fun i I n y => ?_⟩
    · simp only [shS, KL.slot, plK, kl, cd, brev_brev ou, brev_brev i9, unit]; rw [if_neg (by omega), if_pos (by omega)]; rfl
    · simp only [shS, KL.slot, plK, kl, Option.map_eq_some_iff] at y
      obtain ⟨_, ⟨U, w, rfl⟩, y⟩ := y
      have := blk_injM (brev_lt 9 _) i9 (brev_lt _ _) (brev_lt _ _) (Nat.add_right_cancel y)
      have b2 : b / 2 ^ (9 + lg f.nu) < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ, show 9 + lg f.nu + 1 = 10 + lg f.nu by omega])
      have u : brev (lg f.nu) (b / 512 % 2 ^ lg f.nu) = o / 512 ∧ b / 2 ^ (9 + lg f.nu) = s := by
        generalize b / 2 ^ (9 + lg f.nu) = B at *; unfold unit at w; split_ifs at w <;> (have := Option.some.inj w; omega)
      simp only [KL.cidx, kl, ← this.1, ← u.1, ← u.2, brev_brev (Nat.mod_lt b (show 0 < 2 ^ 9 by omega)), brev_brev (Nat.mod_lt _ (Nat.two_pow_pos _))]
      rw [brev_brev (n := 9) (by omega), pow_add, ← Nat.div_div_eq_div_mul, show 2 ^ 9 = 512 from rfl, Nat.mod_add_div, Nat.mod_add_div]
    · change (plL f.gg f.NE f.C _ _ _ _ _).map _ = _ at y
      simp only [e.2.2, plL, fiP, Nat.mod_add_div, Option.map_eq_some_iff] at y
      obtain ⟨_, w, y⟩ := y
      split_ifs at w with d; cases w
      have := (brev_lt (ns i) n).trans_le (Nat.pow_le_pow_right two_pos (ns_le i))
      have := (blk_injM (by have := brev_lt 3 (I % 8); have := brev_lt 6 (I / 2 ^ (9 + f.NT - 6)); omega) i9 (Nat.mod_lt _ (Nat.two_pow_pos _)) (brev_lt _ _) (Nat.add_right_cancel y)).2
      omega
  · obtain ⟨n, m, y⟩ := Option.bind_eq_some_iff.mp a
    rw [dif_pos (rf _ _ _ m)] at y; cases y
    have k4 : k < 4 := by by_contra z; simp [PadCensus.rd, PadCensus.fm, List.getD, show 4 ≤ k by omega] at m t0; simp [t0] at m
    have := (t1 _ (brev_lt f.sp q)).1.1 k k4
    rw [m, Option.all_some] at this
    change ((PadCensus.fm P k (brev f.sp q)).map _).sum = _
    split at this; swap; cases this
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
    have z := fw _ (rf _ _ _ m)
    rw [‹PadCensus.fm _ _ _ = _›, List.map_singleton, List.sum_singleton, this.1.2, one_mul, KL.tF, this.1.1, if_neg (by omega)]
    exact sum_congr rfl fun i l => by have l := mem_range.mp l; rw [this.2 i l, show ppos _ i / 2048 = (n % 4096 - 20) / 16 by rw [pp _ _ (rf _ _ _ m)]; omega]
  · change ((PadCensus.fm P k (brev f.sp q)).map _).sum = _
    refine List.sum_eq_zero fun y m' => ?_
    obtain ⟨u, m, rfl⟩ := List.mem_map.mp m'
    have nf : u.1 ≠ w.1 := fun z => by
      cases y : PadCensus.rd P f.C f.H adv k (brev f.sp q) with
      | none => exact List.find?_eq_none.mp (Option.map_eq_none_iff.mp y) u m (z ▸ w.2)
      | some n => rw [r1 _ _ _ y] at a; cases a
    have tm := h.term _ u m; have z := fw _ w.2
    dsimp only [kl] at tm
    refine mul_eq_zero_of_right _ ?_
    unfold KL.tF; by_cases p : 52 ≤ u.1 % 4096
    · rw [if_neg (by omega), if_neg (by omega)] at tm
      rw [if_pos p, if_neg fun y => by have := cidx_injM (L := kl f) (show _ < 2 ^ lg f.nu by omega) (show _ < 2 ^ lg f.nu by omega) y.1; omega]
    rw [if_neg p]
    refine sum_eq_zero fun i' l' => if_neg fun y => ?_
    have l' := mem_range.mp l'
    have a1 := cidx_injM (L := kl f) (show _ < 2 ^ lg f.nu by omega) (show _ < 2 ^ lg f.nu by split_ifs at tm <;> omega) y.1
    have a2 := brev_injM (n := 11) (by omega) (by omega) y.2
    rw [pp _ _ w.2] at a2
    split_ifs at tm with p1 p2; · omega
    · rw [ppos, if_neg p1] at a1 a2; omega
    · omega
  · rcases rw3 q with y | ⟨a, b, d, y0, y1, y2, pa, pb, pd, c0, c1, -⟩
    · exact .inl fun k l => r0 _ _ (by interval_cases k; exacts [y.1, y.2.1, y.2.2.1])
    refine .inr ⟨_, _, _, r1 _ _ _ y0, r1 _ _ _ y1, r1 _ _ _ y2, fun α => by simp only [pa, pb, pd, Option.elim_none, Option.elim_some], q, lq, fun p lp => ?_⟩
    have rq := (KL.row_eq h (s := 0) c0 c1 12 le_rfl (by omega)).2
    rw [e.1]
    refine if_congr ⟨fun y => ?_, fun y => by subst y; exact ⟨decide_eq_true c1, rfl⟩⟩ rfl rfl
    simp only [KL.slot, kl, rq, pow_zero, Nat.div_one, mul_one] at y
    replace y := And.intro (of_decide_eq_true y.1) y.2
    obtain ⟨t, k, b1, b2⟩ := KL.cls_ex h y.1
    have r2 := KL.row_eq h b1 b2 12 le_rfl (by omega)
    have := Nat.div_mul_le_self (brev f.sp p) (2 ^ t)
    have := (KL.row_eq h (s := 0) (show P.cls.getD 0 0 ≤ brev f.sp p by omega) y.1 12 le_rfl (by omega)).2
    rw [y.2, pow_zero, Nat.div_one, mul_one] at this; exact brev_injM lp lq this.symm
  · obtain ⟨a, n, m, b⟩ := t2 (lw (Z.I1 _ Y)[j], j) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    rw [e.2.1]
    refine ⟨brev_lt _ _, _, r1 _ _ n (by rwa [brev_brev a]), fun α => ?_⟩
    simp [b, bvM, ex0]
  · have q0 : q = brev f.sp s0 ↔ brev f.sp q = s0 := ⟨fun y => by rw [y, brev_brev k4], fun y => by rw [← y, brev_brev (n := f.sp) lq]⟩
    simp only [q0]
    rcases rw3 q with y | ⟨a, b, d, y0, y1, y2, pa, pb, pd, -, -, y⟩
    · rw [r0 i q (by fin_cases i; exacts [y.1, y.2.1]), if_neg y.2.2.2]; simp
    · fin_cases i <;> split_ifs at y ⊢ <;> simp [r1 _ _ _ y0, r1 _ _ _ y1, pa, pb, bvM, y]
variable (dK) (un : Msg → ℕ → Q) {TB : TowerProofs.T2 Q} {D : Pads} {q u r p v s}
theorem mz (h : GoodM f P TB D q u r p v s) (m : 4096 ≤ c.n) {p0} (k : mzOK f D p.k p0) : let Z := mkV c f P TB D; let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))
    Z.g.TZ N (Z.Y N) (fix Q 32) (· < 1024) (fun a => 256 * (f.nU - 1) ≤ a ∧ a < 256 * (f.nU - 1) + 192) (fun a => 256 * (f.nU - 1) + 192 ≤ a ∧ a < 256 * (f.nU - 1) + 256)
      (Ico (128 * (256 * (f.nU - 1) + 192)) (128 * (256 * (f.nU - 1) + 256))) p0 := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  have k0 := h.num.1
  have l := h.lv; have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  refine ⟨fun J y => ⟨fun j a e => ?_, fun i I n e => ?_⟩, fun r J y => ?_, fun u => ?_, fun i l => ?_, ⟨?_, ?_, ?_, ?_, ?_, k4⟩, fun a => ⟨fun y => ?_, by omega⟩, fun i l => by have := mem_Ico.mp l; omega,
    fun η k (l : k < 14) => by simp [Coin.core, lvM, Coin.lv, etaC, l]; omega, tfQ_indep, Coin.cdQ_ok.1, Coin.cdQ_ok.2, fun a _ => tfQ_fix a, rs_fix cantorQ _ _ _⟩
  · simp only [shS, KL.slot, plK, kl, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨U, w, rfl⟩, rfl⟩ := e
    have := blk_inM k0 (brev_lt 9 (a % 512)) (brev_lt f.gg j) (U := U) (by unfold unit at w; split_ifs at w <;> (have := Option.some.inj w; omega))
    omega
  · change (plL f.gg f.NE f.C _ _ _ _ _).map _ = _ at e
    simp only [Mk.g, mkV, plL, fiP, Nat.mod_add_div, Option.map_eq_some_iff] at e
    obtain ⟨_, w, rfl⟩ := e
    split_ifs at w with d; cases w
    have := (brev_lt (ns i) n).trans_le (Nat.pow_le_pow_right two_pos (ns_le i))
    generalize eN _ _ = E at *
    have := blk_inM k0 (a := brev 3 (I % 8) + 8 * brev 6 (I / 2 ^ (9 + f.NT - 6))) (by
      have := brev_lt 3 (I % 8); have := brev_lt 6 (I / 2 ^ (9 + f.NT - 6)); omega) (Nat.mod_lt E (Nat.two_pow_pos _)) (U := 4 * (E / 2 ^ f.gg) + brev (ns i) n) (by omega)
    omega
  · simp only [Mk.g, mkV]; refine push_nil fun a e => ?_
    have := Option.some.inj e; unfold blk at this; omega
  · show ug u < 64; have := brev_lt 3 (u / 32 % 8); have := brev_lt 3 (u % 8); unfold ug; omega
  · simp only [Mk.g, mkV] at l ⊢; exact ⟨by omega, fun _ _ => by omega⟩
  · show 26 + 3 * f.sp + 2 * lg f.nu = 4 + (3 * f.gg + (3 * f.sp + (2 + 2 * (10 + lg f.nu)))); omega
  · simp only [Mk.g, mkV]; omega
  · show p.k ≤ 2 ^ (8 + 2 + (p.nv - 10)); rw [e']; exact (l.2.2.2.1.fit m).2.2.2.2.1
  · show 7 + (8 + 2 + (p.nv - 10)) = 6 + (f.LN + 10); omega
  · show 7 + (D.rl.length + 1) + 4 + 0 ≤ 2 ^ D.gb; omega
  · show a < p.k; omega
omit dK un in
theorem mrp (h : GoodM f P TB D q u r p v s) (o : rpOK f D) (l : ∀ t ∈ D.rl, Leaf f P D (k2M f + t.2.1) (k2M f + t.2.2)) : (mkV c f P TB D).Rp :=
  ⟨o, fun _ z t m => leaf_err h.ok.2.1 (l t m) z⟩
omit dK un in
theorem leaf_of {row i j} (x : MaskedSides.leaf f P D.lw D.lp row i j = true) : Leaf f P D i j := by
  simp only [MaskedSides.leaf, decide_eq_true_eq] at x; exact ⟨x.1, x.2.1, x.2.2.1, _, x.2.2.2⟩
/-- if the tests pass, every honest table g has a builder, which differs from g in bits of free words only -/
theorem bdM (h : GoodM f P TB D q u r p v s) (m : 4096 ≤ c.n) (k : mzOK f D p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (y : runOK f nx) (pub : Msg → ℕ → ℕ → Q) (x)
    (t : PadCensus.cenB P f.C f.H adv role prod f.sp s0 nx ((iM f D).map D.lw) = true) : let Z := mkV c f P TB D; let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))
    ∀ g, Z.g.Hon N (fun x => (kl f).x (pub x)) Z.Rel (Z.Y N) x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, Z.g.Bd N (fun x => (kl f).x (pub x)) Z.Rel (Z.Y N) x (fix Q 32) (brev f.sp s0) W ∧
      ∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
      (shS ((kl f).slot P)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b := by
  intro Z N g H z
  obtain ⟨_, _, C⟩ := cenM (Z := Z.g) (Rel := Z.Rel) (Y := Z.Y N) (x := x) (pub := pub) (L0 := lvM c un f q p) h.ok.2.1 ⟨rfl, rfl, rfl⟩ ⟨⟨k.1.1, h.num.1, k.1.2.1⟩, by
    have := (h.lv.2.2.2.1.fit m).2.2.2.2.1; rw [h.lv.2.2.2.2.2.1] at this; show 2 * p.k ≤ _; rw [pow_succ]; omega, k.2⟩ (fun V V' e => by
    have a : ∀ s < nx, rd1 f.sp (V 0 3) (some (brev f.sp s)) = rd1 f.sp (V' 0 3) (some (brev f.sp s)) := fun s l => by
      simp only [rd1, TowerProofs.rd, (e 0 (Nat.two_pow_pos _) _ (brev_lt f.sp s)).2 (by rwa [brev_brev (l.trans_le y.1)])]
    have E : (Z.Y N).E V V' := ⟨fun i => a _ (by have := brev_lt (lg f.clm.length) i; have := y.2.1; omega), fun j (l : j < f.fac.length) i => by
      have := y.2.2 _ (List.getElem_mem l); rw [← List.getD_eq_getElem _ 0 l] at this
      show rd1 f.sp _ (if _ then _ else _) = rd1 f.sp _ (if _ then _ else _)
      split_ifs; exacts [a _ (by omega), rfl]⟩
    refine ⟨E, fun R i l => ?_⟩
    rw [← E.1 i, R i l]; refine congrArg _ (congrArg ((clms f TB).tens · 8) (funext fun j => ?_))
    unfold Clms.vec; cases w : (clms f TB).fa i j with
    | none => rfl
    | some n => exact funext (E.2 n (h.ok.2.2.2.2 _ _ _ w).1)) t
  exact MkG.bd_ex (mz dK un h m k.1) C H z
#print axioms mz
#print axioms mrp
#print axioms bdM
end TowerProofs.ReferenceVerifier
