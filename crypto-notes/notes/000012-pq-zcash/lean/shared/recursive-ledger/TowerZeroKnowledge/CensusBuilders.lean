import TowerZeroKnowledge.PadCensus
import TowerZeroKnowledge.PadCensusTest
import TowerZeroKnowledge.ProductTreeListPhase
/-! The test PadCensus.cenB gives the census, so every honest table has a builder, for both formats (bdL, bdS), with no hypothesis on pads but the test. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
namespace TowerProofs.ReferenceVerifier
open PT WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} {dK : Msg → ℕ → Q} {f : Fmt} {P : SlotProgramsModel.Prog} {adv role prod} {s0 nx : ℕ}
theorem brev_inj {n a b} (x : a < 2 ^ n) (y : b < 2 ^ n) (e : brev n a = brev n b) : a = b := by rw [← brev_brev x, e, brev_brev y]
theorem blk_inj {g a a' l l' U U'} (x : a < 512) (x' : a' < 512) (y : l < 2 ^ g) (y' : l' < 2 ^ g) (e : blk g a l U = blk g a' l' U') : a = a' ∧ U = U' := by
  have : l + 2 ^ g * U = l' + 2 ^ g * U' ∧ a = a' := by clear y y'; unfold blk at e; generalize l + 2 ^ g * U = A, l' + 2 ^ g * U' = B at e ⊢; omega
  exact ⟨this.2, by rw [← (dm y U).2, this.1, (dm y' U').2]⟩
theorem cidx_inj {L : KL} {o s o' s'} (x : o / 512 < 2 ^ L.ub) (y : o' / 512 < 2 ^ L.ub) (e : L.cidx o s = L.cidx o' s') : o = o' ∧ s = s' := by
  have a := L.cidx_dec o s; have b := L.cidx_dec o' s'; rw [e] at a
  have := brev_inj (n := 9) (by unfold KL.in9; omega) (by unfold KL.in9; omega) (a.1.symm.trans b.1)
  have := brev_inj x y (a.2.1.symm.trans b.2.1)
  exact ⟨by unfold KL.in9 at *; omega, a.2.2.1.symm.trans b.2.2.1⟩
/-- the value written in free word w: ra, rb, a pad of the run, or sv w if the run does not use it -/
def bv {n} (sv : ℕ → Q) (role : ℕ → ℕ) (α : (Fin n → Q) × (Fin 2 → Q)) (w : ℕ) : Q := if role w = 1 then α.2 0 else if role w = 2 then α.2 1 else if 3 ≤ role w ∧ role w < n + 3 then ex0 α.1 (role w - 3) else sv w
theorem cen_spare (sv : ℕ → Q) {A TB} (h : (kl f).OK P.z12 A TB) (c12 : P.cls.getD 12 0 ≤ P.cls.getD 0 0 ∧ P.cls.getD 12 0 % 2 ^ 12 = 0) {Z : MkG Q Cell (soS (shO f) ((kl f).slot P.z12))} {lw : ℕ → ℕ} (e : Z.Mx = (kl f).MT P ∧ (Z.sw = fun i => brev f.sp (lw i)) ∧
      Z.fi = fun I => fiP f.NE (9 + f.NT) (tau (3 + f.NT) I)) {L0 : LvX Q Cell Msg} (k : lzOK f L0.c.k (brev f.sp s0) ∧ 2 * L0.c.k ≤ 2 ^ (f.LN + 10) ∧ s0 < 2 ^ f.sp) {pub : Msg → ℕ → ℕ → Q} {Rel Y x}
    (r : ∀ V V' : ℕ → T2 Q, (∀ j < 2 ^ f.gg, ∀ q < 2 ^ f.sp, Slot.G (V j) q = Slot.G (V' j) q ∧ (brev f.sp q < nx → V j 3 q = V' j 3 q)) → Y.E V V' ∧ (Rel x V → Rel x V')) :
    let N := c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))
    PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 nx ((Z.I1 N Y).map lw) = true → ∃ rd val, Z.Cen (ι := {n // PadCensus.fw f.C f.H adv n = true}) N (fun x => (kl f).x (pub x)) Rel Y x (brev f.sp s0)
      (fun w => (kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) (fun w i => brev 11 (ppos (w.1 % 4096) i % 2048)) (fun i => Q.of (2 ^ i)) (fun a i => toK (a.bit i)) rd val ∧
      ∀ k q n, PadCensus.rd P.z12 f.C f.H adv k (brev f.sp q) = some n → ∃ a, rd k q = some ⟨n, a⟩ ∧ (prod n = none → role n = 0 ∨ (Z.I1 N Y).length + 3 ≤ role n → ∀ α, val α ⟨n, a⟩ = sv n) := fun t => by
  simp only [PadCensus.cenB, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.isEmpty_iff, PadCensus.slot, decide_eq_true_eq, Option.any_eq_true] at t
  obtain ⟨⟨t0, t1⟩, t2⟩ := t
  obtain ⟨⟨k1, k0, k2, -, -⟩, k3, k4⟩ := k
  have nu : 2 * f.C + f.H ≤ 2 * (f.nu - 1) ∧ f.nu - 1 < 2 ^ lg f.nu := h.nu
  have fw : ∀ n, PadCensus.fw f.C f.H adv n = true → 20 ≤ n % 4096 ∧ n % 4096 < 52 ∧ f.C ≤ n / 4096 / 512 ∧ 2 * (n / 4096 / 512) + (n % 4096 - 20) / 16 < 2 * f.C + f.H := fun n a => by simp [PadCensus.fw] at a; omega
  have rf : ∀ k s n, PadCensus.rd P.z12 f.C f.H adv k s = some n → PadCensus.fw f.C f.H adv n = true := fun k s n a => by
    obtain ⟨u, a', rfl⟩ := Option.map_eq_some_iff.mp a; exact List.find?_some (p := fun t : ℕ × ℕ × Q => PadCensus.fw f.C f.H adv t.1) a'
  let rd := fun k q => (PadCensus.rd P.z12 f.C f.H adv k (brev f.sp q)).bind fun n => if a : PadCensus.fw f.C f.H adv n = true then some (⟨n, a⟩ : {n // PadCensus.fw f.C f.H adv n = true}) else none
  have r1 : ∀ k q n (a : PadCensus.rd P.z12 f.C f.H adv k (brev f.sp q) = some n), rd k q = some ⟨n, rf _ _ _ a⟩ := fun k q n a => by simp only [rd, a, Option.bind_some, dif_pos (rf _ _ _ a)]
  have r0 : ∀ k q, PadCensus.rd P.z12 f.C f.H adv k (brev f.sp q) = none → rd k q = none := fun k q a => by simp only [rd, a, Option.bind_none]
  have pp : ∀ n i, PadCensus.fw f.C f.H adv n = true → ppos (n % 4096) i = (n % 4096 - 20) * 128 + i := fun n i a => if_neg (by have := fw n a; omega)
  have rw3 : ∀ q, (PadCensus.rd P.z12 f.C f.H adv 0 (brev f.sp q) = none ∧ PadCensus.rd P.z12 f.C f.H adv 1 (brev f.sp q) = none ∧ PadCensus.rd P.z12 f.C f.H adv 2 (brev f.sp q) = none ∧ brev f.sp q ≠ s0) ∨ ∃ a b d,
      PadCensus.rd P.z12 f.C f.H adv 0 (brev f.sp q) = some a ∧ PadCensus.rd P.z12 f.C f.H adv 1 (brev f.sp q) = some b ∧ PadCensus.rd P.z12 f.C f.H adv 2 (brev f.sp q) = some d ∧ prod a = none ∧ prod b = none ∧ prod d = some (a, b) ∧
      P.z12.cls.getD 0 0 ≤ brev f.sp q ∧ brev f.sp q < P.z12.ns ∧ if brev f.sp q = s0 then role a = 1 ∧ role b = 2 else role a ≠ 1 ∧ role a ≠ 2 ∧ role b ≠ 1 ∧ role b ≠ 2 := fun q => by
    have := (t1 _ (brev_lt f.sp q)).1.2
    split at this
    exacts [.inl ⟨‹_›, ‹_›, ‹_›, of_decide_eq_true this⟩, .inr ⟨_, _, _, ‹_›, ‹_›, ‹_›, of_decide_eq_true this⟩, by cases this]
  refine ⟨rd, fun α w => (prod w.1).elim (bv sv role α w.1) fun y => bv sv role α y.1 * bv sv role α y.2, ⟨⟨fun _ _ => toK_bit _, fun a => (KL.apl_eq _ a 128).symm.trans (Q.apl_id a)⟩, fun w i l => ?_, fun a l => ?_, fun w j l => ?_,
    fun k q => ⟨fun w a b u => ?_, fun a w i l => ?_⟩, fun q lq => ?_, fun j => ?_, fun α δ i q lq => ?_, fun V V' y => r V V' fun j l q lq => ⟨(y j l q lq).1, fun a => (y j l q lq).2 (r0 _ _ ((t1 _ (brev_lt f.sp q)).2 a))⟩⟩,
    fun k q n a => ⟨_, r1 _ _ _ a, fun p y α => by dsimp only; rw [p, Option.elim_none, bv, if_neg (by omega), if_neg (by omega), if_neg (by omega)]⟩⟩
  · have := fw _ w.2
    refine ⟨((kl f).cidx_dec _ _).2.2.2 (by omega), brev_lt _ _, fun w' i' l' a b => ?_⟩
    have := fw _ w'.2
    have := cidx_inj (L := kl f) (show _ < 2 ^ lg f.nu by omega) (show _ < 2 ^ lg f.nu by omega) a
    have := brev_inj (n := 11) (by omega) (by omega) b
    rw [pp _ _ w.2, pp _ _ w'.2] at this
    exact ⟨Subtype.ext (by omega), by omega⟩
  · exact ⟨(u_bij.1 a l).2.1, fun a' l' (x : ug a = ug a') (y : uc a = uc a') => by rw [← (u_bij.1 a l).2.2, x, y, (u_bij.1 a' l').2.2]⟩
  · have := fw _ w.2
    have s2 : (w.1 % 4096 - 20) / 16 < 2 := by omega
    generalize w.1 / 4096 = o, (w.1 % 4096 - 20) / 16 = s at *
    have cd := (kl f).cidx_dec o s; have i9 : KL.in9 o < 2 ^ 9 := by unfold KL.in9; omega
    have ou : o / 512 < 2 ^ lg f.nu := by omega
    dsimp only [kl] at cd
    have bi := blk_in' k0 (a := KL.in9 o) i9 (brev_lt f.gg j) (U := 4 * f.C + (2 * (o / 512) + s - 2 * f.C)) (by unfold shU; omega)
    refine ⟨_, show _ < 2 ^ (f.LN + 10) from by omega, ?_, show blk f.gg (KL.in9 o) (brev f.gg j) (4 * f.C + (2 * (o / 512) + s - 2 * f.C)) + shO f < 2 * L0.c.k by omega, fun j' _ b (lb : b < 2 ^ (10 + lg f.nu)) y => ?_,
      fun a => by simp only [KL.x, kl, cd, brev_brev ou]; exact if_neg (by omega), fun i I n y => ?_⟩
    · simp only [soS, KL.slot, plK, kl, cd, brev_brev ou, brev_brev i9, unit]; rw [if_neg (by omega), if_pos (by omega)]; rfl
    · simp only [soS, KL.slot, plK, kl, Option.map_eq_some_iff] at y
      obtain ⟨_, ⟨U, w, rfl⟩, y⟩ := y
      have := blk_inj (brev_lt 9 _) i9 (brev_lt _ _) (brev_lt _ _) (Nat.add_right_cancel y)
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
      have := (blk_inj (by have := brev_lt 3 (tau (3 + f.NT) I % 8); have := brev_lt 6 (tau (3 + f.NT) I / 2 ^ (9 + f.NT - 6)); omega) i9 (Nat.mod_lt _ (Nat.two_pow_pos _)) (brev_lt _ _) (Nat.add_right_cancel y)).2
      omega
  · obtain ⟨n, m, y⟩ := Option.bind_eq_some_iff.mp a
    rw [dif_pos (rf _ _ _ m)] at y; cases y
    have k4 : k < 4 := by by_contra z; simp [PadCensus.rd, PadCensus.fm, List.getD, show 4 ≤ k by omega] at m t0; simp [t0] at m
    have := (t1 _ (brev_lt f.sp q)).1.1 k k4
    rw [m, Option.all_some] at this
    change ((PadCensus.fm P.z12 k (brev f.sp q)).map _).sum = _
    split at this; swap; cases this
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
    have z := fw _ (rf _ _ _ m)
    rw [‹PadCensus.fm _ _ _ = _›, List.map_singleton, List.sum_singleton, this.1.2, one_mul, KL.tF, this.1.1, if_neg (by omega)]
    exact sum_congr rfl fun i l => by have l := mem_range.mp l; rw [this.2 i l, show ppos _ i / 2048 = (n % 4096 - 20) / 16 by rw [pp _ _ (rf _ _ _ m)]; omega]
  · change ((PadCensus.fm P.z12 k (brev f.sp q)).map _).sum = _
    refine List.sum_eq_zero fun y m' => ?_
    obtain ⟨u, m, rfl⟩ := List.mem_map.mp m'
    have nf : u.1 ≠ w.1 := fun z => by
      cases y : PadCensus.rd P.z12 f.C f.H adv k (brev f.sp q) with
      | none => exact List.find?_eq_none.mp (Option.map_eq_none_iff.mp y) u m (z ▸ w.2)
      | some n => rw [r1 _ _ _ y] at a; cases a
    have tm := h.term _ u m; have z := fw _ w.2
    dsimp only [kl] at tm
    refine mul_eq_zero_of_right _ ?_
    unfold KL.tF; by_cases p : 52 ≤ u.1 % 4096
    · rw [if_neg (by omega), if_neg (by omega)] at tm
      rw [if_pos p, if_neg fun y => by have := cidx_inj (L := kl f) (show _ < 2 ^ lg f.nu by omega) (show _ < 2 ^ lg f.nu by omega) y.1; omega]
    rw [if_neg p]
    refine sum_eq_zero fun i' l' => if_neg fun y => ?_
    have l' := mem_range.mp l'
    have a1 := cidx_inj (L := kl f) (show _ < 2 ^ lg f.nu by omega) (show _ < 2 ^ lg f.nu by split_ifs at tm <;> omega) y.1
    have a2 := brev_inj (n := 11) (by omega) (by omega) y.2
    rw [pp _ _ w.2] at a2
    split_ifs at tm with p1 p2; · omega
    · rw [ppos, if_neg p1] at a1 a2; omega
    · omega
  · rcases rw3 q with y | ⟨a, b, d, y0, y1, y2, pa, pb, pd, c0, c1, -⟩
    · exact .inl fun k l => r0 _ _ (by interval_cases k; exacts [y.1, y.2.1, y.2.2.1])
    refine .inr ⟨_, _, _, r1 _ _ _ y0, r1 _ _ _ y1, r1 _ _ _ y2, fun α => by simp only [pa, pb, pd, Option.elim_none, Option.elim_some], q, lq, fun p lp => ?_⟩
    have rq := (KL.row_eq h (s := 0) c0 c1 12 le_rfl (by omega)).2
    have c0' := c0; rw [z12_cls, if_neg (by omega)] at c0'
    rw [e.1, KL.MT, if_neg (show ¬ (brev (kl f).n p < P.cls.getD 12 0 ∧ brev (kl f).n q / 2 ^ 12 = brev (kl f).n p / 2 ^ 12) by dsimp only [kl]; omega), sub_zero]
    refine if_congr ⟨fun y => ?_, fun y => by subst y; exact ⟨decide_eq_true c1, rfl⟩⟩ rfl rfl
    simp only [KL.slot, kl, rq, pow_zero, Nat.div_one, mul_one] at y
    replace y := And.intro (of_decide_eq_true y.1) y.2
    obtain ⟨t, k, b1, b2⟩ := KL.cls_ex h y.1
    have r2 := KL.row_eq h b1 b2 12 le_rfl (by omega)
    have := Nat.div_mul_le_self (brev f.sp p) (2 ^ t)
    have := (KL.row_eq h (s := 0) (show P.z12.cls.getD 0 0 ≤ brev f.sp p by omega) y.1 12 le_rfl (by omega)).2
    rw [y.2, pow_zero, Nat.div_one, mul_one] at this; exact brev_inj lp lq this.symm
  · obtain ⟨a, n, m, b⟩ := t2 (lw (Z.I1 _ Y)[j], j) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    rw [e.2.1]
    refine ⟨brev_lt _ _, _, r1 _ _ n (by rwa [brev_brev a]), fun α => ?_⟩
    simp [b, bv, ex0]
  · have q0 : q = brev f.sp s0 ↔ brev f.sp q = s0 := ⟨fun y => by rw [y, brev_brev k4], fun y => by rw [← y, brev_brev (n := f.sp) lq]⟩
    simp only [q0]
    rcases rw3 q with y | ⟨a, b, d, y0, y1, y2, pa, pb, pd, -, -, y⟩
    · rw [r0 i q (by fin_cases i; exacts [y.1, y.2.1]), if_neg y.2.2.2]; simp
    · fin_cases i <;> split_ifs at y ⊢ <;> simp [r1 _ _ _ y0, r1 _ _ _ y1, pa, pb, bv, y]
theorem cen_of {A TB} (h : (kl f).OK P.z12 A TB) (c12 : P.cls.getD 12 0 ≤ P.cls.getD 0 0 ∧ P.cls.getD 12 0 % 2 ^ 12 = 0) {Z : MkG Q Cell (soS (shO f) ((kl f).slot P.z12))} {lw : ℕ → ℕ} (e : Z.Mx = (kl f).MT P ∧ (Z.sw = fun i => brev f.sp (lw i)) ∧
      Z.fi = fun I => fiP f.NE (9 + f.NT) (tau (3 + f.NT) I)) {L0 : LvX Q Cell Msg} (k : lzOK f L0.c.k (brev f.sp s0) ∧ 2 * L0.c.k ≤ 2 ^ (f.LN + 10) ∧ s0 < 2 ^ f.sp) {pub : Msg → ℕ → ℕ → Q} {Rel Y x}
    (r : ∀ V V' : ℕ → T2 Q, (∀ j < 2 ^ f.gg, ∀ q < 2 ^ f.sp, Slot.G (V j) q = Slot.G (V' j) q ∧ (brev f.sp q < nx → V j 3 q = V' j 3 q)) → Y.E V V' ∧ (Rel x V → Rel x V')) :
    let N := c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))
    PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 nx ((Z.I1 N Y).map lw) = true → ∃ rd val, Z.Cen (ι := {n // PadCensus.fw f.C f.H adv n = true}) N (fun x => (kl f).x (pub x)) Rel Y x (brev f.sp s0)
      (fun w => (kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) (fun w i => brev 11 (ppos (w.1 % 4096) i % 2048)) (fun i => Q.of (2 ^ i)) (fun a i => toK (a.bit i)) rd val :=
  fun t => (cen_spare 0 h c12 e k r t).imp fun _ h => h.imp fun _ h => h.1
theorem rel_ext {S : Slot Q} {a lb la T} {V V' : ℕ → T2 Q} (e : S.n = a + (lb + 4)) (h : ∀ j < 2 ^ S.ln, ∀ q < 2 ^ S.n, Slot.G (V j) q = Slot.G (V' j) q ∧ (brev S.n q < 2 ^ (lb + 4) → V j 3 q = V' j 3 q)) :
    (∀ j < 2 ^ S.ln, ∀ y < 2 ^ (lb + 4), V j 3 (2 ^ a * y) = V' j 3 (2 ^ a * y)) ∧ (∀ J < 2 ^ (S.ln + lb) * 2, S.pr2 V a lb J = S.pr2 V' a lb J) ∧ ∀ J < 2 ^ (S.ln + lb), S.anc V a lb la T J = S.anc V' a lb la T J := by
  have u : ∀ j < 2 ^ S.ln, ∀ y < 2 ^ (lb + 4), V j 3 (2 ^ a * y) = V' j 3 (2 ^ a * y) := fun j l y m => (h j l _ (by rw [e, pow_add]; exact Nat.mul_lt_mul_of_pos_left m (by positivity))).2 (by
    rw [e, ProgramTables.brev_add, Nat.mul_mod_right, KL.brev_zero, mul_zero, zero_add]; exact brev_lt _ _)
  have v : ∀ j < 2 ^ S.ln, ∀ y < 2 ^ lb * 4, Slot.G (V j) (2 ^ (a + 2) * y) = Slot.G (V' j) (2 ^ (a + 2) * y) := fun j l y m =>
    (h j l _ (by rw [e, show a + (lb + 4) = a + 2 + (lb + 2) by omega, pow_add 2 (a + 2), pow_add 2 lb]; exact Nat.mul_lt_mul_of_pos_left m (by positivity))).1
  refine ⟨u, fun J l => ?_, fun J l => ?_⟩
  · have : J / 2 ^ S.ln < 2 ^ lb * 2 := Nat.div_lt_of_lt_mul (by rwa [← mul_assoc, ← pow_add])
    rw [Slot.pr2, Slot.pr2, v _ (Nat.mod_lt _ (by positivity)) _ (by omega), v _ (Nat.mod_lt _ (by positivity)) _ (by rw [pow_succ]; omega)]
  · rw [Slot.anc, Slot.anc, show S.xw V a lb J = S.xw V' a lb J from funext fun t => u _ (Nat.mod_lt _ (by positivity)) _ (by
      have := Nat.div_lt_of_lt_mul (pow_add 2 _ _ ▸ l); have := Nat.mul_le_mul_left (2 ^ lb) (Nat.le_of_lt_succ (brev_lt 4 t)); rw [pow_add]; omega)]
theorem lan_ext {S : Slot Q} {a lb} {V V' : ℕ → T2 Q} (e : ∀ j < 2 ^ S.ln, ∀ y < 2 ^ (lb + 4), V j 3 (2 ^ a * y) = V' j 3 (2 ^ a * y)) (J) : S.lan V a lb J = S.lan V' a lb J := by
  rw [Slot.lan, Slot.lan]; split_ifs with q; swap; rfl
  exact e _ (Nat.mod_lt _ (by positivity)) _ (show _ + 0 < _ from Nat.div_lt_of_lt_mul (by
    have := Nat.pow_le_pow_right two_pos (Nat.sub_le (S.ln + lb) 1); rw [← pow_add, ← add_assoc, pow_add 2 _ 4]; omega))
theorem tT_eq {kt kp} : ∀ k j, PadCensus.tT kt kp k j = tT kt kp k j
  | 0, _ => rfl
  | k + 1, _ => by rw [PadCensus.tT, tT, tT_eq k]
variable (un : Msg → ℕ → Q) {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
/-- if the test passes, every honest table g has a builder, which differs from g in bits of free words only -/
theorem bdL (h : GoodT f P TB D 4 q u r p v s) (y : lb + 4 ≤ f.sp) (m : 4096 ≤ c.n) (k : lzOK f p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (pub : Msg → ℕ → ℕ → Q) (L T : Msg → ℕ → Q × Q) (x c0)
    (t : PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 (2 ^ (lb + 4)) ((PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.iL (k1L f) la (f.gg + lb) (ktL f lb la) (fun k => kpT f 4 (f.gg + k)) ++ [])).map D.lw) = true) :
    let Z := mkL c f P D; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Lift V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preL (f.sp - 4 - lb) lb la (T x) (c.src f.X) c0 (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    ∀ g, Z.Hon N (fun x => (kl f).x (pub x)) Rel Y x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, Z.Bd N (fun x => (kl f).x (pub x)) Rel Y x (fix Q 32) (brev f.sp s0) W ∧ ∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
      (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b := by
  intro Z N Rel Y g H z
  obtain ⟨_, _, C⟩ := cen_of (Z := Z) (Rel := Rel) (Y := Y) (x := x) (pub := pub) (L0 := lvM c un f q p) h.ok.2 ⟨h.num.2.2.2.2.2.2.2, h.num.2.2.2.2.2.1⟩ ⟨rfl, rfl, rfl⟩ ⟨k.1, by have := (h.lv.2.2.2.1.fit m).2.2.2.2.1; rw [h.lv.2.2.2.2.2.1] at this; show 2 * p.k ≤ _; rw [pow_succ]; omega, k.2⟩ (fun V V' e => by
    have := rel_ext (S := (soS (shO f) ((kl f).slot P.z12))) (a := f.sp - 4 - lb) (la := la) (T := T x) (by show f.sp = _; omega) e
    exact ⟨this.1, fun R J l => by rw [← this.2.1 _ (by omega), ← this.2.1 _ (by omega), ← this.2.2 _ l]; exact R J l⟩) t
  exact MkG.bd_ex (lz dK un h m k.1 rfl) C H z
/-- the same, for the top with the product tree, and with any values sv in the free words that the run does not use -/
theorem bdS_spare (sv : ℕ → Q) (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp) (m : 4096 ≤ c.n) (k : lzOK f p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (pub : Msg → ℕ → ℕ → Q) (L T : Msg → ℕ → Q × Q) (x c0)
    (t : PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 (2 ^ (lb + 4)) ((PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.tT (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (f.gg + lb) 0 ++
      PadCensus.iL (k1L f + k2S f lb) la (f.gg + lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)) ++ [])).map D.lw) = true) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    ∀ g, Z.Hon N (fun x => (kl f).x (pub x)) Rel Y x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, Z.Bd N (fun x => (kl f).x (pub x)) Rel Y x (fix Q 32) (brev f.sp s0) W ∧ (∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
      (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b) ∧
      ∀ α, ∀ j < 2 ^ f.gg, ∀ s < 2 ^ f.sp, ∀ n, PadCensus.rd P.z12 f.C f.H adv 3 s = some n → prod n = none → role n = 0 ∨ (Z.I1 N Y).length + 3 ≤ role n →
        let S := soS (shO f) ((kl f).slot P.z12); S.val (S.env ((kl f).x (pub x)) N.nJ (N.bits (W α)) j) 3 (brev f.sp s) = sv n := by
  intro Z N Rel Y g H z
  rw [tT_eq] at t
  obtain ⟨_, _, C, V⟩ := cen_spare sv (Z := Z) (Rel := Rel) (Y := Y) (x := x) (pub := pub) (L0 := lvM c un f q p) h.ok.2 ⟨h.num.2.2.2.2.2.2.2, h.num.2.2.2.2.2.1⟩ ⟨rfl, rfl, rfl⟩ ⟨k.1, by have := (h.lv.2.2.2.1.fit m).2.2.2.2.1; rw [h.lv.2.2.2.2.2.1] at this; show 2 * p.k ≤ _; rw [pow_succ]; omega, k.2⟩ (fun V V' e => by
    have := rel_ext (S := (soS (shO f) ((kl f).slot P.z12))) (a := f.sp - 4 - lb) (la := la) (T := T x) (by show f.sp = _; omega) e
    exact ⟨⟨this.1, fun J l => this.2.1 _ (by omega)⟩, fun R => ⟨R.1.trans (Multiset.map_congr rfl fun J l => by rw [this.2.1 _ (by have := mem_range.mp l; omega), lan_ext this.1]),
      fun J l => by rw [← this.2.1 _ (by omega), ← this.2.2 _ l]; exact R.2 J l⟩⟩) t
  obtain ⟨W, a, b, v⟩ := MkG.bd_val (sz dK un h m k.1 rfl) C H z
  refine ⟨W, a, b, fun α j l s ls n e p y => ?_⟩
  obtain ⟨_, r, o⟩ := V 3 (brev f.sp s) n (by rwa [brev_brev ls])
  exact (v α j l _ _ _ r).trans (o p y α)
/-- every honest table of the top with the product tree has a builder -/
theorem bdS (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp) (m : 4096 ≤ c.n) (k : lzOK f p.k (brev f.sp s0) ∧ s0 < 2 ^ f.sp) (pub : Msg → ℕ → ℕ → Q) (L T : Msg → ℕ → Q × Q) (x c0)
    (t : PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 (2 ^ (lb + 4)) ((PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.tT (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (f.gg + lb) 0 ++
      PadCensus.iL (k1L f + k2S f lb) la (f.gg + lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)) ++ [])).map D.lw) = true) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    ∀ g, Z.Hon N (fun x => (kl f).x (pub x)) Rel Y x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, Z.Bd N (fun x => (kl f).x (pub x)) Rel Y x (fix Q 32) (brev f.sp s0) W ∧ ∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
      (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b :=
  fun g H z => (bdS_spare un 0 h y m k pub L T x c0 t g H z).imp fun _ h => ⟨h.1, h.2.1⟩
#print axioms bdL
#print axioms bdS
end TowerProofs.ReferenceVerifier
