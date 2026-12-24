import SailArm.SveAdd
import SailArm.ALogic
/-! # SVE read at 128 bits: pairs of elements, moves, shifts, predicates, on vectors of any length -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem upd_pair {N k : Nat} (b : BitVec N) (x y : BitVec k) (lo lo' lo'' : Nat) (h : lo' = lo + k) (h' : lo'' = lo) :
    BitVec.updateSubrange' (BitVec.updateSubrange' b lo k x) lo' k y = BitVec.updateSubrange' b lo'' (k + k) (y ++ x) := by
  subst h h'; ext i hi; simp only [← BitVec.getLsbD_eq_getElem, getLsbD_update, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)
theorem pair_lo {N k : Nat} {r : BitVec N} {x y : BitVec k} (h : r.extractLsb' lo (k + k) = y ++ x) : r.extractLsb' lo k = x := by
  ext i hi; have := congrArg (·.getLsbD i) h; simpa [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi, show i < k + k by omega] using this
theorem pair_hi {N k : Nat} {r : BitVec N} {x y : BitVec k} (h : r.extractLsb' lo (k + k) = y ++ x) : r.extractLsb' (lo + k) k = y := by
  ext i hi; have := congrArg (·.getLsbD (k + i)) h; simpa [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi, Nat.add_assoc, show ¬ k + i < k by omega] using this
theorem idx0 (e : Nat) : (2 * (e : Int) + 0).toNat = 2 * e := by omega
theorem idx1 (e : Nat) : (2 * (e : Int) + 1).toNat = 2 * e + 1 := by omega
set_option hygiene false in
/-- The loop over pairs of elements of k bits, with lo and hi their values -/
macro "z_pairs " k:term:max lo:term:max hi:term:max " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine WP.elems (N := VL) (k := $k + $k) (n := VL / ($k + $k)) id (fun e => ($hi e : BitVec $k) ++ ($lo e : BitVec $k)) (by omega) (fun e b he he1 he2 => ?_) fun r hv => ?_
  · sail_run [subr63, idx0, idx1, $ls,*]
    exact ⟨rfl, _, rfl, upd_pair _ _ _ _ _ _ (by omega) (by omega)⟩
  z_done $k))

set_option hygiene false in
/-- z_done, where open_z has run to the end -/
macro "z_end" : tactic => `(tactic| (
  post_plain
  refine Regs.zvec (k := 64) hr (BitVec.isLt _) (by simp [isEsize]) ‹_› fun j hj => ?_))
theorem cadd_add (x y : W) : BitVec.ofInt 64 (x.toInt + y.toInt) = x + y := by rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
theorem cadd_sub (x y : W) : BitVec.ofInt 64 (x.toInt - y.toInt) = x - y := by rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.sub_eq_add_neg]
theorem xZCadd (d m : BitVec 5) (r270 : Bool) : BodyVL (fun VL => execute_CADD_Z_ZZ__ VL d.toNat 64 m.toNat (!r270) r270) (.zcadd 128 r270 64 d.toNat m.toNat) := by
  cases r270
  · open_z [eq_self]
    z_pairs 64 (fun e => (Zr σ d.toNat VL).extractLsb' (2 * e * 64) 64 - (Zr σ m.toNat VL).extractLsb' ((2 * e + 1) * 64) 64)
      (fun e => (Zr σ d.toNat VL).extractLsb' ((2 * e + 1) * 64) 64 + (Zr σ m.toNat VL).extractLsb' (2 * e * 64) 64) [cadd_add, cadd_sub]
    have a := pair_lo (hv 0 (by omega)); have b := pair_hi (hv 0 (by omega))
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp (disch := omega) only [ours, hr.el, BitVec.setWidth_eq, Zr_low, seval, id] at a b ⊢ <;> simp only [a, b]
  · open_z [eq_self]
    z_pairs 64 (fun e => (Zr σ d.toNat VL).extractLsb' (2 * e * 64) 64 + (Zr σ m.toNat VL).extractLsb' ((2 * e + 1) * 64) 64)
      (fun e => (Zr σ d.toNat VL).extractLsb' ((2 * e + 1) * 64) 64 - (Zr σ m.toNat VL).extractLsb' (2 * e * 64) 64) [cadd_add, cadd_sub]
    have a := pair_lo (hv 0 (by omega)); have b := pair_hi (hv 0 (by omega))
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp (disch := omega) only [ours, hr.el, BitVec.setWidth_eq, Zr_low, seval, id] at a b ⊢ <;> simp only [a, b]
theorem zCadd (size : BitVec 2) (rot : BitVec 1) (Zm Zdn : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_CADD_Z_ZZ__ size rot Zm Zdn) [.sve2] (.zcadd 128 (rot == 1#1) 64 Zdn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZCadd Zdn Zm _).body fun σ c F VL v Q q => ?_
  rcases bv1 rot with rfl | rfl <;> sve_decode execute_CADD_Z_ZZ__

set_option hygiene false in
macro "z_trn " p:term:max : tactic => `(tactic| (
  rcases hk with rfl | rfl
  · open_z [permute, List.range, List.range.loop]
    sail_run [show Int.ediv VL 64 = (VL / (32 + 32) : Nat) from rfl]
    z_pairs 32 (fun e => (Zr σ n.toNat VL).extractLsb' ((2 * e + $p) * 32) 32) (fun e => (Zr σ m.toNat VL).extractLsb' ((2 * e + $p) * 32) 32) [eq_self]
    have a := pair_lo (hv 0 (by omega)); have b := pair_hi (hv 0 (by omega)); have c := pair_lo (hv 1 (by omega)); have e := pair_hi (hv 1 (by omega))
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [ours, hr.el, wide_narrow, Zr_low, seval, id, List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at a b c e ⊢ <;> simp only [a, b, c, e]
  · open_z [permute, List.range, List.range.loop]
    z_pairs 64 (fun e => (Zr σ n.toNat VL).extractLsb' ((2 * e + $p) * 64) 64) (fun e => (Zr σ m.toNat VL).extractLsb' ((2 * e + $p) * 64) 64) [eq_self]
    have a := pair_lo (hv 0 (by omega)); have b := pair_hi (hv 0 (by omega))
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp (disch := omega) only [ours, hr.el, BitVec.setWidth_eq, Zr_low, seval, id, List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at a b ⊢ <;> simp only [a, b]))
theorem xZTrn1 (d n m : BitVec 5) (k : Nat) (hk : k = 32 ∨ k = 64) : BodyVL (fun VL => execute_TRN1_Z_ZZ__ VL d.toNat k m.toNat n.toNat 0) (.z3 128 .trn1 k d.toNat n.toNat m.toNat) := by
  z_trn 0
theorem zTrn1 (size : BitVec 2) (Zm : BitVec 5) (H : BitVec 1) (Zn Zd : BitVec 5) (ok : (size == 2#2 || size == 3#2) = true) :
    Body (decode_TRN1_Z_ZZ__ size Zm H Zn Zd) [.sve2] (.z3 128 .trn1 (sizeBits size) Zd.toNat Zn.toNat Zm.toNat) none := by
  simp only [Bool.or_eq_true, beq_iff_eq] at ok
  rcases ok with rfl | rfl <;> refine (xZTrn1 Zd Zn Zm _ (by decide)).body fun σ c F VL v Q q => ?_ <;> sve_decode execute_TRN1_Z_ZZ__
theorem xZTrn2 (d n m : BitVec 5) (k : Nat) (hk : k = 32 ∨ k = 64) : BodyVL (fun VL => execute_TRN2_Z_ZZ__ VL d.toNat k m.toNat n.toNat 1) (.z3 128 .trn2 k d.toNat n.toNat m.toNat) := by
  z_trn 1
theorem zTrn2 (size : BitVec 2) (Zm : BitVec 5) (H : BitVec 1) (Zn Zd : BitVec 5) (ok : (size == 2#2 || size == 3#2) = true) :
    Body (decode_TRN2_Z_ZZ__ size Zm H Zn Zd) [.sve2] (.z3 128 .trn2 (sizeBits size) Zd.toNat Zn.toNat Zm.toNat) none := by
  simp only [Bool.or_eq_true, beq_iff_eq] at ok
  rcases ok with rfl | rfl <;> refine (xZTrn2 Zd Zn Zm _ (by decide)).body fun σ c F VL v Q q => ?_ <;> sve_decode execute_TRN2_Z_ZZ__

theorem xZAndImm (d : BitVec 5) (imm : W) : BodyVL (fun VL => execute_AND_Z_ZI__ VL d.toNat imm) (.zlogicImm 128 .and 64 d.toNat imm) := by
  open_z [eq_self]
  z_loop (fun e => (Zr σ d.toNat VL).extractLsb' (e * 64) 64 &&& imm) [eq_self]
  rw [hr.lane (BitVec.isLt _) (by omega)]
theorem zAndImm (imm13 : BitVec 13) (Zdn : BitVec 5) (ok : maskOk (imm13.extractLsb' 12 1) (imm13.extractLsb' 0 6) = true) :
    Body (decode_AND_Z_ZI__ imm13 Zdn) [.sve2]
      (.zlogicImm 128 .and 64 Zdn.toNat (bitmask (imm13.extractLsb' 12 1) (imm13.extractLsb' 0 6) (imm13.extractLsb' 6 6) 1#1)) none := by
  obtain ⟨a, b⟩ := bitmask_eq 1#1 _ _ (imm13.extractLsb' 6 6) (by simpa using ok)
  rw [b]
  refine (xZAndImm Zdn _).body fun σ c F VL v Q q => ?_
  have ht := c.toTotal
  rcases v.cases with rfl | rfl | rfl | rfl | rfl
  all_goals
    sail_run [F.1, F.2.1] using [v.2] until [DecodeBitMasks]
    rw [join1_access]
    refine a_masks (M := 64) a fun t => ?_
    sail_run until [execute_AND_Z_ZI__]
    exact q

theorem xZMov (d n : BitVec 5) : BodyVL (fun VL => execute_MOVPRFX_Z_Z__ VL d.toNat n.toNat) (.zmov 128 d.toNat n.toNat) := by
  open_z [eq_self]
  z_end
  ours_simp [hr.lane, BitVec.setWidth_eq, Zr_low]
theorem zMovprfx (Zn Zd : BitVec 5) (_ : true = true) :
    Body (decode_MOVPRFX_Z_Z__ Zn Zd) [.sve2] (.zmov 128 Zd.toNat Zn.toNat) none := by
  refine (xZMov Zd Zn).body fun σ c F VL v Q q => ?_
  sve_decode execute_MOVPRFX_Z_Z__
theorem xZOrr (d n m : BitVec 5) : BodyVL (fun VL => execute_ORR_Z_ZZ__ VL d.toNat m.toNat n.toNat) (if n == m then .zmov 128 d.toNat n.toNat else .z3 128 .orr 64 d.toNat n.toNat m.toNat) := by
  split
  · cases eq_of_beq ‹_›
    open_z [eq_self]
    z_end
    ours_simp [hr.lane, BitVec.setWidth_eq, BitVec.or_self, Zr_low]
  · open_z [eq_self]
    z_end
    ours_simp [hr.lane, BitVec.setWidth_eq, BitVec.extractLsb'_or, Zr_low]
theorem zOrr (Zm Zn Zd : BitVec 5) (_ : true = true) :
    Body (decode_ORR_Z_ZZ__ Zm Zn Zd) [.sve2] (if Zn == Zm then .zmov 128 Zd.toNat Zn.toNat else .z3 128 .orr 64 Zd.toNat Zn.toNat Zm.toNat) none := by
  refine (xZOrr Zd Zn Zm).body fun σ c F VL v Q q => ?_
  sve_decode execute_ORR_Z_ZZ__

@[sail_spec] theorem urange63_spec (q : Q 0 σ) : WP (undefined_range 0 63) σ Q F := by unfold WP; exact q
theorem rep_slice (x : W) (n j : Nat) (h : j < n) (hn : N = 64 * n) : ((BitVec.replicate n x).setWidth N).extractLsb' (j * 64) 64 = x := by
  subst hn; ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_replicate, hi, decide_true, Bool.true_and]
  rw [decide_eq_true (by omega), show (j * 64 + i) % 64 = i by omega]; rfl
theorem xZDup (d n : BitVec 5) (i : Nat) (hi : i < 2) : BodyVL (fun VL => execute_DUP_Z_Zi__ VL d.toNat 64 i n.toNat) (.zdupEl 128 64 d.toNat n.toNat i) := by
  open_z [hi]
  all_goals first | omega | skip
  z_end
  ours_simp [hr.el, BitVec.setWidth_eq, Zr_low]
  exact (rep_slice _ _ j (by show j < VL / 64; omega) (by show VL = 64 * (VL / 64); omega)).symm
theorem zDup (imm2 : BitVec 2) (tsz Zn Zd : BitVec 5) (ok : (imm2 == 0#2 && (tsz == 8#5 || tsz == 24#5)) = true) :
    Body (decode_DUP_Z_Zi__ imm2 tsz Zn Zd) [.sve2] (.zdupEl 128 64 Zd.toNat Zn.toNat (tsz.toNat / 16)) none := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨rfl, rfl | rfl⟩ := ok <;> refine (xZDup Zd Zn _ (by decide)).body fun σ c F VL v Q q => ?_ <;> sve_decode execute_DUP_Z_Zi__

theorem sel_on {VL e : Nat} {x : BitVec (VL / 8)} {b : Bool} (a : b = false → ∀ e < VL / 64, (~~~x).extractLsb' (e * 8) 1 = 0#1) (h : b = false) (he : e < VL / 64) : x.extractLsb' (e * 8) 1 = 1#1 := by
  have := congrArg (·.getLsbD 0) (a h e he)
  ext i hi; simpa [← BitVec.getLsbD_eq_getElem, show i = 0 by omega, show e * 8 < VL / 8 by omega] using this
theorem xZSel (d n m : BitVec 5) (g : BitVec 4) : BodyVL (fun VL => execute_SEL_Z_P_ZZ__ VL d.toNat 64 m.toNat n.toNat g.toNat) (.zsel 128 64 d.toNat g.toNat n.toNat m.toNat) := by
  have hg := g.isLt
  open_z [show ¬ 16 ≤ g.toNat by omega]
  all_goals
    refine WP.elems (N := VL) (k := 64) (n := VL / 64) id (fun e => if (Pr σ g.toNat (VL / 8)).extractLsb' (e * 8) 1 = 1#1 then (Zr σ n.toNat VL).extractLsb' (e * 64) 64 else (Zr σ m.toNat VL).extractLsb' (e * 64) 64)
      (by omega) (fun e b he he1 he2 => ?_) fun r hv => ?_
    · sail_run! <;> refine ⟨rfl, _, rfl, ?_⟩ <;> dsimp only [id] <;> refine congrArg _ ?_ <;> first | (simp_all; done) | exact absurd (sel_on ‹_› ‹_› he) ‹_›
    z_done 64
    rw [show r.extractLsb' (j * 64) 64 = _ from hv j (by omega)]
    ours_simp [hr.el, BitVec.setWidth_eq, Zr_low, Pr_low]
    exact hr.active (by omega) (by omega)
theorem zSel (size : BitVec 2) (Zm : BitVec 5) (Pv : BitVec 4) (Zn Zd : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_SEL_Z_P_ZZ__ size Zm Pv Zn Zd) [.sve2] (.zsel 128 64 Zd.toNat Pv.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZSel Zd Zn Zm Pv).body fun σ c F VL v Q q => ?_
  sve_decode execute_SEL_Z_P_ZZ__

theorem xZLsl (d n : BitVec 5) (k : Nat) : BodyVL (fun VL => execute_LSL_Z_ZI__ VL d.toNat 64 n.toNat k) (.zshift 128 .lsl 64 d.toNat n.toNat k) := by
  open_z [eq_self]
  z_loop (fun e => (Zr σ n.toNat VL).extractLsb' (e * 64) 64 <<< k) [eq_self]
theorem tsz_cases : ∀ (h l : BitVec 2), h.getLsbD 1 = true → ∃ x : BitVec 3, h +++ l = 1#1 +++ x := by decide
theorem zLsl (tszh tszl : BitVec 2) (imm3 : BitVec 3) (Zn Zd : BitVec 5) (ok : tszh.getLsbD 1 = true) :
    Body (decode_LSL_Z_ZI__ tszh tszl imm3 Zn Zd) [.sve2] (.zshift 128 .lsl 64 Zd.toNat Zn.toNat ((tszh ++ tszl ++ imm3).toNat - 64)) none := by
  refine (xZLsl Zd Zn _).body fun σ c F VL v Q q => ?_
  rcases bv2 tszh with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;> rcases bv2 tszl with rfl | rfl | rfl | rfl <;> rcases bv3 imm3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    sve_decode execute_LSL_Z_ZI__
theorem shr_general (m : Int) (k : Nat) : _shr_int_general m k = m / 2 ^ k := by
  rw [_shr_int_general, if_pos (by simp)]; exact shiftr_nat ..
theorem xZSsra (d n : BitVec 5) (k : Nat) : BodyVL (fun VL => execute_SSRA_Z_ZI__ VL d.toNat 64 n.toNat k) (.zshift 128 .ssra 64 d.toNat n.toNat k) := by
  open_z [eq_self]
  z_loop (fun e => (Zr σ d.toNat VL).extractLsb' (e * 64) 64 + ((Zr σ n.toNat VL).extractLsb' (e * 64) 64).sshiftRight k) [shr_general, ofInt_sshr]
  have := narrow_sar (sh := k) ((V σ n.toNat).extractLsb' (j * 64) 64) (Nat.le_refl _) (by omega)
  rw [← this]; split
  · subst k; simp
  · rw [show min k (64 - 1) = k by omega]; simp
theorem zSsra (tszh tszl : BitVec 2) (imm3 : BitVec 3) (R U : BitVec 1) (Zn Zda : BitVec 5) (ok : tszh.getLsbD 1 = true) :
    Body (decode_SSRA_Z_ZI__ tszh tszl imm3 R U Zn Zda) [.sve2] (.zshift 128 .ssra 64 Zda.toNat Zn.toNat (128 - (tszh ++ tszl ++ imm3).toNat)) none := by
  refine (xZSsra Zda Zn _).body fun σ c F VL v Q q => ?_
  rcases bv2 tszh with rfl | rfl | rfl | rfl <;> (try (exact absurd ok (by decide))) <;> rcases bv2 tszl with rfl | rfl | rfl | rfl <;> rcases bv3 imm3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    sve_decode execute_SSRA_Z_ZI__

theorem xPFalse (d : BitVec 4) : BodyVL (fun VL => execute_PFALSE_P__ VL d.toNat) (.pfalse d.toNat) := by
  have hd := d.isLt
  open_z [show ¬ 16 ≤ d.toNat by omega]
  post_plain
  ours_simp
  refine hr.setP hd ?_
  rw [‹BitVec.extractLsb' 0 16 _ = _›]; simp
theorem pFalse (S : BitVec 1) (Pd : BitVec 4) (_ : true = true) : Body (decode_PFALSE_P__ S Pd) [.sve2] (.pfalse Pd.toNat) none := by
  refine (xPFalse Pd).body fun σ c F VL v Q q => ?_
  sve_decode execute_PFALSE_P__

theorem xPBic (d g n m : BitVec 4) : BodyVL (fun VL => execute_BIC_P_P_PP_Z VL d.toNat 8 g.toNat m.toNat n.toNat false) (.plogic .bic d.toNat g.toNat n.toNat m.toNat) := by
  have hd := d.isLt; have hg := g.isLt; have hn := n.isLt; have hm' := m.isLt
  open_z [show ¬ 16 ≤ d.toNat by omega, show ¬ 16 ≤ g.toNat by omega, show ¬ 16 ≤ n.toNat by omega, show ¬ 16 ≤ m.toNat by omega]
  refine WP.elems (N := VL / 8) (k := 1) (n := VL / 8) id (fun e => (Pr σ g.toNat (VL / 8)).extractLsb' e 1 &&& ((Pr σ n.toNat (VL / 8)).extractLsb' e 1 &&& ~~~(Pr σ m.toNat (VL / 8)).extractLsb' e 1))
    (by omega) (fun e b he he1 he2 => ?_) fun r hv => ?_
  · sail_run! [show ((e : Int) * 1).toNat = e by omega] <;> refine ⟨rfl, _, rfl, ?_⟩ <;> dsimp only [id] <;> refine congrArg _ ?_ <;>
      rcases bv1 ((Pr σ g.toNat (VL / 8)).extractLsb' e 1) with z | z <;> simp_all [show ∀ x : BitVec 1, 1#1 &&& x = x by decide]
  sail_run using [pset_spec ht v]
  post_plain
  ours_simp [pl]
  refine hr.setP hd ?_
  rw [‹BitVec.extractLsb' 0 16 _ = _›]
  ext i hi
  have := congrArg (·.getLsbD 0) (hv i (by omega))
  simp (disch := omega) only [Pr_low, ← hr.p _ hg, ← hr.p _ hn, ← hr.p _ hm'] at this
  simpa [← BitVec.getLsbD_eq_getElem, hi, show i < 64 by omega] using this.symm
theorem pBic (S : BitVec 1) (Pm Pg Pn Pd : BitVec 4) (_ : true = true) : Body (decode_BIC_P_P_PP_Z S Pm Pg Pn Pd) [.sve2] (.plogic .bic Pd.toNat Pg.toNat Pn.toNat Pm.toNat) none := by
  refine (xPBic Pd Pg Pn Pm).body fun σ c F VL v Q q => ?_
  sve_decode execute_BIC_P_P_PP_Z

end SailArm
