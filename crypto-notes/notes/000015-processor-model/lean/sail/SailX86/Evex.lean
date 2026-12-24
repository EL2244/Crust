import SailX86.Vex
/-! # EVEX: the opcode is byte 4, ModRM byte 5 -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 4000000
@[reducible] def _root_.Isa.X86.Dec.EH.pfx (h : EH) : Prefixes :=
  { default_prefixes () with evex_present := true, has_rex := true, rex_r := h.r, rex_x := h.x, rex_b := h.b, evex_rr := h.rr, rex_w := h.w, vex_w := h.w, evex_vvvvv := h.v,
                             has_opsize := h.pp == 1#2, has_rep := h.pp == 2#2, has_repne := h.pp == 3#2, evex_z := h.z, evex_ll := h.ll, evex_b := h.bc, evex_aaa := h.aaa, vex_present := true }
theorem ehd_lt (H : ehd bs = some h) : h.v < 32 ∧ h.ll < 4 ∧ h.aaa < 8 ∧ 6 ≤ bs.length := by
  simp only [ehd] at H; split at H <;> cases H
  rename_i a; exact ⟨BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, a.2.1⟩
def evexForm (h : EH) (mr : Byte) : Option EvexForm :=
  (if h.map = 1 then evex_form_0f else if h.map = 2 then evex_form_0f38 else evex_form_0f3a) h.op h.pp (bool_to_bit h.w) (mr.extractLsb' 3 3) (mr.extractLsb' 6 2 == 3#2)
def extOk (fs : List Need) : EvexExt → Bool
  | .EXT_F | .EXT_BW | .EXT_DQ => true
  | .EXT_IFMA => fs.contains .ifma
  | .EXT_VBMI2 => fs.contains .vbmi2
  | .EXT_VBMI => fs.contains .vbmi
  | .EXT_VNNI => fs.contains .vnni
  | .EXT_VAES => fs.contains .vaes
  | _ => false
/-- The checks of Sail's evex_check_form pass; rounding control, gathers and other extensions are left out -/
def evexOk (fs : List Need) (h : EH) (mr : Byte) : Bool :=
  let reg := mr.extractLsb' 6 2 == 3#2
  (h.map == 1 || h.map == 2 || h.map == 3) && fs.contains .avx512 && (evexForm h mr).any fun f =>
    (!h.bc || !reg && f.bcst != 0) && (h.ll < 3 && (f.lengths == 0#3 || f.lengths.extractLsb' h.ll 1 == 1#1)) &&
    extOk fs (evex_extension h.map h.op h.pp (bool_to_bit h.w) (mr.extractLsb' 3 3)) &&
    (match f.vvvv with | .V_REG => true | .V_NONE => h.v == 0 | .V_VSIB => false) &&
    (h.aaa == 0 || match f.masking with | .K_NONE | .K_NONE_RM | .K_NONE_K => false | _ => true) &&
    (h.z == 0#1 || h.aaa != 0 && (match f.masking with | .K_ZERO => true | .K_ZERO_RM => reg | _ => false)) &&
    (!evex_kreg_destination h.map h.op h.pp || h.r == 0#1 && h.rr == 0#1) && (!evex_gpr_destination h.map h.op h.pp || h.rr == 0#1)
theorem extPresent (h : Cfg σ) (F : ∀ f ∈ fs, f.holds σ) (a : fs.contains .avx512 = true) (ok : extOk fs x = true) : evex_extension_present x sh σ = .ok true σ := by
  obtain ⟨a, b, c, d, _⟩ := F _ (List.contains_iff_mem.1 a)
  refine WP.eq ?_
  cases x <;> simp only [extOk, Bool.false_eq_true, List.contains_iff_mem] at ok <;> (try have e : _ = true := F _ ok) <;> cases sh <;> sail_run [*] <;> sail_rfl
theorem evexCheck {h : EH} (hs : Sys T σ) (c : Code T pc bs σ) (p : get σ decode_pos = pc + 5#64) (l : 6 ≤ bs.length)
    (F : ∀ f ∈ fs, f.holds σ) (ok : evexOk fs h (bs.getD 5 0#8) = true) : evex_check_form h.map h.op h.pfx σ = .ok h.pfx σ := by
  have hc := hs.toCfg; have t := hc.toTotal
  simp only [evexOk, Bool.and_eq_true, Option.any_eq_true] at ok
  obtain ⟨⟨m, av⟩, f, hf, ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := ok
  have st : set (set σ decode_pos (get σ decode_pos + 1#64)) decode_pos (pc + 5#64) = σ := by rw [set_set, ← p, set_get t]
  have x (sh) := extPresent (sh := sh) hc F av a3
  have pp : (if h.pp = 1#2 then 1#2 else if h.pp = 2#2 then 2#2 else if h.pp = 3#2 then 3#2 else 0#2) = h.pp := by generalize h.pp = y; revert y; decide
  obtain ⟨r, x', b, rr, z, w, bc, v, ll, aaa, map, pp', op⟩ := h
  obtain ⟨len, vv, mk, bst, rc⟩ := f
  generalize hmr : bs.getD 5 0#8 = mr at *
  simp only [Bool.or_eq_true, beq_iff_eq] at m
  have hl : ll = 0 ∨ ll = 1 ∨ ll = 2 := by simp at a2; omega
  refine WP.eq ?_
  rcases m with (rfl | rfl) | rfl <;> simp only [evexForm, seval, if_true, if_false] at hf
  all_goals
    sail_run [p, hmr, pp, hf] until [evex_extension_present, raise_UD]
    rcases hl with rfl | rfl | rfl <;> cases bc <;> simp at a1 a2 <;> sail_run! [p, hmr, pp, hf, a1] until [evex_extension_present]
    all_goals first | (exfalso; grind) | skip
    all_goals
      rw [st]; refine .of_eq (x _) ?_
      cases vv <;> simp only [Bool.false_eq_true, beq_iff_eq] at a4 <;> cases mk <;> simp at a5 a6 a7 a8 <;>
      sail_run! [hc.long, a4] <;> first | sail_rfl | (exfalso; have := bv1 z; have := bv1 r; have := bv1 rr; grind)
def evexGo (map : Nat) (op : Byte) (pfx : Prefixes) : SailM Unit := if map = 1 then dispatch_evex_0f op pfx else if map = 2 then dispatch_evex_0f38 op pfx else dispatch_evex_0f3a op pfx
theorem evex_spec (H : ehd bs = some h) (hs : Sys T σ) (c : Code T pc bs σ) (p : get σ decode_pos = pc) (F : ∀ f ∈ fs, f.holds σ)
    (ok : evexOk fs h (bs.getD 5 0#8) = true) (q : WP (evexGo h.map h.op h.pfx) (set σ decode_pos (pc + 5#64)) Q never) : WP (decode_execute ()) σ Q never := by
  have hc := hs.toCfg
  have F' : ∀ f ∈ fs, f.holds (set σ decode_pos (pc + 5#64)) := fun f a => Need.of_same (T := T) (same_set (by decide +kernel)) (F f a)
  have v := evexCheck (σ := set σ decode_pos (pc + 5#64)) (by sail_inv) (by sail_inv) (get_set_same ..) (ehd_lt H).2.2.2 F' ok
  simp only [evexOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  have m : h.map = 1 ∨ h.map = 2 ∨ h.map = 3 := by omega
  have on := avx512_on (σ := set σ decode_pos (pc + 5#64)) (by sail_inv) (F' _ (List.contains_iff_mem.1 ok.1.2))
  simp only [ehd] at H
  split at H <;> cases H
  rename_i a; obtain ⟨a0, a1, a2, a3⟩ := a
  have sc := (scan_spec (h := ⟨false, false, false, false, false, 0#1, 0#1, 0#1, 0x62#8, 1⟩) (by simp only [hd, hdRex, a0]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos ⟨by decide, by omega⟩]) hs c p).1
  sail_run [hc.long, vex_after_legacy_prefix, default_prefixes, a2, a3] using [sc] until [avx512_enabled]
  simp only [set_set, sail_simp, seval]
  refine .of_eq on ?_
  sail_run until [evex_check_form]
  refine .of_eq v ?_
  dsimp only at m q
  rcases m with m | m | m <;> rw [m] at q <;> sail_run [m] until [dispatch_evex_0f, dispatch_evex_0f38, dispatch_evex_0f3a] <;> exact q

end SailX86
