import SailX86.Decode
/-! # VEX and EVEX: from the first byte to the clause of the opcode -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
@[sail_spec] theorem peek_vex (h : Sys T σ) (c : Code T pc bs σ) (l : (get σ decode_pos - pc).toNat + 1 ≤ bs.length) :
    vex_peek_modrm () σ = .ok (bs.getD (get σ decode_pos - pc).toNat 0#8) σ := WP.eq (by
  have t := h.toTotal
  sail_run; refine ⟨rfl, ?_⟩; simp only [set_set, BitVec.add_sub_cancel, set_get t])
@[sail_spec] theorem peek_legacy (h : Sys T σ) (c : Code T pc bs σ) (l : (get σ decode_pos - pc).toNat + 1 ≤ bs.length) :
    peek_modrm () σ = .ok (bs.getD (get σ decode_pos - pc).toNat 0#8) σ := WP.eq (by
  have t := h.toTotal
  sail_run; refine ⟨rfl, ?_⟩; simp only [set_set, BitVec.add_sub_cancel, set_get t])
theorem bit_of {x : W} {lo n : Nat} {v : BitVec n} (h : x.extractLsb' lo n = v) (k : Nat) (hk : k < n) : x.extractLsb' (lo + k) 1 = v.extractLsb' k 1 := by rw [← h, slice_slice _ (by omega)]
@[sail_spec] theorem avx_on (h : Cfg σ) : avx_enabled () σ = .ok true σ := WP.eq (by
  have a := bit_of h.xcr0 0 (by omega); have b := bit_of h.xcr0 1 (by omega)
  sail_run [h.osxsave, a, b]; sail_rfl)
@[sail_spec] theorem ts_off (h : Cfg σ) : check_cr0_ts () σ = .ok () σ := WP.eq (by have a := bit_of h.ts 1 (by omega); sail_run [a]; sail_rfl)
@[sail_spec] theorem sse_on (h : Cfg σ) : check_cr0_sse () σ = .ok () σ := WP.eq (by have a := bit_of h.ts 1 (by omega); have b := bit_of h.ts 0 (by omega); sail_run [a, b]; sail_rfl)
theorem avx512_on (h : Cfg σ) (f : Need.avx512.holds σ) : avx512_enabled () σ = .ok true σ := WP.eq (by
  have a := bit_of f.2.2.2.2 0 (by omega); have b := bit_of f.2.2.2.2 1 (by omega); have c := bit_of f.2.2.2.2 2 (by omega)
  sail_run [a, b, c]; sail_rfl)

@[reducible] def _root_.Isa.X86.Dec.VH.pfx (h : VH) : Prefixes :=
  { default_prefixes () with vex_present := true, rex_r := h.r, rex_x := h.x, rex_b := h.b, vex_w := h.w, rex_w := h.w, vex_vvvv := h.v, vex_l := h.l,
                             has_opsize := h.pp == 1#2, has_rep := h.pp == 2#2, has_repne := h.pp == 3#2, has_rex := true }
def vexForms (map : Nat) (op : Byte) (mp : MandatoryPrefix) : BitVec 16 := if map = 1 then vex_forms_0f op mp else if map = 2 then vex_forms_0f38 op mp else vex_forms_0f3a op mp
def kReg (map op : Nat) : Bool := if map = 1 then (65 ≤ op && op ≤ 71 && op != 67) || op == 74 || op == 75 || (144 ≤ op && op ≤ 146) || op == 152 || op == 153 else map == 3 && 48 ≤ op && op ≤ 51
def fmaOp (op : Nat) : Bool := 150 ≤ op && op ≤ 159 || 166 ≤ op && op ≤ 175 || 182 ≤ op && op ≤ 191
/-- The checks of Sail's vex_check_form pass (mr: the byte behind the opcode); opcodes of other extensions are left out -/
def vexOk (fs : List Need) (map : Nat) (op : Byte) (pfx : Prefixes) (mr : Byte) : Bool :=
  let mem := !(map == 1 && op == 0x77#8) && mr.extractLsb' 6 2 != 3#2
  (map == 1 || map == 2 || map == 3) &&
  (vexForms map op (get_mandatory_prefix pfx)).getLsbD ((if pfx.vex_l then 8 else 0) + (if pfx.vex_w then 4 else 0) + (if pfx.vex_vvvv != 0 then 2 else 0) + (if mem then 1 else 0)) &&
  vex_digit_valid map op (mr.extractLsb' 3 3).toNat &&
  (!kReg map op.toNat || pfx.rex_r == 0#1 && pfx.vex_vvvv < 8) &&
  (if vex_opmask_insn map op.toNat then fs.contains .avx512
   else if map = 2 then op.toNat != 19 && (op.toNat < 80 || (83 < op.toNat && op.toNat < 144) || 223 < op.toNat || (fmaOp op.toNat && fs.contains .fma) ||
     (219 < op.toNat && fs.contains (if pfx.vex_l then .vaes else .aesni)))
   else map != 3 || (op.toNat != 29 && op.toNat != 68 && (op.toNat != 206 || fs.contains .gfni) && op.toNat != 207 && op.toNat != 223))
theorem access_lsb (x : BitVec n) (i : Nat) : (x.extractLsb' i 1 = 1#1) = (x.getLsbD i = true) := by
  apply propext; constructor <;> intro h
  · simpa using congrArg (·.getLsbD 0) h
  · ext j hj; obtain rfl : j = 0 := by omega
    simp [← BitVec.getLsbD_eq_getElem, h]
theorem vexValid {map : Nat} {op : Byte} {pfx : Prefixes} (h : Sys T σ) (c : Code T pc bs σ) (p : get σ decode_pos = pc + BitVec.ofNat 64 k) (l : k < bs.length ∨ map = 1 ∧ op = 0x77#8)
    (ok : vexOk fs map op pfx (bs.getD k 0#8) = true) : vex_form_valid map op pfx σ = .ok true σ := by
  have len := c.1.1
  simp only [vexOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨m, f⟩, -⟩, -⟩, -⟩ := ok
  have z : vexForms map op (get_mandatory_prefix pfx) ≠ 0#16 := fun e => by rw [e] at f; simp at f
  refine WP.eq ?_
  rcases m with (rfl | rfl) | rfl <;> simp only [vexForms, seval, if_true, if_false] at f z <;> by_cases o : op = 0x77#8 <;> (try subst o) <;>
    (try (have l := l.resolve_right (fun a => by first | exact o a.2 | omega))) <;> sail_run [p, z, *] <;> refine ⟨?_, rfl⟩ <;> rw [beq_iff_eq, access_lsb] <;>
    refine (congrArg (BitVec.getLsbD _) ?_).trans f <;> generalize bs.getD k 0#8 = mr <;>
    cases pfx.vex_l <;> cases pfx.vex_w <;> by_cases a : pfx.vex_vvvv = 0 <;> by_cases b : mr.extractLsb' 6 2 = 3#2 <;> simp [*]
theorem vexFeature {map : Nat} {op : Byte} {pfx : Prefixes} (h : Cfg σ) (F : ∀ f ∈ fs, f.holds σ) (ok : vexOk fs map op pfx mr = true) : vex_feature_present map op pfx σ = .ok true σ := by
  simp only [vexOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨m, -⟩, -⟩, -⟩, f⟩ := ok
  refine WP.eq ?_
  split at f
  · obtain ⟨a, b, c, d, _⟩ := F _ (List.contains_iff_mem.1 f)
    sail_run! [*] <;> sail_rfl
  · by_cases a : map = 2 ∧ 219 < op.toNat ∧ op.toNat ≤ 223
    · obtain ⟨rfl, a, b⟩ := a
      have : fs.contains (if pfx.vex_l then .vaes else .aesni) = true := by simp [fmaOp] at f ⊢; exact (f.2.resolve_left (by omega)).2
      have := F _ (List.contains_iff_mem.1 this)
      have o : op.toNat ≠ 19 ∧ op.toNat ≠ 207 ∧ op.toNat ≠ 219 := by omega
      cases l : pfx.vex_l <;> simp only [l, Need.holds, if_true, if_false, Bool.false_eq_true] at this <;> sail_run! [*] <;> first | sail_rfl | omega
    by_cases g : map = 3 ∧ op.toNat = 206
    · obtain ⟨rfl, g⟩ := g
      have : get σ has_gfni = true := F .gfni (by simpa [g] using f)
      sail_run! [*] <;> first | sail_rfl | omega
    by_cases z : map = 2 ∧ fmaOp op.toNat = true
    · obtain ⟨rfl, z⟩ := z
      have : get σ has_fma = true := F .fma (by simp [fmaOp] at f z ⊢; exact ((f.2.resolve_right (by omega)).resolve_left (by omega)).2)
      simp [fmaOp] at z
      have o : op.toNat ≠ 19 ∧ op.toNat ≠ 207 ∧ op.toNat ≠ 219 := by omega
      sail_run! [*] <;> first | sail_rfl | omega
    rcases m with (rfl | rfl) | rfl <;> simp [fmaOp] at f a g z <;> (try have : op.toNat ≠ 207 ∧ op.toNat ≠ 219 := by omega) <;> sail_run! [*] <;> first | sail_rfl | omega
theorem vexCheck {map : Nat} {op : Byte} {pfx : Prefixes} (h : Sys T σ) (c : Code T pc bs σ) (p : get σ decode_pos = pc + BitVec.ofNat 64 k) (l : k < bs.length ∨ map = 1 ∧ op = 0x77#8)
    (F : ∀ f ∈ fs, f.holds σ) (ok : vexOk fs map op pfx (bs.getD k 0#8) = true) : vex_check_form map op pfx σ = .ok pfx σ := by
  have len := c.1.1; have hc := h.toCfg
  have v1 := vexValid h c p l ok; have v2 := vexFeature hc F ok
  simp only [vexOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨m, -⟩, dg⟩, kr⟩, f⟩ := ok
  have o77 : (op = 0x77#8) = (op.toNat = 119) := by rw [← BitVec.toNat_inj]; rfl
  rw [o77] at l
  refine WP.eq ?_
  have v3 (e : vex_opmask_insn map op.toNat = true) := avx512_on hc (F _ (List.contains_iff_mem.1 (by rwa [if_pos e] at f)))
  have g : map = 2 → op.toNat < 144 ∨ 147 < op.toNat := by rintro rfl; simp [vex_opmask_insn, fmaOp] at f; omega
  clear f
  cases e : vex_opmask_insn map op.toNat <;> rcases m with (rfl | rfl) | rfl <;> simp [kReg] at kr l g <;>
  sail_run! [hc.long, p, dg, e] using [v1, v2, v3] <;> first | sail_rfl | omega | (exfalso; have : pfx.rex_r = 0#1 ∨ pfx.rex_r = 1#1 := bv1 _; grind)
theorem vvvv_nat (x : BitVec 4) : ((15 : Int) - x.toNat).toNat = 15 - x.toNat := by omega
def vexGo (map : Nat) (op : Byte) (pfx : Prefixes) : SailM Unit := if map = 1 then dispatch_vex_0f op pfx else if map = 2 then dispatch_vex_0f38 op pfx else dispatch_vex_0f3a op pfx
theorem vex_spec (H : vhd bs = some h) (hs : Sys T σ) (c : Code T pc bs σ) (p : get σ decode_pos = pc) (l : h.k < bs.length ∨ h.map = 1 ∧ h.op = 0x77#8) (F : ∀ f ∈ fs, f.holds σ)
    (ok : vexOk fs h.map h.op h.pfx (bs.getD h.k 0#8) = true) (q : WP (vexGo h.map h.op h.pfx) (set σ decode_pos (pc + BitVec.ofNat 64 h.k)) Q never) : WP (decode_execute ()) σ Q never := by
  have hc := hs.toCfg
  have v := vexCheck (σ := set σ decode_pos (pc + BitVec.ofNat 64 h.k)) (by sail_inv) (by sail_inv) (get_set_same ..) l (fun f a => Need.of_same (T := T) (same_set (by decide +kernel)) (F f a)) ok
  have m : h.map = 1 ∨ h.map = 2 ∨ h.map = 3 := by simp only [vexOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok; omega
  simp only [vhd] at H
  split at H
  · rename_i a; cases H
    have sc := (scan_spec (h := ⟨false, false, false, false, false, 0#1, 0#1, 0#1, 0xc5#8, 1⟩) (by simp only [hd, hdRex, a.1]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos ⟨by decide, by omega⟩]) hs c p).1
    sail_run [hc.long, vex_after_legacy_prefix, default_prefixes, decode_vex2] using [sc] until [vex_check_form]
    simp only [set_set, sail_simp, seval]
    rw [vvvv_nat]; refine .of_eq v ?_
    sail_run until [dispatch_vex_0f]; exact q
  · split at H <;> cases H
    rename_i a
    have sc := (scan_spec (h := ⟨false, false, false, false, false, 0#1, 0#1, 0#1, 0xc4#8, 1⟩) (by simp only [hd, hdRex, a.1]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos ⟨by decide, by omega⟩]) hs c p).1
    sail_run [hc.long, vex_after_legacy_prefix, default_prefixes] using [sc] until [vex_check_form]
    simp only [set_set, sail_simp, seval]
    rw [vvvv_nat]; refine .of_eq v ?_
    dsimp only at m q
    rcases m with m | m | m <;> rw [m] at q <;> sail_run! [m] until [dispatch_vex_0f, dispatch_vex_0f38, dispatch_vex_0f3a] <;> exact q
theorem vhd_lt (H : vhd bs = some h) : h.v < 16 ∧ h.k ≤ bs.length ∧ h.k ≤ 4 := by
  simp only [vhd] at H; repeat' split at H
  all_goals cases H
  all_goals dsimp only; omega

end SailX86
