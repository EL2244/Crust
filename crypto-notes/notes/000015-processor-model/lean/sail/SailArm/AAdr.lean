import SailArm.DecASum
import SailArm.Program
/-! # adrp, add -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

def adrpImm (w : BitVec 32) : W := ((w.extractLsb' 5 19 +++ w.extractLsb' 29 2) +++ 0#12).signExtend 64
theorem a_decAdrp (w : BitVec 32) (h : w &&& 0x9f000000#32 = 0x90000000#32) :
    Decodes w (decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel (w.extractLsb' 0 5) (w.extractLsb' 5 19) (w.extractLsb' 29 2) 1#1) := by
  refine ⟨?_, fun σ c s Q q => ?_⟩
  case refine_2 =>
    sail_run until [__DecodeA64_DataProcImm]
    clause h
    · have t := c.toTotal; sail_run [s]; exact ⟨rfl, rfl⟩
    sail_run until [decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel]
    exact q.mono fun _ _ x => by sail_run; exact x
theorem a_page (x : W) : BitVec.updateSubrange' x 0 12 0#12 = x &&& ~~~0xfff#64 := by
  simp [BitVec.updateSubrange', BitVec.and_comm]
theorem a_adrp (d : BitVec 5) (hi : BitVec 19) (lo : BitVec 2) (s : State) :
    Does (decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel d hi lo 1#1) [] s
      ⟨updX s.reg d.toNat ((s.rip &&& ~~~0xfff#64) + ((hi +++ lo) +++ 0#12).signExtend 64), s.mem, s.rip + 4⟩ ⟨s.rip, 0, 0, false, []⟩ := by
  have h2 := trivial
  open_does
  sail_run [hpc, a_page]
  post_plain
  exact hr.setX d.isLt rfl
theorem a_addLo (d : BitVec 5) (hd : d.toNat < 31) (imm : BitVec 12) (s : State) :
    Does (decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate d d imm 0#1 0#1 0#1 1#1) [] s
      ⟨updX s.reg d.toNat (s.reg (xLoc d.toNat) + imm.setWidth 64), s.mem, s.rip + 4⟩ ⟨s.rip, 0, 0, false, []⟩ := by
  have h2 := trivial
  open_does
  sail_run
  post_plain
  refine hr.setX d.isLt ?_
  rw [awc_fst _ _ _ (by omega), hr.x _ hd]; simp

def adrOk (w w' : BitVec 32) : Bool :=
  w &&& 0x9f000000#32 == 0x90000000#32 && w' &&& 0xffc00000#32 == 0x91000000#32 && w'.extractLsb' 0 5 == w.extractLsb' 0 5 && w'.extractLsb' 5 5 == w.extractLsb' 0 5 &&
    decide ((w.extractLsb' 0 5).toNat < 31)
theorem ne (w : BitVec 32) (_ _ : Nat) (h : w.extractLsb' 24 5 ≠ 0b10110#5) : eret w = false := by
  refine beq_false_of_ne fun e => h ?_
  rw [show w.extractLsb' 24 5 = (w.extractLsb' 12 20).extractLsb' 12 5 by ext i hi; simp [show i < 20 - 12 by omega, show 12 + i < 20 by omega, ← Nat.add_assoc], e]; rfl
theorem adr_sound (w w' : BitVec 32) (ok : adrOk w w' = true) : RefinesAdr w w' (w.extractLsb' 0 5).toNat (adrpImm w + (w'.extractLsb' 10 12).setWidth 64) := by
  simp only [adrOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h, h'⟩, e1⟩, e2⟩, hd⟩ := ok
  have m : w' &&& 0x7f800000#32 = 0x11000000#32 := by
    rw [show 0x7f800000#32 = 0xffc00000#32 &&& 0x7f800000#32 from rfl, ← BitVec.and_assoc, h']; rfl
  have d2 := dASum0 w' m
  rw [e1, e2, slice_known h' 22 1 (by decide), slice_known h' 31 1 (by decide)] at d2
  intro T σ s s' e μ x l disp sym u R C C' hs mn ho h1 h2 B
  obtain ⟨μ, lks, h1, h2, -⟩ := unseen_step mn h1 h2
  rw [ho] at h1
  generalize hD : w.extractLsb' 0 5 = d at *
  simp [A64.sem, ours, MemOp.addr] at h1
  subst h1
  obtain ⟨rfl, he⟩ := step_plain h2
  obtain ⟨rip, addr, size, st, lk⟩ := e
  cases he
  have A (r) : Allowed T ⟨r, 0, 0, false, []⟩ := nofun
  have r4 : (s.rip + 4).toNat = s.rip.toNat + 4 := by simp; omega
  have r8 : s.rip + 4 + 4 = s.rip + 8 := BitVec.add_assoc ..
  obtain ⟨τ, a1, R1, F1, S1, T1⟩ := ((hD ▸ a_adrp d _ _ s).exec (a_decAdrp w h)).step (ne w 24 5 (by rw [slice_known h 24 5 (by decide)]; decide)) R C nofun (A _) (by dsimp only; omega)
  obtain ⟨υ, a2, R2, F2, S2, T2⟩ := ((a_addLo d hd _ _).exec d2).step (ne w' 24 5 (by rw [slice_known h' 24 5 (by decide)]; decide)) R1 (C'.frame (A _) F1) nofun (A _) (by dsimp only; rw [r8]; simp; omega)
  refine ⟨υ, by simp only [Bind.bind, EStateM.bind, a1, a2], ?_, fun p _ => (F2 p nofun).trans (F1 p nofun), S1.trans S2, T2.trans ((List.append_nil _).trans T1)⟩
  ours_simp [hs]
  dsimp only at R2
  rw [r8, hD] at R2
  have : ∀ a b, updX (updX s.reg d.toNat a) d.toNat (updX s.reg d.toNat a (xLoc d.toNat) + b) = updX s.reg d.toNat (a + b) := by
    intro a b; funext x; simp only [updX, if_neg (Nat.ne_of_lt hd), upd, if_true]; split <;> rfl
  rw [this, BitVec.add_assoc] at R2
  exact R2
theorem adrPair : Adr := fun w w' d pc t ⟨a, b, c, e, f, g, h⟩ => ⟨_, e ▸ adr_sound w w' (by
  simp only [adrOk, a, b, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, e, f, g]; simp; omega), h⟩

/-! adr and adrp alone -/
theorem adrp (d : BitVec 5) (hi : BitVec 19) (lo : BitVec 2) (op : BitVec 1) (ok : (op == 1#1) = true) :
    Body (decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel d hi lo op) [] (.adrp d.toNat) (some (((hi +++ lo) +++ 0#12).signExtend 64)) := by
  cases eq_of_beq ok
  open_body
  obtain ⟨t, ad, rfl, hp, hl⟩ := L _ rfl
  cases t <;> simp [A64.sem, ours] at h1
  take_sem
  simp [place, *] at hp; subst hp
  obtain ⟨rfl, rfl⟩ := step_plain h2
  ours_simp [hl]
  rw [show (18446744073709547520#64 : W) = ~~~0xfff#64 from rfl, BitVec.add_comm s.rip, page_add _ _ (by
    simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; split <;> omega), BitVec.add_comm]
  exact a_adrp d hi lo s
theorem adr (d : BitVec 5) (hi : BitVec 19) (lo : BitVec 2) (op : BitVec 1) (ok : (op == 0#1) = true) :
    Body (decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel d hi lo op) [] (.adr d.toNat) (some ((hi +++ lo).signExtend 64)) := by
  cases eq_of_beq ok
  open_body
  obtain ⟨t, ad, rfl, hp, hl⟩ := L _ rfl
  cases t <;> simp [A64.sem, ours] at h1
  take_sem
  simp [place, *] at hp; subst hp
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run [hpc]
  post_plain
  ours_simp [hl]
  exact hr.setX d.isLt rfl

end SailArm
