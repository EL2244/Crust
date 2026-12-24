import Isa.LinkHoles
/-! # The check of the link accepts two small programs and refuses changes of their bytes -/
namespace Isa.Link.Test
open Core

def s (m : X86.SMn) (ops : List Operand := []) : Instr := { mn := .s m, ops }
def a (i : A64.Ins) (ops : List Operand := []) : Instr := { mn := .a i, ops }
def block : Data := ⟨8, 8, [7]⟩

/-- test rdi, rdi; je 4; (padding) lea rax, data+8; lfence; ret -/
def x86 : Program := ⟨[s .test [.r 7 64, .r 7 64], s (.jcc .e) [.label (.code 4)], s .lea [.r 0 64, .mem { sym := some (.data 0), disp := 8 }], s .lfence, s .ret], [block], []⟩
def x86Bytes : List Byte := [0x48, 0x85, 0xff, 0x74, 0x0d, 0x0f, 0x1f, 0x00, 0x48, 0x8d, 0x05, 0xf9, 0, 0, 0, 0x0f, 0xae, 0xe8, 0xc3]
def x86Image (b : List Byte) : Image := ⟨false, b, [0, 3, 8, 15, 18, 19], [(0x100, block)]⟩

/-- the address of data+8 by adrp and add; bl 3, which lands on bti c before it; ret; (bti c) ret -/
def arm : Program := ⟨[a (.adr 1) [.mem { sym := some (.data 0), disp := 8 }], a .bl [.label (.code 3)], a .ret, a .ret], [block], []⟩
def armWords : List (BitVec 32) := [0xb0000001, 0x91006021, 0x94000002, 0xd65f03c0, 0xd503245f, 0xd65f03c0]
def armImage (w : List (BitVec 32)) : Image := ⟨true, w.flatMap fun x => (List.range 4).map fun k => x.extractLsb' (8 * k) 8, [0, 8, 12, 20, 24], [(0x1010, block)]⟩

def okX (b : List Byte) : Bool := partOk x86 (x86Image b) .standard 0 5
def okA (w : List (BitVec 32)) : Bool := partOk arm (armImage w) .standard 0 4

theorem accepted : okX x86Bytes && okA armWords := by decide +kernel

theorem linked (base) : Linked x86 (x86Image x86Bytes) .standard base :=
  .ofParts 5 1 (by decide) (by decide) nofun fun j h => by
    obtain rfl : j = 0 := by omega
    exact (Bool.and_eq_true_iff.1 accepted).1

/-- another register, condition, target (also the next instruction, behind the padding), padding, displacement, a no-op for the barrier -/
theorem refusedX : [x86Bytes.set 2 0xf6, x86Bytes.set 3 0x75, x86Bytes.set 4 0x0a, x86Bytes.set 4 0x03, x86Bytes.set 5 0xcc, x86Bytes.set 11 0xf8,
    (x86Bytes.set 16 0x1f).set 17 0].all (!okX ·) := by decide +kernel

/-- another page, offset, register, target, an instruction with an effect or paciasp before the target -/
theorem refusedA : [armWords.set 0 0xd0000001, armWords.set 1 0x91004021, armWords.set 1 0x91006022, armWords.set 2 0x94000001,
    armWords.set 4 0x91000400, armWords.set 4 0xd503233f].all (!okA ·) := by decide +kernel

/-- The data fit; not if a block is misaligned, or lies on the code or on another block. -/
theorem places : (fits (x86Image x86Bytes) 8 && fits (armImage armWords) 4096 &&
    [[(0x104, block)], [(0, block)], [(0x100, block), (0x100, block)]].all fun d => !fits { x86Image x86Bytes with data := d } 8) = true := by decide +kernel

/-! With the addresses of the data left to the linker -/

def x86Object : Object := ⟨false, [(x86Bytes.take 15, [11]), (x86Bytes.drop 15, [])], [0, 3, 8, 15, 18, 19], [block]⟩
def armObject : Object := ⟨true, [((armImage armWords).bytes, [0, 0])], [0, 8, 12, 20, 24], [block]⟩
noncomputable opaque wx : Worst (Passes x86 x86Object .standard 3 2)
noncomputable opaque wa : Worst (Passes arm armObject .standard 4 1)
theorem openX : Passes x86 x86Object .standard 3 2 wx.1 := by unfold Passes; decide +kernel
theorem openA : Passes arm armObject .standard 4 1 wa.1 := by unfold Passes; decide +kernel

theorem linkedX (c base) : Resolved x86 (x86Object.link c) .standard base → Linked x86 (x86Object.link c) .standard base :=
  Linked.ofHoles wx openX (by decide) c (Nat.le_of_ble_eq_true rfl) nofun

theorem resolved (base) : Resolved x86 (x86Object.link (fun _ => 0x200, fun _ _ => 0x1f9)) .standard base :=
  (Resolved.ofPieces (m := 3) (n := 2) (by decide +kernel) (by decide) fun h => absurd h (by decide)).2

/-- nop; adr x1, 8 puts the address at the distance 12 into x1 -/
theorem relaxed (base) : (Owed.pair 0 1 12).Holds ⟨true, [0x1f, 0x20, 0x03, 0xd5, 0x41, 0, 0, 0x10], [], []⟩ base :=
  .inr ⟨4, is_iff.1 (by decide +kernel), by decide +kernel, is_iff.1 (by decide +kernel), (BitVec.add_assoc base 8 4).symm⟩

/-- A signature keeps what System V keeps, less the registers that it names as lost. -/
theorem saved_plain (g : Sig) (h : g.lost = []) : g.saved = calleeSaved ++ g.kept := List.filter_eq_self.2 (by simp [h])
theorem saved_lost : Sig.saved { entry := 0, args := [], stack := 8, alias := false, kept := [8], lost := [3] } = [5, 12, 13, 14, 15, Loc.mxcsr, 8] := by decide

end Isa.Link.Test
