import SailX86.All
import SailX86.Carry
import SailX86.Bare
/-! # Calls and contracts on Sail -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem sysV (ho : .accessMask ∈ o) (h : I.SysV al o g spec) : SysVOn I al o g spec := sysV_of walks ho h
theorem valid (ho : .accessMask ∈ o) (x86 : I.a64 = false) (ex : c.exit ≠ .any) (h : I.Valid al o c f P) : ValidOn I al o c f P := valid_of walks ho x86 ex h
theorem ends (ho : .accessMask ∈ o) {K : W → Prop} {may : Compose.May} {Q : State → Prop}
    (G : I.In base s.mem → ∀ u, ∃ n s' es, runM X86.fetch o n u s = some (s', es) ∧ Q s' ∧ ∀ e ∈ es, (K e.rip ∧ ∀ j < e.size, may e.isStore (e.addr + BitVec.ofNat 64 j)) ∧ I.Runs base e) :
    Ends I base o K s may Q := ends_of walks ho G

theorem hosted {I : Image} {base : W} (small : base.toNat + I.bytes.length + 14 ≤ 2 ^ 21) : Hosted I base := fun s bits mx => by
  obtain ⟨σ, R, N⟩ := witness s bits mx
  have pg (va : W) (h : va.toNat < 2 ^ 21) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, false, true⟩ := if_pos (by omega)
  have pg' (va : W) (h : 2 ^ 21 ≤ va.toNat) (h' : va.toNat < 2 ^ 22) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, true, false⟩ := (if_neg (by omega)).trans (if_pos (by omega))
  refine ⟨twoBlocks, σ, R, fun k l => ?_, fun _ _ _ _ f _ => N f, fun e h j hj => ?_⟩
  · have l : (base + BitVec.ofNat 64 k).toNat < 2 ^ 21 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact ⟨⟨_, pg _ l, rfl⟩, ⟨_, pg _ l, rfl⟩⟩
  · obtain ⟨h, h'⟩ := h.resolve_left (by omega)
    have t : (e.addr + BitVec.ofNat 64 j).toNat = e.addr.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    by_cases c : (e.addr + BitVec.ofNat 64 j).toNat < 2 ^ 21
    · cases st : e.isStore
      · exact ⟨_, pg _ c, rfl⟩
      · have := h' st; omega
    · cases e.isStore <;> exact ⟨_, pg' _ (by omega) (by omega), rfl⟩

end SailX86
