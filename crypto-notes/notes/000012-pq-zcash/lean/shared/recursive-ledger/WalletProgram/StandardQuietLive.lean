import WalletProgram.StandardPrimitives
import WalletProgram.QuietEnd
import WalletProgram.LiveEnd
/-! Under the primitives of StandardPrimitives, the premises of pay_B on the primitives hold, and so do those of quiet_K on both specified rows. -/
namespace WalletNet.Standard
open PlanLaws
attribute [local instance] prims
theorem ports : Ports := ⟨fun s => ⟨by show (kemMs 0 [s.1, s.2] []).length = 49; rw [kems_eq, len_of, kem0], by
  have : (kemMs 2 (kemMs 0 [s.1, s.2] []) []).length = 1 := by rw [kems_eq 2, len_of, kem2 _ (by rw [len_of, kems_eq, len_of, kem0])]
  show (!(kemMs 2 (kemMs 0 [s.1, s.2] []) []).isEmpty) = true
  revert this; cases kemMs 2 _ [] <;> simp⟩⟩
open LedgerRules LedgerRules.ChainCircuits TransparentLane in
theorem slh_ok : SlhOk FixedLane.prim := fun sn l m r => by
  have h (i) : (sec FixedLane.prim sn l i).length = 16 := by rw [sec, List.length_take, Codec.length_toLE]; rfl
  have e : Codec.toLE 32 (pkOf FixedLane.prim sn l) = StatelessSigner.keygen (sec FixedLane.prim sn l 0) (sec FixedLane.prim sn l 2) :=
    StatelessSigner.len_key (h 0) (h 2) ▸ Codec.toLE_ofLE _
  have c : (lctx FixedLane.prim).length = 8 := by decide +kernel
  rw [e]; exact StatelessSigner.correct (h 0) (h 1) (h 2) (by rw [c, Codec.length_toLE]; decide) (by omega) r
/-- pay_B with its premises on the primitives met -/
theorem pay_std (pin as) : type_of% (@pay_B _ 16384 pin as ports (fun _ => rfl) slh_ok) := @pay_B _ 16384 pin as ports (fun _ => rfl) slh_ok
theorem portsB : ∀ c, ((confOf (dial rowB) rowB 0).d.sel c).P.C ≤ (hOf rowB c).2.1 := by decide +kernel
theorem portsA : ∀ c, ((confOf (dial rowA) rowA 0).d.sel c).P.C ≤ (hOf rowA c).2.1 := by decide +kernel
/-- quiet_K applies on both specified rows -/
theorem quiet_rowB (b A st) : type_of% (@quiet_K _ _ _ _ _ ((set_start (b := b) okB.1 (ek_ok _)).au A) st portsB) := @quiet_K _ _ _ _ _ ((set_start okB.1 (ek_ok _)).au A) st portsB
theorem quiet_rowA (b A st) : type_of% (@quiet_K _ _ _ _ _ ((set_start (b := b) okA.1 (ek_ok _)).au A) st portsA) := @quiet_K _ _ _ _ _ ((set_start okA.1 (ek_ok _)).au A) st portsA
end WalletNet.Standard
#print axioms WalletNet.Standard.pay_std
#print axioms WalletNet.Standard.quiet_rowB
#print axioms WalletNet.Standard.quiet_rowA
