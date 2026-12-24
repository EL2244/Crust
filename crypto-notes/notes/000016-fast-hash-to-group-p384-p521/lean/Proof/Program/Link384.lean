import Proof.Program.Entries
import Proof.Program.Chains
import Proof.Program.Names
import Proof.Program.Words384
/-! # P-384: from the contracts of the open routines to the facts on values -/
namespace HashToGroup.Program
open Standards Sp800186 HashToGroup HashToGroup.Code Isa NistP.Word Isa.Word

theorem listed384 : (named ++ named384).all (listed B384 info384 Gen.entries384 0 8) = true ∧
    powers.all (listed B384 info384 Gen.entries384 8 1) = true := by
  unfold listed
  by_names

theorem part384 : ∀ e ∈ Gen.common .p384 ++ Gen.own384 ++ Gen.only384, e ∈ Gen.entries384.map fun e => (e.key, e.prog) := by
  decide +kernel

theorem ready384 {F : Calls} (h : Linked B384 F P384.p) :
    ∃ R : Ready B384 F E384 72 .p384 named384, R.S.κ = κ384 ∧ Unfolds R.S.D R.S.κ Gen.own384 ∧ Pows12 R.S.D := by
  obtain ⟨Q, hQ⟩ := h.runs
  obtain ⟨hb, hp⟩ := words384 h.text h.library h.symbols hQ
  obtain ⟨all, U⟩ := lift_table h.text (constsOk384 Q) hb nodup384 (width384 Q ▸ check384)
  have common : Unfolds _ _ (Gen.common .p384) := fun e m => U e (part384 e (by simp [m]))
  have own : Unfolds _ _ Gen.own384 := fun e m => U e (part384 e (by simp [m]))
  have only : Unfolds _ _ Gen.only384 := fun e m => U e (part384 e (by simp [m]))
  exact ⟨⟨_, Q, ⟨_, κ384, hp, N384.chains hp common own only, common, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    calls_of nodup384 all listed384.1, calls_of nodup384 all listed384.2⟩, rfl, own,
    N384.pow_p1d12 hp common only, N384.pow_m11d12 hp common only⟩


theorem listed384Lanes : (named ++ named384).all (listed B384Lanes info384Lanes Gen.entries384Lanes 0 8) = true ∧
    powers.all (listed B384Lanes info384Lanes Gen.entries384Lanes 8 1) = true := by
  unfold listed
  by_names

theorem part384Lanes : ∀ e ∈ Gen.common .p384 ++ Gen.own384 ++ Gen.only384Lanes, e ∈ Gen.entries384Lanes.map fun e => (e.key, e.prog) := by
  decide +kernel

theorem ready384Lanes {F : Calls} (h : Linked B384Lanes F P384.p) :
    ∃ R : Ready B384Lanes F E384 72 .p384 named384, R.S.κ = κ384 ∧ Unfolds R.S.D R.S.κ Gen.own384 ∧ Pows12 R.S.D := by
  obtain ⟨Q, hQ⟩ := h.runs
  obtain ⟨hb, hp⟩ := words384Lanes h.text h.library h.symbols hQ
  obtain ⟨all, U⟩ := lift_table h.text (constsOk384Lanes Q) hb nodup384Lanes (width384Lanes Q ▸ check384Lanes)
  have common : Unfolds _ _ (Gen.common .p384) := fun e m => U e (part384Lanes e (by simp [m]))
  have own : Unfolds _ _ Gen.own384 := fun e m => U e (part384Lanes e (by simp [m]))
  have only : Unfolds _ _ Gen.only384Lanes := fun e m => U e (part384Lanes e (by simp [m]))
  exact ⟨⟨_, Q, ⟨_, κ384, hp, N384.chainsLanes hp common own only, common, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    calls_of nodup384Lanes all listed384Lanes.1, calls_of nodup384Lanes all listed384Lanes.2⟩, rfl, own,
    N384.lanes_p1d12 hp common own only, N384.lanes_m11d12 hp common own only⟩

theorem on384 {S : Build → Calls → Prop} (h : ∀ B F (R : Ready B F E384 72 .p384 named384), B.L = 48 → R.S.κ = κ384 →
    Unfolds R.S.D R.S.κ Gen.own384 → Pows12 R.S.D → S B F) : On384 S := by
  simp only [On384, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun F l => let ⟨R, a⟩ := ready384 l; h _ F R rfl a.1 a.2.1 a.2.2,
    fun F l => let ⟨R, a⟩ := ready384Lanes l; h _ F R rfl a.1 a.2.1 a.2.2⟩

end HashToGroup.Program
