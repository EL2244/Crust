import Proof.Program.Entries
import Proof.Program.Chains
import Proof.Program.Names
import Proof.Program.Words521
/-! # P-521: from the contracts of the open routines to the facts on values -/
namespace HashToGroup.Program
open Standards Sp800186 HashToGroup HashToGroup.Code Isa NistP.Word Isa.Word

theorem listed521 : (named ++ named521).all (listed B521 info521 Gen.entries521 0 8) = true ∧
    powers.all (listed B521 info521 Gen.entries521 8 1) = true := by
  unfold listed
  by_names

theorem part521 : ∀ e ∈ Gen.common .p521 ++ Gen.own521 ++ Gen.only521, e ∈ Gen.entries521.map fun e => (e.key, e.prog) := by
  decide +kernel

theorem ready521 {F : Calls} (h : Linked B521 F P521.p) :
    ∃ R : Ready B521 F E521 98 .p521 named521, R.S.κ = κ521 ∧ Unfolds R.S.D R.S.κ Gen.own521 := by
  obtain ⟨Q, hQ⟩ := h.runs
  obtain ⟨hb, hp⟩ := words521 h.text h.library h.symbols hQ
  obtain ⟨all, U⟩ := lift_table h.text (constsOk521 Q) hb nodup521 (width521 Q ▸ check521)
  have common : Unfolds _ _ (Gen.common .p521) := fun e m => U e (part521 e (by simp [m]))
  have own : Unfolds _ _ Gen.own521 := fun e m => U e (part521 e (by simp [m]))
  have only : Unfolds _ _ Gen.only521 := fun e m => U e (part521 e (by simp [m]))
  exact ⟨⟨_, Q, ⟨_, κ521, hp, N521.chains hp common own only, common, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    calls_of nodup521 all listed521.1, calls_of nodup521 all listed521.2⟩, rfl, own⟩


theorem listed521Lanes : (named ++ named521).all (listed B521Lanes info521Lanes Gen.entries521Lanes 0 8) = true ∧
    powers.all (listed B521Lanes info521Lanes Gen.entries521Lanes 8 1) = true := by
  unfold listed
  by_names

theorem part521Lanes : ∀ e ∈ Gen.common .p521 ++ Gen.own521 ++ Gen.only521Lanes, e ∈ Gen.entries521Lanes.map fun e => (e.key, e.prog) := by
  decide +kernel

theorem ready521Lanes {F : Calls} (h : Linked B521Lanes F P521.p) :
    ∃ R : Ready B521Lanes F E521 98 .p521 named521, R.S.κ = κ521 ∧ Unfolds R.S.D R.S.κ Gen.own521 := by
  obtain ⟨Q, hQ⟩ := h.runs
  obtain ⟨hb, hp⟩ := words521Lanes h.text h.library h.symbols hQ
  obtain ⟨all, U⟩ := lift_table h.text (constsOk521Lanes Q) hb nodup521Lanes (width521Lanes Q ▸ check521Lanes)
  have common : Unfolds _ _ (Gen.common .p521) := fun e m => U e (part521Lanes e (by simp [m]))
  have own : Unfolds _ _ Gen.own521 := fun e m => U e (part521Lanes e (by simp [m]))
  have only : Unfolds _ _ Gen.only521Lanes := fun e m => U e (part521Lanes e (by simp [m]))
  exact ⟨⟨_, Q, ⟨_, κ521, hp, N521.chainsLanes hp common own only, common, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    calls_of nodup521Lanes all listed521Lanes.1, calls_of nodup521Lanes all listed521Lanes.2⟩, rfl, own⟩

theorem on521 {S : Build → Calls → Prop} (h : ∀ B F (R : Ready B F E521 98 .p521 named521), B.L = 66 → R.S.κ = κ521 →
    Unfolds R.S.D R.S.κ Gen.own521 → S B F) : On521 S := by
  simp only [On521, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun F l => let ⟨R, a⟩ := ready521 l; h _ F R rfl a.1 a.2,
    fun F l => let ⟨R, a⟩ := ready521Lanes l; h _ F R rfl a.1 a.2⟩

end HashToGroup.Program
