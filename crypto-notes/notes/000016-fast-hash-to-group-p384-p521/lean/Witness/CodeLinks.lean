import Proof.Program.Linked
import Witness.CodeContracts

/-! # Statements on the texts: true and false cases -/
namespace HashToGroup.Code.Cases
open Standards Sp800186 Isa Program

theorem unlinked384 : ∀ B ∈ [B384, B384Lanes], ¬Linked B broken P384.p := by
  simp only [List.forall_mem_cons]
  exact ⟨fun l => absurd (l.symbols.one []) (by decide +kernel), fun l => absurd (l.symbols.one []) (by decide +kernel), nofun⟩

theorem unlinked521 : ∀ B ∈ [B521, B521Lanes], ¬Linked B broken P521.p := by
  simp only [List.forall_mem_cons]
  exact ⟨fun l => absurd (l.symbols.one []) (by decide +kernel), fun l => absurd (l.symbols.one []) (by decide +kernel), nofun⟩

theorem on384_some : ¬On384 fun B _ => B ∉ [B384, B384Lanes] := fun h =>
  (linked384 _ (.head _)).elim fun F l => h _ (.head _) F l (.head _)

theorem on384_both : (¬On384 fun B _ => B.pair = 12) ∧ ¬On384 fun B _ => B.pair = 16 :=
  ⟨fun h => (linked384 _ (.tail _ (.head _))).elim fun F l => absurd (h _ (.tail _ (.head _)) F l) (by beta_reduce; decide +kernel),
    fun h => (linked384 _ (.head _)).elim fun F l => absurd (h _ (.head _) F l) (by beta_reduce; decide +kernel)⟩

theorem on384_linked : On384 fun B F => Linked B F P384.p := fun _ _ _ l => l

theorem on521_some : ¬On521 fun B _ => B ∉ [B521, B521Lanes] := fun h =>
  (linked521 _ (.head _)).elim fun F l => h _ (.head _) F l (.head _)

theorem on521_both : (¬On521 fun B _ => B.pair = 18) ∧ ¬On521 fun B _ => B.pair = 56 :=
  ⟨fun h => (linked521 _ (.tail _ (.head _))).elim fun F l => absurd (h _ (.tail _ (.head _)) F l) (by beta_reduce; decide +kernel),
    fun h => (linked521 _ (.head _)).elim fun F l => absurd (h _ (.head _) F l) (by beta_reduce; decide +kernel)⟩

theorem on521_linked : On521 fun B F => Linked B F P521.p := fun _ _ _ l => l

/-- Each text meets its own curve. -/
theorem onAll_curves : OnAll fun {p} _ _ B _ => B.L = (Sec1.clog2 p + 7) / 8 := by
  constructor <;> intro B m _ l <;> clear l <;> revert B <;> decide +kernel

theorem onAll_both : (¬OnAll fun _ B _ => B.L = 48) ∧ ¬OnAll fun _ B _ => B.L = 66 :=
  ⟨fun h => (linked521 _ (.head _)).elim fun F l => absurd (h.2 _ (.head _) F l) (by beta_reduce; decide +kernel),
    fun h => (linked384 _ (.head _)).elim fun F l => absurd (h.1 _ (.head _) F l) (by beta_reduce; decide +kernel)⟩

end HashToGroup.Code.Cases
