import Join.SingleSlotProves
import Join.FourTypeKitWorks
/-! Reading with rdS: past an appended prefix, inside a zero gap, and from a rep of words. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys LoggedLedger.Frame ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Real
namespace Frame
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} {sy : Byte × Byte ≃ B}
theorem rd_app {s t : Str} {n} (h : s.length = 2 * n) (i) : rdS sy (s ++ t) (n + i) = rdS sy t i := by
  rw [rdS, ← byts_syms sy s (by omega), syms_byts, List.getD_append_right _ _ _ _ (by simp [h]), syms_len, h]
  exact congrArg (rdS sy t) (by omega)
theorem rd_gap (s0 : sy (0, 0) = 0) {α β : Type} {a b} (e : α ↪ Wd a) (f : β ↪ Wd b) (v n) (h : a = 2 * n) {m} (x : n ≤ m) (y : m < n + 6) :
    rdS sy (cat (gapz e 12) f v).1 m = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le x
  refine (congrArg (rdS sy · _) (List.append_assoc _ _ _)).trans ((rd_app ((wd_len _).trans h) i).trans ?_)
  have : i < 6 := by omega
  interval_cases i <;> exact s0
theorem rd_tops {k} (t : Fin k → Wd 64) (j : Fin k) (o : Fin 32) : rdS sy (rep (.refl _) (.refl _) t).1 (j * 32 + o) = hshB sy (t j) o := by
  have s : Sp sy (hshB sy).symm.toEmbedding 32 (LinearMap.pi fun o : Fin 32 => .proj o.1) ⊥ := fun u _ => congrArg (byts sy) (by
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]; rfl)
  have e : (rep (.refl _) (.refl _) t).1 = (rep (.refl _) (hshB sy).symm.toEmbedding (hshB sy ∘ t)).1 :=
    congrArg (fun f : Fin k → Wd 64 => ((List.ofFn f).map Subtype.val).flatten) (funext fun i => ((hshB sy).symm_apply_apply (t i)).symm)
  rw [e]
  exact (congrFun₂ (((s.rep (.refl _)).parse ((wd_len _).trans (by omega)) nofun).symm.trans (parse_eq _ _)) j o :)
end Frame
end LoggedLedger
