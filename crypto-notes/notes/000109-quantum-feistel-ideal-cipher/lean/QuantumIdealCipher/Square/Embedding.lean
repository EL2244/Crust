import QuantumIdealCipher.Square.Setting
import QuantumIdealCipher.Square.Starting

/-! # Both worlds start from the same state

Fill up the memory of either world with the other registers, in their initial state. The result is the initial state of
the joint memory. All these states are uniform superpositions over sets, so we only have to compare the sets. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Compressed Joint
set_option synthInstance.maxSize 2048
variable {σ : Shape} {net : Network} {s n : ℕ} {C W : Type}

/-! ## The initial state of a compressed oracle -/

theorem cleared_iff_filled (m : Memory σ s n) :
    Cleared Hidden.Unused IsOutput m ↔ m.1.2 = none ∧ Table.Filled (m.1.1, m.2) 0 := by
  constructor
  · rintro ⟨⟨tags, cursor⟩, zero⟩
    refine ⟨cursor, Nat.zero_le _, fun i => by simp [tags], fun i j e cell => ?_, nofun, fun i _ a => ?_⟩
    · simp [Table.cell, tags] at cell
    · exact zero _ fun ⟨l, same⟩ => σ.asked_ne_answered _ _ _ same
  · rintro ⟨cursor, filled⟩
    refine ⟨⟨fun i => by simpa using filled.occupied i, cursor⟩, fun ⟨i, p⟩ input => ?_⟩
    obtain ⟨a, rfl⟩ := (σ.asked_or_answered false p).resolve_right input
    exact filled.blank i (Nat.zero_le _) a

theorem emptyTable_eq : emptyTable σ s n = evenOver (Cleared Hidden.Unused IsOutput) := by
  classical
  have flat (φ : SetState σ n) (empty : ∀ I, I ≠ ∅ → φ I = 0) :
      (rep φ : Ket (Memory σ s n)) = keep (Cleared Hidden.Unused IsOutput) fun _ => φ ∅ := by
    funext m
    by_cases cleared : Cleared Hidden.Unused IsOutput m
    · obtain ⟨cursor, filled⟩ := (cleared_iff_filled m).1 cleared
      rw [keep_of cleared, rep, ite_eq_left ⟨cursor, 0, filled⟩, Finset.card_eq_zero.1 filled.card_content]
    · rw [keep_of_not cleared]
      refine ite_eq_right_iff.2 fun ⟨cursor, k, filled⟩ => empty _ fun nothing => cleared ?_
      rw [← filled.card_content, nothing] at filled
      exact (cleared_iff_filled m).2 ⟨cursor, filled⟩
  rw [emptyTable, flat _ fun _ other => ite_eq_right other, flat _ fun _ other => ite_eq_right other]
  simp [evenOver, norm₂_eq_sqrt, normSq_keep]

theorem serverStart_cleared [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] (E : σ.Request × C → Prop)
    (fresh : σ.Port ⊕ W → Prop) :
    serverStart s (evenOver (Cleared (n := n) E fresh)) =
      evenOver
        (Cleared (fun c => (E (c.1.1, c.1.2.1) ∧ c.1.2.2 = default) ∧ c.2.Unused) (Sum.elim fresh IsOutput)) := by
  let parts :
      Registers (ServerControl σ s C) (ServerWords σ s W) n ≃ (OwnRegisters σ C W n × σ.Request) × Memory σ s n :=
    { toFun m := ((((m.1.1.1, m.1.1.2.1), m.2 ∘ .inl), m.1.1.2.2), m.1.2, m.2 ∘ .inr)
      invFun := fun ((own, relay), table) => (((own.1.1, own.1.2, relay), table.1), Sum.elim own.2 table.2)
      left_inv m := by simp
      right_inv _ := rfl }
  let own (p : OwnRegisters σ C W n × σ.Request) : Prop := Cleared E fresh p.1 ∧ p.2 = default
  funext m
  rw [← evenOver_mul parts (E := own) (F := Cleared Hidden.Unused IsOutput),
    ← evenOver_mul (.refl _) (E := Cleared E fresh) (F := (· = default)) (G := own) fun _ => .rfl, evenOver_eq,
    ← emptyTable_eq]
  · rw [ket_apply, mul_boole]
    rfl
  · intro z
    rw [Cleared, Sum.forall]
    exact and_and_and_comm.trans (and_congr_left' and_right_comm)

/-! ## Filling up the memory of a world -/

namespace Setting
variable (S : Setting net)

abbrev fillReal (n : ℕ) := S.realView.fill Control.Starts Register.StartsFresh n

abbrev fillIdeal (n : ℕ) := S.idealView.fill Control.Starts Register.StartsFresh n

variable {S} in
/-- Between queries of the real world, all the other registers are as they started. -/
theorem starts_realView {c : S.joint.Control} (h : c.Rests) : (S.realView.set c S.realView.base).Starts :=
  ⟨{ h with cursor := rfl, work := { h.work with real := rfl } }, fun _ => rfl⟩

theorem starts_iff_real (c : S.joint.Control) :
    c.Starts ↔ (c.work.real = default ∧ c.real.Unused) ∧ (S.realView.set c S.realView.base).Starts :=
  ⟨fun h => ⟨⟨h.work.real, h.real, h.cursor⟩, starts_realView h.toRests⟩,
    fun ⟨⟨idle, tags, cursor⟩, h⟩ => ⟨{ h.toRests with cursor, work := { h.work with real := idle } }, tags⟩⟩

theorem starts_iff_ideal (c : S.joint.Control) :
    c.Starts ↔ ((S.storage.Starts (c.work.port, S.storage.control.symm ((c.rounds, c.pool), c.work.simulator)) ∧
      c.work.relay = default) ∧ c.ciphers.Unused) ∧ (S.idealView.set c S.idealView.base).Starts := by
  simp only [idealView, Storage.Starts, Equiv.apply_symm_apply]
  constructor
  · intro h
    refine ⟨⟨⟨⟨h.work.port, h.rounds, h.pool, h.work.simulator⟩, h.work.relay⟩, h.ciphers⟩, ?_, h.real⟩
    exact ⟨h.cursor, fun _ => rfl, Hidden.unused_noLabels, rfl,
      ⟨h.work.real, rfl, rfl, S.storage.someIdle.2, h.work.map⟩, h.passed⟩
  · rintro ⟨⟨⟨⟨port, rounds, pool, simulator⟩, relay⟩, ciphers⟩, h⟩
    exact ⟨⟨h.cursor, rounds, ciphers, pool, ⟨h.work.real, port, relay, simulator, h.work.map⟩, h.passed⟩, h.real⟩

theorem isIsometry_fillReal : IsIsometry (S.fillReal n) :=
  S.realView.isIsometry_fill _ _ (S.joint.exists_starts.imp fun _ h => starts_realView h.toRests)

theorem isIsometry_fillIdeal : IsIsometry (S.fillIdeal n) :=
  S.idealView.isIsometry_fill _ _ (S.joint.exists_starts.imp fun c h => ((S.starts_iff_ideal c).1 h).2)

theorem fillReal_start : S.fillReal n *ᵥ serverStart S.cells (ket (default, 0)) = S.joint.start n := by
  have own : (· = ((default, 0) : OwnRegisters net.roundShape Unit (Fin net.r) n)) =
      Cleared (· = default) fun _ => False := by
    ext z
    exact Prod.ext_iff.trans (and_congr_right' (funext_iff.trans (forall_congr' fun _ => by simp)))
  rw [← evenOver_eq, own, serverStart_cleared]
  refine Eq.trans ?_ (S.realView.fill_cleared _ _ (E := fun c => c.1 = default ∧ c.2.Unused) S.starts_iff_real)
  congr 3
  · ext c
    exact and_congr_left' ⟨fun h => Prod.ext (congrArg (·.1) h.1) (Prod.ext rfl h.2), fun h => h ▸ ⟨rfl, rfl⟩⟩
  · funext w
    cases w <;> rfl

theorem fillIdeal_start : S.fillIdeal n *ᵥ serverStart S.cipherCells (S.storage.start n) = S.joint.start n := by
  have fresh : Sum.elim S.storage.StartsFresh IsOutput = Register.StartsFresh ∘ S.idealView.word := by
    funext i
    rcases i with (w | w) | c
    · rfl
    · change (S.storage.role w).elim _ _ = (S.simulatorWord w).StartsFresh
      rw [simulatorWord]
      rcases S.storage.role w with _ | c | p <;> rfl
    · rfl
  rw [Storage.start, serverStart_cleared, fresh]
  exact S.idealView.fill_cleared _ _ S.starts_iff_ideal

end Setting
end QuantumIdealCipher
