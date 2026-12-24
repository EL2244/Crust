import Shared.LinearAlgebra.Growth
import SemiHonest.NoOracle.Rectangles

/-!
# A protocol without an oracle is also a protocol in the random oracle model

The only thing to see to is the length of the answers, which means nothing when there is no point to query but is not bounded by
`NoOracle`. We set it to 0.
-/

noncomputable section
namespace SemiHonest

/-- The party that behaves as `p` does on the oracle `H`, and has no oracle. -/
@[reducible] def Party.fix {Z V M X O : Type} (p : Party Z V M X O) (H : Z → V) : Party Empty (Word 0) M X O where
  Tape := p.Tape
  tape := p.tape
  say x r t := .ret ((p.say x r t).run H)
  output x r t := .ret ((p.output x r t).run H)

namespace Protocol
variable {X Y OA OB : Type}

@[reducible] def fix (P : Protocol X Y OA OB) (H : P.Oracle) : Protocol X Y OA OB where
  Point := Empty
  width := 0
  Message := P.Message
  messages := P.messages
  messages_pos := P.messages_pos
  alice := P.alice.fix H
  bob := P.bob.fix H

theorem noOracle_fix (P : Protocol X Y OA OB) (H : P.Oracle) : (P.fix H).NoOracle := ⟨Empty.elim⟩

theorem NoOracle.secure_fix {P : Protocol X Y OA OB} (no : P.NoOracle) {F : Task X Y OA OB} {δ : ℝ} (h : P.Secure F 0 δ)
    (T : ℕ) : (P.fix no.oracle).Secure F T δ := by
  have same (x : X) (y : Y) : (((P.fix no.oracle).execute x y).map fun e => (e.transcript, e.outputs)) =
      (P.execute x y).map fun e => (e.transcript, e.outputs) := by
    have messages (H r s n) : (P.fix no.oracle).history H x r y s n = P.history no.oracle x r y s n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [history, history, ih]; rfl
    ext φ
    simp only [Law.ex_map, no.ex_execute, (P.noOracle_fix no.oracle).ex_execute, result, messages]
    rfl
  obtain ⟨simA, simB, h⟩ := h
  refine NoOracle.secure_of_transcript (P.noOracle_fix _) (fun x o => (simA x o).map (·.2.transcript))
    (fun y o => (simB y o).map (·.2.transcript)) (fun x y => ?_) fun x y => ?_
  · rw [same]; exact (h x y).1.close_snd.map fun w => (w.1.transcript, w.2)
  · rw [same]; exact (h x y).2.close_snd.map fun w => (w.1.transcript, w.2)

end Protocol

theorem oracle_never_hurts : OracleNeverHurts := by
  rintro X Y OA OB F ⟨P, δ, messages, small, h⟩
  choose no secure using h
  exact ⟨fun κ => (P κ).fix (no κ).oracle, ⟨messages, .const 0, _, .const 0, fun κ => ((P κ).noOracle_fix _).queriesAtMost 0⟩,
    fun T _ => ⟨δ, small, fun κ => (no κ).secure_fix (secure κ) _⟩⟩

end SemiHonest
