import EKEX.Size.Messages
import EKEX.Size.TypicalBatch
import EKEX.Run.Parameters

/-! # A batch fits into 319.7 GB

Every message is written as a list of field elements (`Messages` for the rounds, and below for the final phase), and these are
packed into bits (`Streams`). This works for all typical batches, and almost every batch is typical (`TypicalBatch`). -/

noncomputable section
namespace EKEX
open Complexity Run Size
set_option synthInstance.maxSize 4000

namespace Parameters
variable (P : Parameters)

def finalDim : ℕ := P.schedule.hullDim P.last + 2

def cosetsSize : ℕ := 6 + P.n P.last + P.finalDim * (6 + P.n P.last - P.finalDim) + 2 * (6 + P.n P.last)

def samplesSize : ℕ := 6 + P.n P.last + P.finalDim * P.samples + P.samples * 2

/-- The number of bits in a half-batch. -/
def halfSize : ℕ := P.schedule.pastSize P.V P.degree 19 99 P.last + ((P.schedule.offersSize P.last P.V (P.degree P.last) / 19 + 1) * 99 +
  ((P.V * P.cosetsSize / 19 + 1) * 99 + ((P.V * P.samplesSize / 19 + 1) * 99 + (P.V * 1 / 19 + 1) * 99)))

/-- No single message is too long for our gate counts. -/
def Short : Prop := P.V * P.cosetsSize < 2 ^ 39 ∧ P.V * P.samplesSize < 2 ^ 39 ∧ (∀ r ≤ P.last, P.schedule.offersSize r P.V (P.degree r) < 2 ^ 39) ∧
  ∀ r < P.last, P.V * P.schedule.replySize r < 2 ^ 39

variable {P}

theorem Valid.streams_batch (valid : P.Valid) (middles : ∀ r < P.last, (P.schedule.middle r).Sized 0) (short : P.Short) (swap : Bool) :
    Streams (P.turn swap) (fun m : Fin (P.V * 2) → P.View => ∀ g, P.TypicalHalf fun i => m (P.run g i))
      (P.halfSize + P.halfSize) ((P.last + 2) * 2 ^ 79) := by
  have few := valid.few
  have length := valid.short
  have count := valid.samples
  have size : Fintype.card (Final (P.n P.last)) ≤ 11000 := by simp; omega
  have dim : P.finalDim ≤ 11000 := by simp only [finalDim, Schedule.hullDim, Schedule.length]; omega
  have message {X : Type} [Bits X] {S : X → Prop} {n : ℕ} (h : Packs 37 S n (2 ^ 64)) (short : P.V * n < 2 ^ 39) (time : ℕ) :=
    ((h.pi (Fin P.V)).mono (m := P.V * n) (t := 2 ^ 74) (by simp) (by rw [Fintype.card_fin]; omega)).streams blocks_37 short time
  have cosets : Packs 37 (fun c : Cosets (P.n P.last) => c.code.dim = P.finalDim) P.cosetsSize (2 ^ 64) :=
    (((packs_code size dim).prod ((Packs.vector (Final (P.n P.last))).pi Bool)).via 0 (fun c : Cosets _ => (c.code, c.member)) (fun y => ⟨y.1, y.2⟩)
      (by circuit) (by circuit) fun _ h => ⟨⟨h, fun _ => trivial⟩, rfl⟩).mono (by simp [cosetsSize]) (by norm_num)
  have samples : Packs 37 P.ShortSamples P.samplesSize (2 ^ 64) :=
    (((packs_rows (J := Fin P.samples) size dim (by simp; omega)).prod ((Packs.vector Bool).pi (Fin P.samples))).via 0
      (fun y : Fin P.samples → Sample _ => (fun i k => (y k).1 i, fun k => (y k).2)) (fun y k => (fun i => y.1 i k, y.2 k))
      (by circuit) (by circuit) fun _ h => ⟨⟨h, fun _ => trivial⟩, rfl⟩).mono (by simp [samplesSize]) (by norm_num)
  have kept : Packs 37 (fun _ : Bool => True) 1 (2 ^ 64) :=
    (Packs.vector Unit).via (2 ^ 64) (fun b _ => sign b) (fun y => y () = -1) (by circuit) (by circuit) (by unfold sign; decide)
  have past := valid.schedule.streams_past (r := P.last) (V := P.V) middles (by omega) P.degree blocks_37
    (fun r lt => ⟨short.2.2.1 r lt.le, short.2.2.2 r lt⟩) le_rfl
  have offers := ((valid.schedule.2.1 P.last le_rfl).packs_offers (V := P.V) (by omega) _).streams blocks_37 (short.2.2.1 _ le_rfl) (2 * P.last)
  have half := (past.zip <| Streams.zip (turn := fun _ => 2 * P.last) offers <|
    Streams.zip (turn := fun _ => 2 * P.last + 1) (message cosets short.1 _) <|
    Streams.zip (turn := fun _ => 2 * P.last + 2) (turn' := fun _ => 2 * P.last + 3) (message samples short.2.1 _) (message kept (by omega) _)).mono
    (S' := P.TypicalHalf) (fun v h => ⟨⟨h.1.1, fun i => (h.2 i).past⟩, ⟨h.1.2, fun i => (h.2 i).offer⟩, fun i => (h.2 i).cosets,
      fun i => (h.2 i).samples, fun _ => trivial⟩) le_rfl le_rfl
  refine (((half.later (if swap then (0 : Fin 2).val else 0)).prod (half.later (if swap then (1 : Fin 2).val else 0))).recode
    (fun m : Fin (P.V * 2) → P.View => (fun i => m (P.run 0 i), fun i => m (P.run 1 i)))
    (Sum.elim (fun i : Idx (Fin P.V → P.View) => Sigma.mk (P.run 0 i.1) i.2) fun i : Idx (Fin P.V → P.View) => Sigma.mk (P.run 1 i.1) i.2)
    ?_ ?_).mono (fun m h => ⟨h 0, h 1⟩) le_rfl (by omega)
  · rintro ⟨k, j⟩
    obtain ⟨g, i, rfl⟩ : ∃ g i, k = P.run g i := ⟨_, _, (P.run_parts k).symm⟩
    fin_cases g
    exacts [⟨.inl ⟨i, j⟩, rfl⟩, ⟨.inr ⟨i, j⟩, rfl⟩]
  · rintro (⟨i, _ | _ | _ | _ | _⟩ | ⟨i, _ | _ | _ | _ | _⟩) <;>
      exact ⟨by simp only [turn, Sum.elim_inl, Sum.elim_inr, modNat_run]; rfl, fun _ => rfl⟩

end Parameters

/-- **The messages of a batch can be written in 319.7 GB,** and read back, each in its turn. -/
theorem exists_encoding (swap : Bool) : ∃ (length : ℕ) (sent : Fin length → ℕ)
    (write : (Idx (eKEX.protocol swap).Messages → Bool) → Fin length → Bool) (read : (Fin length → Bool) → Idx (eKEX.protocol swap).Messages → Bool),
    length ≤ 8 * 3197 * 10 ^ 8 ∧ HasCirc write (2 ^ 86) ∧ Causal (eKEX.turn swap) sent write ∧
      HasCirc read (2 ^ 86) ∧ Causal sent (eKEX.turn swap) read ∧
      ((eKEX.protocol swap).batch.pr fun B => read (write (wiresOf B.messages)) ≠ wiresOf B.messages) ≤ 1 / 2 ^ 80 := by
  have middles : ∀ r < eKEX.last, (eKEX.schedule.middle r).Sized 0 := by decide +kernel
  obtain ⟨length, sent, write, read, size, hw, cw, hr, cr, back⟩ :=
    ((eKEX_valid.streams_batch middles (by unfold Parameters.Short; decide +kernel) swap).mono (m := 8 * 3197 * 10 ^ 8) (t := 2 ^ 86)
      (fun _ => id) (by decide +kernel) (by decide +kernel)).numbered
  exact ⟨length, sent, write, read, size, hw, cw, hr, cr,
    (Law.pr_mono _ fun B h => not_forall.1 (mt (back B.messages) h)).trans (eKEX_valid.pr_atypicalBatch middles (by decide) swap)⟩

end EKEX
