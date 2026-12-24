import EkexMemory.Size.Typical
import EkexMemory.Program.Slots
import EkexMemory.Run.Numbers

/-! # A batch has 401.1 GB

Each long message is written as a list of field elements (`Rounds` for the rounds, and below for the final phase), and these are packed into
bits (`Blocks`). This works if all codes are in general position, which they almost always are (`Typical`). -/

noncomputable section
namespace EkexMemory
open Complexity EKEX EKEX.Run EKEX.Size
set_option synthInstance.maxSize 2000

namespace Parameters
variable (P : Parameters)

/-! The numbers of field elements in the three long messages of the final phase. -/

def answerSize : ℕ := 8 + P.n P.last + P.schedule.codeDim P.last * (8 + P.n P.last - P.schedule.codeDim P.last) + (8 + P.n P.last)

def cosetsSize : ℕ :=
  12 + P.n P.last + (P.schedule.hullDim P.last + 4) * (12 + P.n P.last - (P.schedule.hullDim P.last + 4)) + 2 * (12 + P.n P.last)

def samplesSize : ℕ := 12 + P.n P.last + (P.schedule.hullDim P.last + 4) * P.samples + P.samples * 6

/-- The number of bits in a batch. The short messages are sent in their slots, which have at most 2²³ bits. -/
def batchSize : ℕ := pastSize P.schedule P.runs P.degree P.last + ((P.schedule.offersSize P.last P.runs (P.degree P.last) / 15 + 1) * 86 +
  ((P.runs * P.answerSize / 15 + 1) * 86 + ((P.runs * P.cosetsSize / 15 + 1) * 86 + ((P.runs * P.samplesSize / 15 + 1) * 86 + 2 ^ 23))))

/-- No single message is too long for our gate counts. -/
def Short : Prop := (P.runs * P.answerSize < 2 ^ 39 ∧ P.runs * P.cosetsSize < 2 ^ 39 ∧ P.runs * P.samplesSize < 2 ^ 39) ∧
  (∀ r ≤ P.last, P.schedule.offersSize r P.runs (P.degree r) < 2 ^ 39) ∧ ∀ r < P.last, P.runs * replySize P.schedule r < 2 ^ 39

variable {P}

/-- **A typical batch can be written in `batchSize` bits,** and read back, each message in its turn. -/
theorem Valid.streams_batch (valid : P.Valid) (middles : ∀ r < P.last, (P.schedule.middle r).Sized 0) (short : P.Short) :
    Streams (fun i : Idx (Fin P.runs → P.Sent) => P.turn i.2)
      (fun m => P.TypicalBatch m ∧ ∀ i, FramedPast P.schedule P.last (m i).1) P.batchSize ((P.last + 1) * 2 ^ 79) := by
  have few := valid.few
  have length := valid.short
  have count := valid.samples
  have rounds : P.last ≤ 127 := valid.schedule.1
  have sized := valid.schedule.2.1 P.last le_rfl
  have size : Fintype.card (Twelve (P.n P.last)) ≤ 11000 := by simp; omega
  have dim : P.schedule.hullDim P.last + 4 ≤ 11000 ∧ P.schedule.codeDim P.last ≤ 11000 := by
    simp only [Schedule.Sized, Schedule.hullDim, Schedule.codeDim, Schedule.length] at sized ⊢; omega
  have message {X : Type} [Bits X] {S : X → Prop} {n : ℕ} (h : Packs 53 S n (2 ^ 64)) (short : P.runs * n < 2 ^ 39) (time : ℕ) :=
    ((h.pi (Fin P.runs)).mono (m := P.runs * n) (t := 2 ^ 74) (by simp) (by rw [Fintype.card_fin]; omega)).streams blocks_53 short time
  have answer : Packs 53 (fun B : Commitment 53 (Fin 8 ⊕ Fin (P.n P.last)) => B.code.dim = P.schedule.codeDim P.last) P.answerSize (2 ^ 64) :=
    (((packs_code (I := Fin 8 ⊕ Fin (P.n P.last)) (by simp; omega) dim.2).prod (Packs.vector (Fin 8 ⊕ Fin (P.n P.last)))).via 0
      (fun B : Commitment 53 _ => (B.code, B.syndrome)) (fun y => ⟨y.1, y.2⟩) (by circuit) (by circuit) fun _ h => ⟨⟨h, trivial⟩, rfl⟩).mono
      (by simp [answerSize]) (by norm_num)
  have cosets : Packs 53 (fun c : Cosets (P.n P.last) => c.code.dim = P.schedule.hullDim P.last + 4) P.cosetsSize (2 ^ 64) :=
    (((packs_code size dim.1).prod ((Packs.vector (Twelve (P.n P.last))).pi Bool)).via 0 (fun c : Cosets _ => (c.code, c.member))
      (fun y => ⟨y.1, y.2⟩) (by circuit) (by circuit) fun _ h => ⟨⟨h, fun _ => trivial⟩, rfl⟩).mono (by simp [cosetsSize]) (by norm_num)
  have samples : Packs 53 P.ShortSamples P.samplesSize (2 ^ 64) :=
    (((packs_rows (J := Fin P.samples) size dim.1 (by simp; omega)).prod (((Packs.vector (Fin 4)).prod (Packs.vector Bool)).pi (Fin P.samples))).via 0
      (fun y : Fin P.samples → Sample _ => (fun i k => (y k).2.1 i, fun k => ((y k).1, (y k).2.2))) (fun y k => ((y.2 k).1, fun i => y.1 i k, (y.2 k).2))
      (by circuit) (by circuit) fun _ h => ⟨⟨h, fun _ => ⟨trivial, trivial⟩⟩, rfl⟩).mono (by simp [samplesSize]) (by norm_num)
  have talk := (streams_plain fun i : Idx (Fin P.runs → Slotted P.strategy P.last × Bool) => P.turn (.inr (.inr (.inr (.inr (.inr i.2)))))).mono
    (m := 2 ^ 23) (fun _ => id) (by circuit) le_rfl
  have past := streams_past (r := P.last) valid.schedule middles few P.degree (fun r lt => ⟨short.2.1 r lt.le, short.2.2 r lt⟩) le_rfl
  have offers := (sized.packs_offers (p := 53) few _).streams blocks_53 (short.2.1 _ le_rfl) (2 * P.last)
  have all := streams_by_run <| past.prod <| streams_by_run <| offers.prod <| streams_by_run <| (message answer short.1.1 (2 * P.last + 1)).prod <|
    streams_by_run <| (message cosets short.1.2.1 (2 * P.last + 2)).prod <| streams_by_run <| (message samples short.1.2.2 (2 * P.last + 3)).prod talk
  refine (all.recode (turn := fun i : Idx (Fin P.runs → P.Sent) => P.turn i.2) id id Function.surjective_id ?_).mono (fun m ⟨h, framed⟩ =>
    ⟨⟨h.1.1, fun i => ⟨(h.2 i).past, framed i⟩⟩, ⟨h.1.2, fun i => (h.2 i).offer⟩, fun i => (h.2 i).answer, fun i => (h.2 i).cosets,
      fun i => (h.2 i).samples, trivial⟩) le_rfl (by omega)
  rintro ⟨i, _ | _ | _ | _ | _ | _⟩ <;> exact ⟨rfl, fun _ => rfl⟩

end Parameters

/-- A batch fits into 401.1 GB. -/
theorem batchSize_le : eKEX402.batchSize ≤ 8 * 4011 * 10 ^ 8 := by decide +kernel

end EkexMemory
