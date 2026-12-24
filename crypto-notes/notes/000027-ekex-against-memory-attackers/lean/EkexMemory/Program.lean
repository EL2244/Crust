import EkexMemory.Statements.Program
import EkexMemory.Program.Batch
import EkexMemory.Size.Batch
import EKEX.Program.Implementation
import EKEX.Sessions.MeanBytes

/-! # Alice and Bob can run eKEX-402, in 402 GB

Each move has a small circuit, and the moves fit together into a conversation (Program/). Its messages almost always fit into 401.1 GB
(Size/). If one does not fit, its sender stops the session. A session plays at most `1 / (1 - 0.0022)` batches on average. -/

namespace EkexMemory
open Complexity EKEX EKEX.Program
set_option synthInstance.maxSize 4000

theorem Parameters.Valid.len_sent {P : Parameters} (valid : P.Valid) : len (Fin P.runs → P.Sent) ≤ 2 ^ 60 := by
  obtain ⟨-, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  have := valid.few
  circuit

/-- The parties hold the conversation in the short encoding, with one spare bit in each message. -/
theorem Parameters.Valid.exists_program {P : Parameters} (valid : P.Valid) (middles : ∀ r < P.last, (P.schedule.middle r).Sized 0)
    (short : P.Short) (likely : 1 / 2 ≤ (unif _).pr P.AlmostBalanced) (room : 0 < P.degree 0 ∧ P.runs / 2 + P.imbalance < P.degree 1)
    (brief : P.last < 100) {bits turns : ℕ} (fits : P.batchSize ≤ bits) (enough : P.turns ≤ turns) (small : bits + turns ≤ 2 ^ 60) :
    ∃ I : Implementation P.protocol, I.Admissible ∧ I.TwoParty turns (2 ^ 97) ∧ I.FewQueries (2 ^ 87) ∧ I.Decodable (2 ^ 87) ∧
      I.length ≤ bits + turns := by
  have rounds : P.last ≤ 127 := valid.schedule.1
  have few := valid.few
  have conversation := valid.play_batch likely
  have ends (i) := (conversation.past i).trans_le enough
  obtain ⟨length, sent, write, read, size, writes, inTurn, reads, atOnce, back⟩ :=
    ((valid.streams_batch middles short).mono (t := 100 * 2 ^ 79) (fun _ => id) fits (by omega)).numbered
  obtain ⟨E, same, written⟩ := exists_channel (lt_of_lt_of_le (Nat.succ_pos _) enough) ends (writes.mono (by norm_num)) inTurn
    (reads.mono (by norm_num)) atOnce
  have efficient : HasCirc (fun m => E.write (wiresOf (P.spell m))) (2 ^ 86) :=
    (Circuit.after ((written writes).comp_proj (.pi fun i => (IsProj.id.bit i).toBool)) _ (P.circuit_spell rounds few).1).mono (by norm_num)
  have usual : (P.protocol.batch.pr fun B => ¬E.Understood (wiresOf (P.spell B.messages)) turns) ≤ 1 / 2 ^ 80 :=
    (Law.pr_mono_support _ fun B mem => mt fun typical i _ =>
      congrFun ((same _).trans (back (P.spell B.messages) ⟨typical, P.framed_batch mem⟩)) i).trans
      (valid.pr_atypical middles (Law.exists_of_pr_pos (unif _) (by linarith only [likely])) room)
  obtain ⟨kept, announced⟩ := P.kept_announced
  obtain ⟨I, admissible, twoParty, ⟨hers, his, blocks, blocks', coins⟩, total, decode, decodes, right⟩ :=
    E.exists_twoParty_fewQueries (P := P.protocol) P.spell (few.trans (by decide)) valid.len_sent (by omega) ends
      (by rw [Parameters.turns]; omega) (by norm_num) kept (by norm_num) efficient usual conversation announced
  obtain ⟨convert, converts, plain⟩ := Size.on_wires (P.circuit_spell rounds few).2
  exact ⟨I, admissible, twoParty, ⟨hers, his, blocks.trans (by norm_num), blocks'.trans (by norm_num), coins⟩,
    ⟨_, (Circuit.after converts _ decodes).mono (by norm_num), fun coins l B completed =>
      (congrArg convert (right coins l B completed)).trans (plain _)⟩, by omega⟩

theorem programExists : ProgramExists := by
  obtain ⟨I, admissible, twoParty, queries, decodable, size⟩ := eKEX402_valid.exists_program (turns := 834) (by decide +kernel)
    (by unfold Parameters.Short; decide +kernel) eKEX402_balanced (by decide +kernel) (by decide) batchSize_le (by decide) (by norm_num)
  have size : (I.length : ℝ) ≤ 8 * 4011 * 10 ^ 8 + 834 := by exact_mod_cast size
  exact ⟨I, admissible, twoParty, queries, decodable,
    (I.meanBytes_le admissible eKEX402_failure (by norm_num)).trans ((div_le_iff₀ (by norm_num)).2 (by linarith only [size]))⟩

end EkexMemory
