import EKEX.Statements
import EKEX.Program.Batch
import EKEX.Program.Implementation
import EKEX.Size.Encoding
import EKEX.Run.Numbers
import EKEX.Sessions.MeanBytes

/-! # Alice and Bob can run eKEX, in 321 GB

Each move has a small circuit (`Run.HonestMoves`), and the moves fit together into a dialogue (`Program.Batch`). Its messages almost always
fit into 319.7 GB (`Size.Encoding`), and a party who finds that one does not can stop the session (`Program.Transmission`). Fewer than four
batches in a thousand have to be repeated. -/

namespace EKEX
open Complexity Program

theorem Parameters.Valid.len_messages {P : Parameters} (valid : P.Valid) (swap : Bool) : len (P.protocol swap).Messages ≤ 2 ^ 60 := by
  obtain ⟨_, _, _, _⟩ := (valid.schedule.2.1 P.last le_rfl).bounds
  have := valid.schedule.len_past (p := 37) (r := P.last) le_rfl
  have := valid.few
  have := valid.samples
  have := valid.short
  show len (Fin (P.V * 2) → P.View) ≤ _
  circuit

theorem programExists : ProgramExists := fun swap => by
  have numbers := eKEX_hasNumbers swap
  have ends : ∀ i, eKEX.turn swap i < 244 + swap.toNat := eKEX_valid.turn_lt numbers.balanced swap
  obtain ⟨length, sent, write, read, short, writes, inTurn, reads, atOnce, usual⟩ := exists_encoding swap
  obtain ⟨E, same, -⟩ := exists_channel (by omega) ends writes inTurn reads atOnce
  obtain ⟨kept, announced⟩ := eKEX.kept_announced swap
  have := swap.toNat_le
  obtain ⟨I, admissible, twoParty, ⟨hers, his, few, few', reads⟩, size, decodable⟩ := E.exists_twoParty_fewQueries (P := eKEX.protocol swap) (.refl _) (by decide : 304 * 2 ≤ 2 ^ 10)
    (eKEX_valid.len_messages swap) (by omega) ends (by omega : (2 * eKEX.last + 6) % 2 = 0) le_rfl kept (by norm_num)
    (E.writes.comp_proj (.pi fun i => (IsProj.id.bit i).toBool))
    ((Law.pr_mono _ fun B garbled right => garbled fun i _ => congrFun ((same _).trans right) i).trans usual)
    (eKEX_valid.dialogue_batch numbers.balanced swap) announced
  have : (I.length : ℝ) ≤ 8 * 3197 * 10 ^ 8 + 245 := by exact_mod_cast (by omega : I.length ≤ 8 * 3197 * 10 ^ 8 + 245)
  exact ⟨I, admissible, twoParty, ⟨hers, his, few.trans (by norm_num), few'.trans (by norm_num), reads⟩, decodable,
    (I.meanBytes_le admissible numbers.failure (by norm_num)).trans ((div_le_iff₀ (by norm_num)).2 (by linarith only [this]))⟩

end EKEX
