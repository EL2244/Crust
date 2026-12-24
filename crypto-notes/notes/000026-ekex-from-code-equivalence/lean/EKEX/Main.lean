import EKEX.Geometry
import EKEX.Run
import EKEX.Numbers.OneRun
import EKEX.DirectProduct
import EKEX.Sessions
import EKEX.Memory.Levels
import EKEX.Processor.Interference
import EKEX.Stories
import EKEX.Program
import EKEX.Sanity.Codes
import EKEX.Sanity.PlainEncoding
import EKEX.Sanity.Game
import EKEX.Sanity.ProcessorGame
import EKEX.Sanity.CompactFormat
import EKEX.Sanity.BlindSolver
import EKEX.Sanity.ShortCodes
import EKEX.Sanity.Draws
import EKEX.Sanity.Admissible
import EKEX.Sanity.Telepathy
import EKEX.Sanity.Unbounded
import EKEX.Sanity.AnyOrder
import EKEX.Sanity.Observers

/-! # The theorems

The proof has three stages.

1. **One run** hides its bit (`Numbers.one_run`). A run is changed step by step into an ideal one (`Run`). An observer who notices a
   step can match the coordinates of two equivalent codes (`Masks`) or find short parity checks (`Ends`), and either ability solves code
   equivalence (`Inverter`).
2. **One batch** hides Bob's string (`sound_batch`). The bound for one run is only about one in a thousand, so we need the runs to be hard
   all together (`DirectProduct`).
3. **Many sessions** are secure, since Eve learns nothing about a key until she queries the hash function at Bob's string (`Sessions`).
   A processor with a memory is first unrolled (`Processor`), and its memory is simulated by a circuit (`Memory`).

That the parties can run the protocol in 321 GB is `programExists`, in `Program`. The two stories are in `Stories`. -/

namespace EKEX

/-- The runs of eKEX have all that the direct product theorem asks for. -/
theorem runs_hide {G : GateSet} (hard : Assumption G) (swap : Bool) : (eKEX_valid.model swap).OfEKEX (observers G) where
  toHasNumbers := eKEX_hasNumbers swap
  efficient := eKEX_valid.efficient (eKEX_missed.trans (by norm_num)) swap
  oneRun := Numbers.one_run hard (eKEX_missed.trans (by norm_num)) swap

/-- A batch usually succeeds, and Bob's string is then hard to detect and hard to guess. -/
theorem sound_batch (swap : Bool) : (eKEX.protocol swap).SoundBatch where
  short := eKEX_valid.len_messages swap
  fails := (eKEX_hasNumbers swap).failure
  undetected _ hard _ large small _ amplifies _ nonneg few total :=
    ((runs_hide hard swap).quantum ⟨large, small⟩ amplifies nonneg few total).trans_eq (by rw [one_div_mul_eq_div])
  unguessed _ hard _ large small _ amplifies short := (runs_hide hard swap).classical ⟨large, small⟩ amplifies short

theorem plainEncodingAdmissible : PlainEncodingAdmissible := plain_encoding_of_short eKEX_valid.len_messages

theorem correctness : Correctness := correctness_of_sound sound_batch

theorem quantumSecurity : QuantumSecurity := quantumSecurity_of_sound sound_batch

theorem classicalSecurity : ClassicalSecurity := classicalSecurity_of_sound sound_batch

theorem quantumProcessorSecurity : QuantumProcessorSecurity := fun _ hard swap _ admissible E compact _ pos _ few =>
  (runs_hide hard swap).quantum_processor (by decide : 304 * 2 ≤ 696) (sound_batch swap).short
    ((sound_batch swap).fails.trans (by norm_num)) admissible E compact pos few

theorem classicalProcessorSecurity : ClassicalProcessorSecurity := fun _ hard swap _ admissible E compact _ pos _ few =>
  (runs_hide hard swap).classical_processor (by decide : 304 * 2 ≤ 696) (sound_batch swap).short
    ((sound_batch swap).fails.trans (by norm_num)) admissible E compact pos few

end EKEX
