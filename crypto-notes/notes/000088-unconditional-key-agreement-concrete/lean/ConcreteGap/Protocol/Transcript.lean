import ConcreteGap.Protocol.Replay
import ConcreteGap.Protocol.Uniform

/-!
# The transcript is nearly uniform

The conversation is nearly uniform and involves neither the first seed nor the public string. When these are fixed, adding the
masks is a bijection. Hence the whole transcript is nearly uniform, and the parties play no further part in the proof.
-/

noncomputable section
namespace ConcreteGap.Parameters
open Complexity Finset Classical Layout

variable {p : Parameters}

variable (p) in
/-- The transcript of the run with the coins `r`. -/
def transcriptOf (r : p.Coins) : p.Transcript := (r.1, r.2.1, p.masked r.1 r.2.1 (p.said (p.conversation (p.secretsOf r))))

/-- **The transcript is nearly uniform.** -/
theorem close_transcript (valid : p.Valid) : Close (#p.allBuckets * (p.a / 2 ^ p.W)) (law p.transcriptOf) (unif _) := by
  rw [← law_id, law_prod, law_prod fun τ : p.Transcript => τ]
  refine Close.bind _ fun σ => ?_
  rw [law_prod, law_prod fun τ : (p.Bit → F2) × p.Messages => (σ, τ)]
  refine Close.bind _ fun t => ?_
  have masked := (valid.close_conversation p.W).map fun m => p.masked σ t (p.said m)
  rw [unif_map, law_bijective (masked_bijective σ t)] at masked
  exact masked.map fun m => (σ, t, m)

end ConcreteGap.Parameters
