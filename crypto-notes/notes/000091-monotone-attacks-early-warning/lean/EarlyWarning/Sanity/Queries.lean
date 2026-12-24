import EarlyWarning.Correctness.Messages
import EarlyWarning.Programs.Calculus
import EarlyWarning.Programs.HashInterface

/-! # Routines that query the hash functions -/

noncomputable section
namespace EarlyWarning

variable {α β γ ι : Type} [Words α] [Words β] [Words γ] {T T' : ℝ}

/-- A routine with the built-in instructions and with queries to `G` and `F`. -/
def UsesHashes (f : Hashes → α → Law β) (T : ℝ) : Prop := Routine ∅ hashes (fun O => f (O HashName.G, O HashName.F)) T

theorem Samples.usesHashes {f : α → Law β} (h : Samples ∅ f T) : UsesHashes (fun _ => f) T := h.routine

namespace UsesHashes

variable {f : Hashes → α → Law β}

theorem runsWithHashes [Residues β] (h : UsesHashes f T) (le : T + size β ≤ T') : RunsWithHashes ∅ f T' :=
  (Routine.runsWithOracles h).mono le

theorem congr {g : Hashes → α → Law β} (h : UsesHashes f T) (eq : ∀ O x, f O x = g O x) : UsesHashes g T := funext₂ eq ▸ h

theorem bind {g : Hashes → α × β → Law γ} (hf : UsesHashes f T) (hg : UsesHashes g T') :
    UsesHashes (fun O x => (f O x).bind fun y => g O (x, y)) (T + T') := Routine.bind hf hg

theorem map {g : α × β → γ} (hf : UsesHashes f T) (hg : Computes g T') :
    UsesHashes (fun O x => (f O x).map fun y => g (x, y)) (T + T') := Routine.map hf hg

theorem comp {g : γ → α} (hf : UsesHashes f T') (hg : Computes g T) : UsesHashes (fun O x => f O (g x)) (T + T') := Routine.comp hf hg

theorem pi [Fintype ι] [Residues β] {f : ι → Hashes → α → β} (h : ∀ i, UsesHashes (fun O x => .pure (f i O x)) T) :
    UsesHashes (fun O x => .pure fun i => f i O x) (Fintype.card ι * T) := (Routine.pi h).congr fun _ _ => Law.pi_pure _

theorem G : UsesHashes (fun O seed => .pure (O.G seed)) (2 ^ 37) := by
  have entry : UsesHashes (fun O p => .pure (O.1 p)) 124 :=
    (routine_ask oracleG).mono (by rw [size_query_G, size_answer_G]; norm_num)
  exact Routine.mono (pi fun i => pi fun j => entry.comp (.wiring fun seed : Seed => (seed, i, j)))
    (by rw [Fintype.card_fin, k_eq]; norm_num)

theorem F : UsesHashes (fun O p => .pure (O.F p)) (2 ^ 23) :=
  (routine_ask oracleF).mono (by push_cast; rw [size_query_F, size_answer_F]; norm_num)

end UsesHashes
end EarlyWarning
