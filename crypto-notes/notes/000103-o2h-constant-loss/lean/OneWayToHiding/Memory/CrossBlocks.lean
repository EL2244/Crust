import OneWayToHiding.Walk.Blocks
import OneWayToHiding.Memory.Clock
import OneWayToHiding.Memory.Repertoire

/-! # Part (2) of a step: active states cross their block -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m h n : ℕ} {A : Attacker a b} (B : Blocks A h n) (code : ClockCode n m)

/-- The other end of the same block. -/
def otherEnd : Clock → Clock
  | .startOf i => .endOf i
  | .endOf i => .startOf i

theorem pairs_otherEnd : Pairs n otherEnd := by rintro (i | i) <;> simp [otherEnd]

/-- The gates that are due, given the clock and whether the state is inactive. -/
def due : Clock × Bool → Circuit a b A.Qubit
  | (.startOf i, false) => B.block i
  | (.endOf i, false) => (B.block i).inv
  | (_, true) => []

def crossBlocks (R : Repertoire A.Qubit) : Program a b (A.Qubit ⊕ Work a b m) :=
  chosenCircuit R code.short h (due B) ++ code.moveIf (!·.1.2) otherEnd

theorem crossBlocks_stored {R : Repertoire A.Qubit} (plays : ∀ i, R.Plays (B.block i)) (s : Setting A)
    (Ψ : WalkState (A.Qubit → Bool)) :
    (crossBlocks B code R).op s.O s.side s.S *ᵥ code.stored a b Ψ = code.stored a b ((B.setting s).crossBlocks Ψ) := by
  have fits (address : Clock × Bool) : (due B address).length ≤ h ∧ R.Plays (due B address) := by
    rcases address with ⟨i | i, _ | _⟩
    exacts [⟨B.length_le i, plays i⟩, ⟨Nat.zero_le h, nofun⟩,
      ⟨by simpa [due, Circuit.inv] using B.length_le i, (plays i).inv⟩, ⟨Nat.zero_le h, nofun⟩]
  refine code.mulVec_stored pairs_otherEnd (fun c x => if x.1 then Ψ c x else 0)
    (fun c x => if x.1 then 0 else (due B (c, false)).op s.O s.side *ᵥ Ψ c x) (fun c hc => ?_) fun c _ => ?_
  · simp only [ClockCode.storedAt, mulVec_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [crossBlocks, Program.op_append, ← mulVec_mulVec, chosenCircuit_held (fun _ _ => rfl) _ _ _ _ _ _ (fits _).1 (fits _).2,
      code.moveIf_held pairs_otherEnd hc (φ := (!·.1.2)) fun _ _ => rfl, code.read_short, code.decode_encode c hc]
    rcases x with ⟨_ | _, flag⟩
    · simp
    · simp [due]
  · funext ⟨z, flag⟩
    cases c <;> cases z <;> simp [BlockSetting.crossBlocks, Blocks.setting, otherEnd, due, Circuit.op_inv]

end OneWayToHiding.Memory
