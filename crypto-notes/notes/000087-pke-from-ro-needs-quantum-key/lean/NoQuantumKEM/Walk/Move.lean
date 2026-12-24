import NoQuantumKEM.Walk.Instruments

/-!
# The procedure Move

Eve has a key that passes the measurement `M`, and wants one that passes `M'`. She measures `M'`. If it succeeds, the
move is accepted. Otherwise the move is rejected, and she repairs her key by measuring `M`, `M'`, `M`, … until `M`
succeeds.

The paper's procedure aborts after `R` failed attempts at repair. Ours goes on with the damaged key. So it always has
one of two outcomes, and a failed repair is one small error among others.
-/

noncomputable section
namespace NoQuantumKEM
open Shared.Quantum

variable {W : Register}

/-- An operation on the key that has the outcome yes or no. -/
abbrev YesNo (W : Register) : Type := Bool → Op W → Op W

/-- Up to `R` times: measure `M`, and stop if it succeeds; otherwise measure `M'` and ignore the outcome. -/
def repair (M M' : YesNo W) : (R : ℕ) → Op W → Op W
  | 0, ρ => ρ
  | R + 1, ρ => M true ρ + repair M M' R (∑ b, M' b (M false ρ))

/-- The paper's `Move`. Its outcome says whether the move is accepted. -/
def move (M M' : YesNo W) (R : ℕ) : YesNo W
  | true, ρ => M' true ρ
  | false, ρ => repair M M' R (M' false ρ)

section
variable {M M' : YesNo W} (h : IsInstrument M) (h' : IsInstrument M')
include h h'

theorem isChannel_repair (R : ℕ) : IsChannel (repair M M' R) := by
  induction R with
  | zero => exact isChannel_id
  | succ R ih =>
    exact (h.channel_comp (Ψ := fun b ρ => bif b then ρ else repair M M' R (∑ b, M' b ρ))
      (Bool.rec (ih.comp h'.isChannel_sum) isChannel_id)).isChannel_sum.congr fun _ => Fintype.sum_bool _

theorem isInstrument_move (R : ℕ) : IsInstrument (move M M' R) := by
  have after : move M M' R = fun b ρ => cond b id (repair M M' R) (M' b ρ) := funext (Bool.rec rfl rfl)
  exact after ▸ h'.channel_comp (Ψ := (cond · id (repair M M' R))) (Bool.rec (isChannel_repair h h' R) isChannel_id)

end

/-! ## A move makes at most `2 R + 1` measurements -/

variable {X Y : Register} [AddCommGroup Y] {M M' : (X → Y) → YesNo W} {q : ℕ}
  (h : InstrumentCosts M q) (h' : InstrumentCosts M' q)
include h h'

theorem costs_repair (R : ℕ) : Costs (fun H => repair (M H) (M' H) R) (2 * R * q) := by
  have stop : Costs (fun (_ : X → Y) (ρ : Op W) => ρ) 0 := .const isChannel_id
  induction R with
  | zero => exact stop.mono (Nat.zero_le _)
  | succ R ih =>
    have again := (h'.andThen fun _ => stop).andThen ih
    exact ((h.andThen (next := fun b H ρ => bif b then ρ else repair (M H) (M' H) R (∑ b, M' H b ρ))
      (r := q + 2 * R * q) (Bool.rec again (stop.mono (Nat.zero_le _)))).mono (le_of_eq (by ring))).congr
        fun _ _ => Fintype.sum_bool _

theorem costs_move (R : ℕ) : InstrumentCosts (fun H => move (M H) (M' H) R) ((2 * R + 1) * q) := by
  have rest : ∀ b, Costs (fun H ρ => bif b then ρ else repair (M H) (M' H) R ρ) (2 * R * q) :=
    Bool.rec (costs_repair h h' R) ((Costs.const isChannel_id).mono (Nat.zero_le _))
  exact ((h'.bind fun b => .of_channel (rest b) b).mono (le_of_eq (by ring))).congr fun H b ρ => by
    cases b <;> simp [move]

end NoQuantumKEM
