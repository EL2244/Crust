import Foundations.Bits.Strings
import Foundations.Circuit.Boolean

/-! # A circuit as a sequence of instructions

An instruction adds a function of two cells of a memory to a third cell. What a block of b instructions adds to the memory depends only on
the 2b cells that it reads. -/

noncomputable section
namespace CircuitMinimization.Evaluation
open Pke Classical

/-- The cell to write, the two cells to read, and the function to apply. -/
abbrev Instruction (Cell : Type) : Type := Cell × (Bool → Cell) × (F2 → F2 → F2)

variable {Cell : Type}

/-- The memory after m instructions. -/
def run (program : ℕ → Instruction Cell) (memory : Cell → F2) : ℕ → Cell → F2
  | 0 => memory
  | m + 1 => fun w => run program memory m w + if w = (program m).1 then
      (program m).2.2 (run program memory m ((program m).2.1 true)) (run program memory m ((program m).2.1 false)) else 0

theorem run_congr {p p' : ℕ → Instruction Cell} (memory : Cell → F2) : ∀ {m}, (∀ i < m, p i = p' i) → run p memory m = run p' memory m
  | 0, _ => rfl
  | m + 1, same => by rw [run, run, same m m.lt_succ_self, run_congr memory (m := m) fun i lt => same i (by omega)]

/-- A block changes the memory by a function of what the cells that it reads held before. -/
theorem block_effect : ∀ {b : ℕ} (block : Fin b → Instruction Cell), ∃ change : (Fin b × Bool → F2) → Cell → F2,
    ∀ program memory m, (∀ k : Fin b, program (m + k) = block k) → ∀ w,
      run program memory (m + b) w = run program memory m w + change (fun i => run program memory m ((block i.1).2.1 i.2)) w
  | 0, _ => ⟨fun _ _ => 0, fun _ _ _ _ _ => (add_zero _).symm⟩
  | b + 1, block => by
    obtain ⟨change, effect⟩ := block_effect fun k : Fin b => block k.castSucc
    let read (u : Fin (b + 1) × Bool → F2) (side : Bool) :=
      u (.last b, side) + change (fun i => u (i.1.castSucc, i.2)) ((block (.last b)).2.1 side)
    refine ⟨fun u w => change (fun i => u (i.1.castSucc, i.2)) w +
      if w = (block (.last b)).1 then (block (.last b)).2.2 (read u true) (read u false) else 0, fun program memory m fits w => ?_⟩
    have last : program (m + b) = block (.last b) := fits (.last b)
    rw [← Nat.add_assoc, run]
    simp only [effect program memory m fun k => fits k.castSucc, last, add_assoc, read]

/-- Cells for n inputs, the two constants and N gates. -/
abbrev Wire (n N : ℕ) : Type := (Fin n ⊕ F2) ⊕ Fin N

def initial {n N : ℕ} (x : V n) : Wire n N → F2 := Sum.elim (Sum.elim x id) fun _ => 0

/-- After m instructions every wire of a circuit with m gates is in a cell, and the cells of later gates are untouched. -/
theorem program_of_gates {n N m : ℕ} {S : Set (V n → F2)} (circuit : Circuit (inputs (V n)) m S) (fits : m ≤ N) :
    ∃ program : ℕ → Instruction (Wire n N), (∀ x (j : Fin N), m ≤ j → run program (initial x) m (.inr j) = 0) ∧
      ∀ g ∈ S, ∃ w, (∀ j : Fin N, m ≤ j → w ≠ .inr j) ∧ ∀ x, run program (initial x) m w = g x := by
  induction circuit with
  | start =>
    refine ⟨fun _ => (.inl (.inr 0), fun _ => .inl (.inr 0), fun _ _ => 0), fun _ _ _ => rfl, ?_⟩
    rintro g (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨.inl (.inl i.1), nofun, fun _ => rfl⟩, ⟨.inl (.inr c), nofun, fun _ => rfl⟩]
  | @gate m S a b op _ ha hb ih =>
    obtain ⟨program, blank, holds⟩ := ih (by omega)
    obtain ⟨left, -, left_holds⟩ := holds a ha
    obtain ⟨right, -, right_holds⟩ := holds b hb
    let longer := Function.update program m (.inr ⟨m, fits⟩, fun side => cond side left right, op)
    have step (x w) : run longer (initial x) (m + 1) w =
        run program (initial x) m w + if w = .inr ⟨m, fits⟩ then op (a x) (b x) else 0 := by
      rw [run, run_congr (p' := program) _ fun i lt => Function.update_of_ne lt.ne ..]
      simp [longer, left_holds, right_holds]
    refine ⟨longer, fun x j later => ?_, ?_⟩
    · rw [step, blank x j (by omega), ite_eq_right fun e => by cases e; simp at later, add_zero]
    · rintro g (rfl | old)
      · exact ⟨.inr ⟨m, fits⟩, fun j later e => by cases e; simp at later, fun x => by
          rw [step, blank x _ le_rfl, ite_eq_left rfl, zero_add]⟩
      · obtain ⟨w, early, value⟩ := holds g old
        exact ⟨w, fun j later => early j (by omega), fun x => by rw [step, value, ite_eq_right (early _ le_rfl), add_zero]⟩

/-- A function of size N is computed by N instructions. The next instruction reads the result. -/
theorem program_of_circuit {n N : ℕ} {f : V n → F2} (small : HasCirc f N) :
    ∃ program : ℕ → Instruction (Wire n N), ∀ x, run program (initial x) N ((program N).2.1 true) = f x := by
  obtain ⟨S, circuit, output⟩ : ∃ S, Circuit (inputs (V n)) N S ∧ f ∈ S := by
    obtain ⟨m, le, some⟩ := hasCirc_F2.1 small
    clear small
    induction le with
    | refl => exact some
    | step _ ih => exact ih.elim fun S h => ⟨_, h.1.gate (· + ·) h.2 h.2, .inr h.2⟩
  obtain ⟨program, -, holds⟩ := program_of_gates circuit le_rfl
  obtain ⟨w, -, value⟩ := holds f output
  refine ⟨Function.update program N (w, fun _ => w, fun _ _ => 0), fun x => ?_⟩
  rw [run_congr (p' := program) _ fun i lt => Function.update_of_ne lt.ne .., Function.update_self]
  exact value x

end CircuitMinimization.Evaluation
