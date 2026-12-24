import SizeDepth.Speedup.Memory
import Shared.Complexity.Machines.Basic

/-!
# A Turing machine is a machine with memory

Each tape is a memory, and the position of its head is a register. So the construction for random-access machines
(Section 10.3) serves for Turing machines too, and we do not need the circuits of Pippenger and Fischer (Lemma 8.2).
-/

noncomputable section

namespace SizeDepth

open Complexity TuringMachine

/-- The element of a finite type that has a given number. -/
def ofNumber {ρ : Type} [Finite ρ] [Nonempty ρ] (n : ℕ) : ρ :=
  (Finite.equivFin ρ).symm ⟨n % Nat.card ρ, Nat.mod_lt _ Nat.card_pos⟩

@[simp] theorem ofNumber_number {ρ : Type} [Finite ρ] [Nonempty ρ] (r : ρ) : ofNumber (number r) = r :=
  (Equiv.symm_apply_eq _).2 (Fin.ext (Nat.mod_eq_of_lt (number_lt r)))

/-- The tapes of a machine. -/
inductive TapeOf (M : TuringMachine)
  | input | output | work (j : Fin M.tapes)
deriving Fintype

variable {M : TuringMachine}

instance : Coded (TapeOf M) := .ofFinite _

namespace Tapes

open Equiv (intEquivNat)

/-- The cells `0, -1, 1, -2, …` of a work tape get the addresses `0, 1, 2, 3, …`. -/
theorem intEquivNat_apply (i : ℤ) : intEquivNat i = if i < 0 then 2 * i.natAbs - 1 else 2 * i.natAbs := by
  cases i with
  | ofNat n => rfl
  | negSucc n => rw [ite_eq_left (Int.negSucc_lt_zero n)]; rfl

theorem intEquivNat_symm_apply (a : ℕ) :
    intEquivNat.symm a = if a % 2 = 0 then ((a / 2 : ℕ) : ℤ) else -((a / 2 + 1 : ℕ) : ℤ) := by
  rw [Equiv.symm_apply_eq, intEquivNat_apply]
  split_ifs <;> omega

/-- The address of the cell under a head. -/
def head (c : M.Config) : TapeOf M → ℕ
  | .input => c.inputHead
  | .output => c.output.length
  | .work j => intEquivNat (c.head j)

/-- The content of the cell with a given address. -/
def cell (x : List Bool) (c : M.Config) : TapeOf M → ℕ → Option Bool
  | .input, a => inputCell x a
  | .output, a => c.output[a]?
  | .work j, a => c.tape j (intEquivNat.symm a)

/-! ## One step -/

/-- The state and the symbols under the heads. There are finitely many views. -/
abbrev View (M : TuringMachine) : Type := Option (Fin M.states) × Option Bool × (Fin M.tapes → Option Bool)

def view (x : List Bool) (c : M.Config) : View M := (c.state, inputCell x c.inputHead, fun j => c.tape j (c.head j))

/-- The action of the machine. Once it has halted, it rewrites what it reads and stays where it is. -/
def action (v : View M) : Action M.states M.tapes :=
  v.1.elim ⟨none, .stay, v.2.2, fun _ => .stay, none⟩ (M.action · v.2.1 v.2.2)

/-- The symbol that a head leaves behind. -/
def written (v : View M) : TapeOf M → Option Bool
  | .input => v.2.1
  | .output => (action v).print
  | .work j => (action v).write j

/-- Where a head goes from the address `a`, if the input has length `n`. -/
def moved (n : ℕ) (v : View M) : TapeOf M → ℕ → ℕ
  | .input, a => min (a + (action v).inputMove.offset).toNat (n + 1)
  | .output, a => a + (action v).print.toList.length
  | .work j, a => intEquivNat (intEquivNat.symm a + ((action v).move j).offset)

variable (M) (x : List Bool) (k : ℕ)

theorem run_succ_eq : M.run x (k + 1) =
    let c := M.run x k
    let a := action (view x c)
    { state := a.next
      inputHead := min (c.inputHead + a.inputMove.offset).toNat (x.length + 1)
      tape := fun j i => if i = c.head j then a.write j else c.tape j i
      head := fun j => c.head j + (a.move j).offset
      output := c.output ++ a.print.toList } := by
  have inside := M.inputHead_le x k
  rw [run_succ]
  generalize M.run x k = c at *
  obtain ⟨_ | q, i, tape, head, output⟩ := c
  · simp only [step, action, view, Option.elim, Move.offset, Config.mk.injEq] at inside ⊢
    exact ⟨trivial, by omega, by funext j i; split <;> simp [*], by simp, by simp⟩
  · rfl

theorem state_succ : (M.run x (k + 1)).state = (action (view x (M.run x k))).next := by rw [run_succ_eq]

theorem head_succ (j : TapeOf M) :
    head (M.run x (k + 1)) j = moved x.length (view x (M.run x k)) j (head (M.run x k) j) := by
  cases j <;> simp [run_succ_eq, head, moved]

theorem cell_succ (j : TapeOf M) (a : ℕ) : cell x (M.run x (k + 1)) j a =
    if a = head (M.run x k) j then written (view x (M.run x k)) j else cell x (M.run x k) j a := by
  cases j with
  | input => split <;> simp [cell, head, written, view, *]
  | output =>
    have (l : List Bool) (o : Option Bool) : (l ++ o.toList)[a]? = if a = l.length then o else l[a]? := by
      cases o <;> grind
    rw [run_succ_eq]
    exact this _ _
  | work j =>
    rw [run_succ_eq]
    exact if_congr intEquivNat.symm_apply_eq rfl rfl

theorem head_le (j : TapeOf M) : head (M.run x k) j ≤ 2 * k + 1 := by
  cases j with
  | input =>
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := (action (view x (M.run x k))).inputMove.natAbs_offset_le
      rw [head_succ, moved]
      omega
  | output => exact (M.length_output_le x k).trans (by omega)
  | work j =>
    have := M.natAbs_head_le x k j
    rw [head, intEquivNat_apply]
    split <;> omega

/-! ## The computation -/

/-- The registers after a step with the view `v`, before which the heads were at the addresses `a`. -/
def registers {M : TuringMachine} (n : ℕ) (v : View M) (a : TapeOf M → ℕ) : Register (TapeOf M) → ℕ
  | .state => number (action v).next
  | .readAddress j => moved n v j (a j)
  | .writeAddress j => a j
  | .writeData j => number (written v j)

/-- The view, decoded from the numbers that the processor sees. -/
def decode {M : TuringMachine} (seen : Register (TapeOf M) ⊕ TapeOf M → ℕ) : View M :=
  (ofNumber (seen (.inl .state)), ofNumber (seen (.inr .input)), fun j => ofNumber (seen (.inr (.work j))))

/-- The run of `M` on `x`. -/
def computation : Computation (TapeOf M) where
  register
    | .state, k => number (M.run x k).state
    | .readAddress j, k => head (M.run x k) j
    | .writeAddress j, k => head (M.run x (k - 1)) j
    | .writeData j, k => if k = 0 then 0 else number (written (view x (M.run x (k - 1))) j)
  memory j k a := number (cell x (M.run x k) j a)
  next seen := registers x.length (decode seen) fun j => seen (.inl (.readAddress j))
  register_succ r k := by
    have decoded : (((M.run x k).state, cell x (M.run x k) .input (head (M.run x k) .input),
        fun j => cell x (M.run x k) (.work j) (head (M.run x k) (.work j))) : View M) = view x (M.run x k) := by
      simp [view, cell, head]
    cases r <;> simp [registers, decode, decoded, state_succ, head_succ]
  memory_succ j k := funext fun a => by simp [cell_succ, Function.update_apply, apply_ite number]

/-- In the first `k` steps all numbers are `O(k)`. -/
theorem exists_seen_le : ∃ c, ∀ x k q, (computation M x).seen k q ≤ 2 * k + c := by
  refine ⟨Nat.card (Option (Fin M.states)) + Nat.card (Option Bool) + 1, fun x k q => ?_⟩
  obtain (_ | j | j | j) | j := q <;> simp only [Computation.seen, computation, Sum.elim_inl, Sum.elim_inr]
  · exact (number_lt _).le.trans (by omega)
  · exact (head_le ..).trans (by omega)
  · exact (head_le ..).trans (by omega)
  · split
    exacts [Nat.zero_le _, (number_lt _).le.trans (by omega)]
  · exact (number_lt _).le.trans (by omega)

end Tapes

end SizeDepth
