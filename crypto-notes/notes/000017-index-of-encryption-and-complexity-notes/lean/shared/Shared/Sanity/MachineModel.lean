import Shared.Complexity.Machines.Hierarchy
import Shared.Complexity.PolyTime

/-!
# Turing machines and codes

This file tests `TuringMachine`, `Outputs`, `UsesSpace` and the codes of `Coded`. Small machines are run step by step, a machine
is shown to have neither random access nor advice, and the lengths of the codes of numbers, strings and tables are
computed.
-/

noncomputable section

namespace Complexity.Sanity.MachineModel

open TuringMachine

/-! ## Turing machines -/

/-- A machine without work tapes that prints its input and halts at the blank after it. -/
def copier : TuringMachine where
  states := 1
  tapes := 0
  start := 0
  action _ cell _ := ⟨cell.map fun _ => 0, .right, nofun, nofun, cell⟩

/-- After `t` steps the copier has printed the first `t` bits. -/
theorem copier_run (x : List Bool) (t : ℕ) (le : t ≤ x.length) :
    (copier.run x t).state = some copier.start ∧ (copier.run x t).inputHead = t + 1 ∧
      (copier.run x t).output = x.take t := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨state, head, out⟩ := ih (by omega)
    have cell : inputCell x (t + 1) = some x[t] := List.getElem?_eq_getElem (by omega)
    rw [run_succ, step_of_running state]
    generalize copier.run x t = c at head out
    simp only [act, head, out, cell, copier, Move.offset, Option.map_some, Option.toList_some]
    exact ⟨trivial, by omega, (List.take_succ_eq_append_getElem (by omega)).symm⟩

/-- The copier takes one step for each bit and one to halt. -/
theorem copier_outputs (x : List Bool) : copier.Outputs x x (x.length + 1) := by
  obtain ⟨state, head, out⟩ := copier_run x x.length le_rfl
  have cell : inputCell x (x.length + 1) = none := List.getElem?_eq_none le_rfl
  rw [Outputs, run_succ, step_of_running state]
  generalize copier.run x x.length = c at head out
  simp [act, head, out, cell, copier]

/-- The copier has not halted one step earlier. -/
theorem copier_not_outputs (x y : List Bool) : ¬copier.Outputs x y x.length := fun h => by
  simpa [h.1] using (copier_run x x.length le_rfl).1

/-- A machine that copies its input to a work tape and prints the tape on the way back. -/
def reverser : TuringMachine where
  states := 2
  tapes := 1
  start := 0
  action q cell tape :=
    if q = 0 then
      if cell.isSome then ⟨some 0, .right, fun _ => cell, fun _ => .right, none⟩
      else ⟨some 1, .stay, tape, fun _ => .left, none⟩
    else ⟨(tape 0).map fun _ => 1, .stay, tape, fun _ => .left, tape 0⟩

/-- A work tape keeps what is written on it: three bits are reversed in eight steps, and not in seven. -/
theorem reverser_outputs : reverser.Outputs [true, true, false] [false, true, true] 8 ∧
    ¬reverser.Outputs [true, true, false] [false, true, true] 7 := by
  unfold Outputs
  decide

/-- On three bits the reverser moves its work head three cells from the start, and no further. -/
theorem reverser_space : reverser.UsesSpace [true, true, false] 3 ∧ ¬reverser.UsesSpace [true, true, false] 2 := by
  refine ⟨fun t k => ?_, fun h => absurd (h 3 (0 : Fin 1)) (by decide)⟩
  rcases le_total t 8 with le | le
  · revert k
    interval_cases t <;> decide
  · rw [run_of_halted reverser_outputs.1.1 le]
    revert k
    decide

/-- A machine that moves its input head twice in one direction, once back, and prints the cell that it finds. -/
def bouncer (there back : Move) : TuringMachine where
  states := 4
  tapes := 0
  start := 0
  action q cell _ :=
    if q = 3 then ⟨none, .stay, nofun, nofun, cell⟩ else ⟨some (q + 1), if q = 2 then back else there, nofun, nofun, none⟩

/-- The input head stops at the blank cell at either end. -/
theorem bouncer_outputs : (bouncer .left .right).Outputs [true, false] [true] 4 ∧
    (bouncer .right .left).Outputs [true] [true] 4 ∧ (bouncer .right .left).Outputs [true, false] [false] 4 := by
  unfold Outputs
  decide

/-- No machine halts in zero steps. -/
theorem not_outputs_zero (M : TuringMachine) (x y : List Bool) : ¬M.Outputs x y 0 := fun h => nomatch h.1

/-- The input head moves one cell at a time. -/
theorem inputHead_le_succ (M : TuringMachine) (x : List Bool) (t : ℕ) : (M.run x t).inputHead ≤ t + 1 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [run_succ]
    cases h : (M.run x t).state with
    | none => rw [step_of_halted h]; omega
    | some q =>
      have := (M.act x (M.run x t) q).inputMove.natAbs_offset_le
      rw [step_of_running h]
      dsimp only
      omega

/-- There is no random access: for `t` steps a machine sees nothing but the first `t` bits of its input. -/
theorem run_append (M : TuringMachine) (p u v : List Bool) (t : ℕ) (le : t ≤ p.length) :
    M.run (p ++ u) t = M.run (p ++ v) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have head := inputHead_le_succ M (p ++ v) t
    rw [run_succ, run_succ, ih (by omega)]
    generalize M.run (p ++ v) t = c at head
    cases h : c.state with
    | none => rw [step_of_halted h, step_of_halted h]
    | some q =>
      have cell : inputCell (p ++ u) c.inputHead = inputCell (p ++ v) c.inputHead := by
        cases hc : c.inputHead with
        | zero => rfl
        | succ i => simp only [inputCell, List.getElem?_append_left (show i < p.length by omega)]
      have same : M.act (p ++ u) c q = M.act (p ++ v) c q := by rw [act, act, cell]
      have := (M.act (p ++ v) c q).inputMove.natAbs_offset_le
      rw [step_of_running h, step_of_running h, same]
      congr 1
      simp only [List.length_append]
      omega

/-- A machine that prints the last bit of its input needs more steps than there are bits before it. -/
theorem last_bit_takes_time (M : TuringMachine) (p : List Bool) (t : ℕ) (h : ∀ b, M.Outputs (p ++ [b]) [b] t) :
    p.length < t := by
  by_contra! le
  have := (h true).2
  rw [run_append M p _ [false] t le, (h false).2] at this
  simp at this

/-- A machine whose work head goes right for ever. -/
def walker : TuringMachine where
  states := 1
  tapes := 1
  start := 0
  action _ _ tape := ⟨some 0, .stay, tape, fun _ => .right, none⟩

/-- The walker never halts, and no bound holds for its space. -/
theorem walker_unbounded (x : List Bool) : (∀ y t, ¬walker.Outputs x y t) ∧ ∀ s, ¬walker.UsesSpace x s := by
  have run (t : ℕ) : (walker.run x t).state = some walker.start ∧ (walker.run x t).head (0 : Fin 1) = t := by
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      rw [run_succ, step_of_running ih.1]
      exact ⟨rfl, by dsimp only; rw [ih.2]; rfl⟩
  refine ⟨fun y t h => by simpa [h.1] using (run t).1, fun s h => ?_⟩
  have := h (s + 1) (0 : Fin 1)
  rw [(run _).2] at this
  omega

/-- There are countably many machines, so a machine cannot hold advice for every length. -/
theorem countable_machines : Countable TuringMachine :=
  Function.Surjective.countable (f := ofString) fun M =>
    let ⟨d, hd⟩ := M.exists_description
    ⟨d ++ [], hd []⟩

/-! ## Codes -/

/-- The codes of a bit, a number in unary, a bit string, a pair, an option, numbers in binary and an integer. -/
theorem encode_values :
    encode true = [true, false, false] ∧
    encode (2 : ℕ) = [true, false, true, false, false] ∧
    encode [true, false] = [true, true, false, false, true, false, false] ∧
    encode (false, true) = [true, false, true, false, false] ∧
    encode (some false) = [true, false, false] ∧
    encode (Binary.mk (6 : ℕ)) = encode [false, true, true] ∧
    encode (Binary.mk (0 : ℕ)) = encode [false] ∧
    encode (Binary.mk (-2 : ℤ)) = encode (true, [false, true]) ∧
    encode (-2 : ℤ) = encode ((0, 2) : ℕ × ℕ) := by
  decide

/-- No code is a proper prefix of another. -/
theorem eq_of_encode_prefix {β : Type} [Coded β] {a b : β} (h : encode a <+: encode b) : a = b := by
  obtain ⟨u, hu⟩ := h
  exact enc_injective (Tree.word_append_inj (v := []) (hu.trans (List.append_nil _).symm)).1

/-- Every code has odd length. -/
theorem odd_codeLength {β : Type} [Coded β] (b : β) : Odd (codeLength b) := by
  rw [codeLength_eq]
  induction enc b with
  | nil => exact odd_one
  | node l r hl hr => exact (hl.add_odd hr).add_one

/-- A natural number is written in unary. -/
theorem codeLength_nat (n : ℕ) : codeLength n = 2 * n + 1 := (codeLength_eq n).trans (size_enc_nat n)

/-- An integer is written in unary. -/
theorem codeLength_int (z : ℤ) : codeLength z = 2 * z.natAbs + 3 := by
  have : codeLength z = (enc z.toNat).size + (enc (-z).toNat).size + 1 := codeLength_eq z
  rw [this, size_enc_nat, size_enc_nat]
  omega

/-- A residue is written in unary. -/
theorem codeLength_zmod {q : ℕ} [NeZero q] (x : ZMod q) : codeLength x = 2 * x.val + 1 := codeLength_nat x.val

/-- The code of a list of bits is linear in its length, and depends on the number of ones. -/
theorem codeLength_bits (x : List Bool) : codeLength x = 2 * x.length + 2 * x.count true + 1 := by
  rw [codeLength_eq]
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [size_enc_cons, ih]
    cases b <;> simp [enc, Tree.ofBool, Tree.size] <;> omega

/-- A number in binary takes a constant number of cells for each digit. -/
theorem codeLength_binary (n : ℕ) :
    2 * n.log2 + 3 ≤ codeLength (Binary.mk n) ∧ codeLength (Binary.mk n) ≤ 4 * n.log2 + 5 := by
  have eq : codeLength (Binary.mk n) = _ := codeLength_bits ((List.range (n.log2 + 1)).map n.testBit)
  have := List.count_le_length (a := true) (l := (List.range (n.log2 + 1)).map n.testBit)
  simp only [List.length_map, List.length_range] at eq this
  omega

/-- The binary digits of a positive number are Mathlib's. -/
theorem enc_binary_eq_bits {n : ℕ} (h : n ≠ 0) : enc (Binary.mk n) = enc n.bits := by
  have size : n.bits.length = n.log2 + 1 := by
    rw [Nat.size_eq_bits_len]
    exact le_antisymm (Nat.size_le.2 Nat.lt_log2_self) (Nat.lt_size.2 (Nat.log2_self_le h))
  refine congrArg (enc : List Bool → Tree) (List.ext_getElem (by simp [size]) fun i _ hi => ?_)
  simp [Nat.testBit_eq_inth, List.getI_eq_getElem _ hi]

/-- The code of a table lists every argument with its value. -/
theorem codeLength_table {ι β : Type} [Fintype ι] [Coded ι] [Coded β] (f : ι → β) :
    codeLength f = ∑ i, (codeLength i + codeLength (f i) + 2) + 1 := by
  have eq : codeLength f = _ :=
    (codeLength_eq f).trans (size_enc_list ((allOf ι).map fun i => (⟨i, f i⟩ : Σ _, β)))
  rw [eq, List.map_map, allOf_eq, sum_map_sorted]
  simp only [codeLength_eq]
  rfl

/-- The code of a table is longer than the number of its arguments. -/
theorem card_lt_codeLength {ι : Type} [Finite ι] [Coded ι] {δ : ι → Type} [∀ i, Coded (δ i)] (f : ∀ i, δ i) :
    Nat.card ι < codeLength f := by
  have := length_lt_size_enc ((allOf ι).map fun i => (⟨i, f i⟩ : Σ i, δ i))
  rw [List.length_map, length_allOf] at this
  exact this.trans_eq (codeLength_eq f).symm

/-- A string of `n` bits that is given as a function on `Fin n` takes about `n ^ 2` cells. -/
theorem codeLength_vector {n : ℕ} (x : Fin n → Bool) :
    n ^ 2 + 3 * n + 1 ≤ codeLength x ∧ codeLength x ≤ n ^ 2 + 5 * n + 1 := by
  have bit (b : Bool) : 1 ≤ codeLength b ∧ codeLength b ≤ 3 := by cases b <;> decide
  have sum (c : ℕ) : ∑ i : Fin n, (2 * i.val + 1 + c) = n ^ 2 + c * n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih (Fin.init x)]; ring
  have index (i : Fin n) : codeLength i = 2 * i.val + 1 := codeLength_nat i.val
  rw [codeLength_table, ← sum 3, ← sum 5]
  constructor <;> refine Nat.succ_le_succ (Finset.sum_le_sum fun i _ => ?_) <;> have := bit (x i) <;> rw [index] <;> omega

/-- A function of `n` bits is written as its truth table, which has exponential length. -/
theorem two_pow_le_codeLength {n : ℕ} (f : (Fin n → Bool) → Bool) : 2 ^ n ≤ codeLength f := by
  rw [codeLength_table]
  refine le_trans ?_ (Nat.le_succ _)
  simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => codeLength i + codeLength (f i) + 2) 1 fun _ _ => by omega

end Complexity.Sanity.MachineModel
