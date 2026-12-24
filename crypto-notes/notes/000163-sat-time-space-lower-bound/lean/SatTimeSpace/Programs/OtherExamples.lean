import SatTimeSpace.Statements
/-!
# The other two models have random access
-/
namespace SatTimeSpace.Programs

/-! ## A Turing machine that jumps -/

section
open TM

/-- Walk along the ones of the input, write a 1 at that place on the work tape, jump to the address
so formed, and answer the bit found there. -/
abbrev jumper : TM.Machine where
  states := 3
  symbols := 0
  tapes := 1
  start := 0
  action
    | 0, some true, _ => ⟨.inl 0, fun _ => none, .right, fun _ => .right⟩
    | 0, _, _ => ⟨.inl 1, fun _ => some 1, .stay, fun _ => .stay⟩
    | 1, _, _ => ⟨.inl 2, fun _ => none, .jump 0, fun _ => .stay⟩
    | 2, bit, _ => ⟨.inr (bit.getD false), fun _ => none, .stay, fun _ => .stay⟩

theorem _root_.SatTimeSpace.tm_has_random_access : TMHasRandomAccess := by
  refine ⟨jumper, fun x k far ⟨rest, begins⟩ => ?_⟩
  have near : k < 2 ^ k := k.lt_two_pow_self
  have walking : ∀ t ≤ k, run jumper x t = ⟨.inl 0, t, fun _ => 0, fun _ => t⟩ := fun t ht => by
    induction t with
    | zero => rfl
    | succ t ih =>
      have one : x[t]? = some true := by simp [← begins, List.getElem?_append, show t < k from ht]
      simp [run, ih (by omega), step, Config.target, one]
      omega
  have written : run jumper x (k + 1) = ⟨.inl 1, k, fun _ => .single k 1, fun _ => k⟩ := by
    have zero : x[k]? = some false := by simp [← begins]
    simp [run, walking k le_rfl, step, Config.target, zero]
    omega
  have jumped : run jumper x (k + 2) = ⟨.inl 2, 2 ^ k, fun _ => 0, fun _ => k⟩ := by
    rw [run, written]
    simp [step, Config.target, Finsupp.support_single k (show (1 : Fin 2) ≠ 0 by decide), far.le]
  have halted : run jumper x (k + 3) = ⟨.inr x[2 ^ k], 2 ^ k, fun _ => 0, fun _ => k⟩ := by
    rw [run, jumped]
    simp [step, Config.target, far, far.le]
  refine ⟨congrArg Config.state halted, fun t ht _ => ?_⟩
  obtain early | rfl | rfl | rfl : t ≤ k ∨ t = k + 1 ∨ t = k + 2 ∨ t = k + 3 := by omega
  · rw [walking t early]; exact ⟨by simp, show t < _ by omega⟩
  · rw [written]
    exact ⟨(Finset.card_le_card Finsupp.support_single_subset).trans (by simp), show k < _ by omega⟩
  · rw [jumped]; exact ⟨by simp, show k < _ by omega⟩
  · rw [halted]; exact ⟨by simp, show k < _ by omega⟩

end

/-! ## A word RAM that finds the middle bit -/

section
open Complexity.WordRAM

def middleBit : Program :=
  [.const 1 1, .input 2 0,
    -- The word length is recovered from n and the number of words.
    .length 3, .op .sub 3 3 1, .op .sub 4 2 1, .op .div 4 4 3, .op .add 4 4 1,
    -- Read the word that holds bit n / 2, and take that bit from it.
    .op .shiftRight 2 2 1, .op .div 5 2 4, .op .add 5 5 1, .input 5 5,
    .op .mod 2 2 4, .op .shiftRight 5 5 2, .op .and 5 5 1, .print 5]

theorem middleBit_outputs (w : ℕ) (y : List ℕ) :
    let one := BitVec.ofNat w 1
    let n := BitVec.ofNat w (y.getD 0 0)
    let width := (n - one) / (BitVec.ofNat w y.length - one) + one
    let middle := n >>> one.toNat
    let word := BitVec.ofNat w (y.getD (middle / width + one).toNat 0)
    middleBit.Outputs w y [] [(word >>> (middle % width).toNat &&& one).toNat] 15 := by
  have straight : ∀ t ≤ 15, (middleBit.run w y [] t).pc = t ∧ middleBit.run w y [] t =
      (middleBit.take t).foldl (fun C i => i.exec y C) (middleBit.run w y [] 0) := fun t ht => by
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      obtain ⟨pc, config⟩ := ih (by omega)
      rw [List.take_succ_eq_append_getElem (show t < middleBit.length from ht), List.foldl_append,
        ← config]
      simp only [Program.run, pc, List.getElem?_eq_getElem (show t < middleBit.length from ht)]
      refine ⟨?_, rfl⟩
      generalize middleBit.run w y [] t = C at pc
      have : t < 15 := ht
      interval_cases t <;> exact congrArg (· + 1) pc
  refine ⟨(straight 15 le_rfl).1.ge, ?_⟩
  rw [(straight 15 le_rfl).2]
  rfl

/-- If n ≥ w², the number of words of w bits that n bits fill determines w. -/
theorem width_of_words {n w : ℕ} (positive : 0 < w) (long : w * w ≤ n) :
    (n - 1) / ((n + w - 1) / w) + 1 = w := by
  have many : w ≤ (n + w - 1) / w := (Nat.le_div_iff_mul_le positive).2 (by omega)
  have := Nat.div_add_mod (n + w - 1) w
  have := Nat.mod_lt (n + w - 1) positive
  have := Nat.le_mul_self w
  rw [Nat.div_eq_of_lt_le (k := w - 1) (by rw [Nat.sub_one_mul]; omega)
    (by rw [Nat.sub_add_cancel positive]; omega), Nat.sub_add_cancel positive]

theorem sum_digits (digit : ℕ → Bool) (w : ℕ) :
    ∑ i ∈ Finset.range w, (digit i).toNat * 2 ^ i = Nat.ofBits fun i : Fin w => digit i := by
  induction w generalizing digit with
  | zero => rfl
  | succ w ih =>
    simp [Finset.sum_range_succ', Nat.ofBits_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul, ih,
      Function.comp_def, mul_comm 2]

theorem middleBit_correct {x : List Bool} {w : ℕ} (positive : 0 < w) (long : w * w ≤ x.length)
    (fits : x.length < 2 ^ w) :
    middleBit.Outputs w (packed w x) [] [(x.getD (x.length / 2) false).toNat] 15 := by
  have outputs := middleBit_outputs w (packed w x)
  extract_lets one n width middle word at outputs
  have := Nat.le_mul_self w
  have words : (x.length + w - 1) / w = (x.length - 1) / w + 1 := by
    rw [← Nat.add_div_right _ positive]; congr 1; omega
  have few := Nat.div_le_self (x.length - 1) w
  have inside := Nat.div_le_div_right (c := w) (show x.length / 2 ≤ x.length - 1 by omega)
  have hone : one.toNat = 1 := Nat.mod_eq_of_lt (by omega)
  have hn : n.toNat = x.length := Nat.mod_eq_of_lt fits
  have hwidth : width.toNat = w := by
    have count : BitVec.ofNat w (packed w x).length - one = .ofNat w ((x.length + w - 1) / w) := by
      simp [packed, Nat.ceilDiv_eq_add_pred_div, one, BitVec.ofNat_add, BitVec.add_sub_cancel]
    rw [BitVec.toNat_add, BitVec.toNat_udiv, count, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega)),
      hone, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := _ / w) (by omega), width_of_words positive long]
    exact Nat.mod_eq_of_lt (by omega)
  have hmiddle : middle.toNat = x.length / 2 := by rw [BitVec.toNat_ushiftRight, hone, hn]; rfl
  have hword : word.toNat = Nat.ofBits fun i : Fin w => x.getD (x.length / 2 / w * w + i) false := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_udiv, hmiddle, hwidth, hone,
      Nat.mod_eq_of_lt (a := _ + 1) (by omega), packed, List.getD_cons_succ, List.getD_eq_getElem?_getD,
      List.getElem?_map, Nat.ceilDiv_eq_add_pred_div, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, sum_digits]
    exact Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow _)
  rwa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_umod, hmiddle, hwidth, hone, hword,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit,
    Nat.testBit_ofBits_lt _ _ (Nat.mod_lt _ positive), Nat.div_add_mod'] at outputs

/-- The program never stores anything. -/
theorem middleBit_memory (w : ℕ) (y : List ℕ) : middleBit.UsesSpace w y [] 0 := by
  intro t a _
  induction t with
  | zero => rfl
  | succ t ih =>
    have untouched : ∀ C : Config w, ∀ i ∈ middleBit, (i.exec y C).mem = C.mem := by
      simp [middleBit, Instr.exec, Config.assign]
    simp only [Program.run]
    split
    · rwa [untouched _ _ (List.mem_of_getElem? ‹_›)]
    · exact ih

theorem _root_.SatTimeSpace.word_ram_has_random_access : WordRAMHasRandomAccess := by
  refine ⟨15, (middleBit, 1), 64, fun x b found long =>
    ⟨15, 0, by simp, by simp, ?_, middleBit_memory _ _⟩⟩
  have square : ∀ k, 6 ≤ k → (k + 1) * (k + 1) ≤ 2 ^ k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; nlinarith
  have outputs := middleBit_correct (x := x) (Nat.succ_pos _)
    ((square _ ((Nat.le_log2 (by omega)).2 long)).trans (Nat.log2_self_le (by omega))) Nat.lt_log2_self
  rw [List.getD_eq_getElem?_getD, found] at outputs
  rwa [one_mul]

end
end SatTimeSpace.Programs
