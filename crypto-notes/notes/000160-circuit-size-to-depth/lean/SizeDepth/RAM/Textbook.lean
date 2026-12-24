import SizeDepth.RAM.Textbook.Uniform
import SizeDepth.RAM.LowerBound

/-!
# The word RAM of the textbooks

A fixed program with the usual instructions is a special case of the paper's uniform RAM, as the paper remarks after
Definition 10.2. This shows that the paper's model can compute what it should, and it carries the lower bound over.
-/

namespace SizeDepth

open Complexity Shared

/-- **A uniform RAM simulates a program step for step,** with words that are longer by a constant factor once they can hold
the length of the input. -/
theorem exists_ram_simulating (p : WordRAM.Program) : ∃ (R : RAM) (c : ℕ), 0 < c ∧ R.IsUniform ∧
    ∀ (w : ℕ) (x : List Bool) (y t : ℕ), p.Outputs w (x.map Bool.toNat) [] [y] t →
      (R.run (c * (w + (x.length.log2 + c))) 1 x t).1.val.val % 2 = y % 2 :=
  let ⟨k, within⟩ := Textbook.exists_within p
  ⟨Textbook.ram p (k + 5), k + 5, by omega, Textbook.isUniform_ram p _, fun _ _ _ _ => Textbook.run_ram_mod_two within rfl⟩

/-- The longer word length is constructible too. -/
theorem ConstructibleIn.longer {w : ℕ → ℕ} (hw : ConstructibleIn w fun n => n) (short : ExponentAtMost w 0) (c : ℕ) :
    ConstructibleIn (fun n => c * (w n + (n.log2 + c))) fun n => n := by
  have length (n : ℕ) : (encode n).length = 2 * n + 1 := (codeLength_eq_size n).trans (size_enc_nat n)
  let e (n : ℕ) : Tree := enc (Binary.mk (encode n).length, Binary.mk (w n))
  have both : InTime (fun n : ℕ => encode n) (fun n => (e n).word) fun n => n :=
    .node (InTime.length.mono ⟨2, fun n => (length n).trans_le (Nat.le_succ _)⟩) hw
  have hn : BTime e fun n => n :=
    (BTime.divNat (m := fun n : ℕ => (encode n).length) (PTree.self (e := e)).fst (.const 2)).congr
      fun n => by rw [length]; omega
  have hw' : BTime e w := (PTree.self (e := e)).snd
  obtain ⟨j, rest⟩ := PTree.inTime ((BTime.const c).mulNat (hw'.addNat (hn.log2.btime.addNat (.const c))))
  have size : ExponentAtMost (fun n => (e n).size) 0 :=
    (((((ExponentAtMost.id.const_mul 2).add_const zero_le_one 1).of_le fun n => (length n).le).size_binary).add
      short.size_binary).add_const le_rfl 1
  exact (both.comp rest).mono (BigO.rfl.add (((size.pow_small j).bigO_power zero_lt_one).mono_right fun n => by simp [power]))

/-- The lower bound for the word RAM of the textbooks. -/
theorem word_ram_lower_bound : WordRAMLowerBound := by
  rintro ε pos small w short easy ⟨p, C, decides⟩
  obtain ⟨R, c, one, uniform, simulates⟩ := exists_ram_simulating p
  refine ram_lower_bound ε pos small R uniform (fun n => c * (w n + (n.log2 + c))) (fun _ => 1) (fun n => ?_) ?_ ?_
    ⟨C, fun x t late => ?_⟩
  · have wide : n.log2 + 1 ≤ c * (w n + (n.log2 + c)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ one)
    have := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos wide)
    dsimp only
    omega
  · simp only [Nat.log2_eq_log_two]
    exact (short.add (ExponentAtMost.id.log.add_const le_rfl c)).const_mul c
  · simp only [List.forall_mem_cons]
    exact ⟨easy.longer short c, InTime.const _, nofun⟩
  · rw [simulates _ x _ t ((decides x).mono late)]
    split <;> simp [*]

theorem constructible_logarithm (b : ℕ) : ConstructibleIn (fun n => b * n.log2 + b) fun n => n :=
  constructibleIn_of_btime (by polytime) fun _ => le_rfl

theorem exponentAtMost_logarithm (b : ℕ) : ExponentAtMost (fun n => b * n.log2 + b) 0 := by
  simpa only [Nat.log2_eq_log_two] using (ExponentAtMost.id.log.const_mul b).add_const le_rfl b

/-- The lower bound for words of ordinary length. -/
theorem ordinary_word_ram_lower_bound : OrdinaryWordRAMLowerBound := fun ε pos small ⟨p, b, c, decides⟩ =>
  word_ram_lower_bound ε pos small _ (exponentAtMost_logarithm b) (constructible_logarithm b) ⟨p, c, decides⟩

end SizeDepth
