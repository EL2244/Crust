import SizeDepth.RAM.Instructions
import SizeDepth.Speedup.Memory

/-! # The speedup for random-access machines -/

noncomputable section

namespace SizeDepth

open Complexity Finset

namespace RAM

variable (R : RAM)

/-- The registers in the state `s`. -/
def registers {w : ℕ} (s : Word w) : Register Unit → Word w
  | .state => s
  | .readAddress _ => R.readAddress s
  | .writeAddress _ => R.writeAddress s
  | .writeData _ => R.writeData s

/-- The run of `R` on `x`. -/
def computation (w k : ℕ) (x : List Bool) : Computation Unit where
  register r t := (R.registers (R.run w k x t).1 r).val
  memory _ t a := if a < 2 ^ w then ((R.run w k x t).2 (wordOf w a)).val else 0
  next seen r := (R.registers (R.next (wordOf w (seen (.inl .state))) (wordOf w (seen (.inr ())))) r).val
  register_succ r t := by
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.is_lt, ite_true, wordOf_val]
    rfl
  memory_succ _ t := funext fun a => by
    have step : (R.run w k x (t + 1)).2 = Function.update (R.run w k x t).2 (R.writeAddress (R.run w k x (t + 1)).1)
      (R.writeData (R.run w k x (t + 1)).1) := rfl
    simp only [step, registers]
    generalize R.writeAddress (R.run w k x (t + 1)).1 = address
    by_cases same : a = address.val
    · simp [same]
    · rw [Function.update_of_ne same]
      refine ite_congr rfl (fun lt => ?_) fun _ => rfl
      rw [Function.update_of_ne fun eq => same (by rw [← eq, val_wordOf, Nat.mod_eq_of_lt lt])]

/-- The digits of a word whose `k` leading bits are given. -/
theorem leading_bits (f : ℕ → Bool) {k w : ℕ} (le : k ≤ w) :
    ∑ i ∈ range k, (f i).toNat * 2 ^ (w - 1 - i) < 2 ^ w ∧
      ∀ l < w, (∑ i ∈ range k, (f i).toNat * 2 ^ (w - 1 - i)).testBit l = (decide (w - 1 - l < k) && f (w - 1 - l)) := by
  induction k generalizing f w with
  | zero => simp
  | succ k ih =>
    obtain ⟨w, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    obtain ⟨lt, digits⟩ := ih (fun i => f (i + 1)) (Nat.le_of_succ_le_succ le)
    have first : ∑ i ∈ range (k + 1), (f i).toNat * 2 ^ (w + 1 - 1 - i) =
        2 ^ w * (f 0).toNat + ∑ i ∈ range k, (f (i + 1)).toNat * 2 ^ (w - 1 - i) := by
      rw [sum_range_succ', Nat.add_comm, Nat.mul_comm]
      exact congrArg _ (sum_congr rfl fun i _ => by congr 2; omega)
    rw [first]
    refine ⟨by cases f 0 <;> simp <;> omega, fun l hl => ?_⟩
    rw [Nat.testBit_two_pow_mul_add _ lt]
    split
    · simp [digits l ‹_›, show w - l = w - 1 - l + 1 by omega]
    · obtain rfl : l = w := by omega
      cases h : f 0 <;> simp [h]

variable {R} {Ω : Type} {e : Ω → Tree} {x : Ω → List Bool} {w k d : Ω → ℕ}

/-- Each digit of the initial memory is zero or a bit of the input. -/
theorem checkable_initialMemory (hw : PTime e w) (hk : BTime e k) (le : ∀ ω, k ω ≤ w ω) (wide : ∀ ω, w ω ≤ d ω) :
    CheckableSeq e (fun ω => (R.computation (w ω) (k ω) (x ω)).memory () 0) Empty (fun ω => bitAt (x ω)) d fun _ => 0 := by
  have hw' := hw.btime
  refine Checkable.of_bits (Q := fun p l => (0 < p.2.val ∧ p.2.val < 2 ^ w p.1 ∧ w p.1 - 1 - l < k p.1) ∧
      bitAt (x p.1) ⟨(p.2.val - 1) * k p.1 + (w p.1 - 1 - l)⟩ = true) hw.weaken
    (.of_le_two_pow fun _ => (wide _).trans Nat.lt_two_pow_self.le) (fun p => ?_)
    (.and (.of_pdec (by polytime)) (.lookup (by polytime))) fun ⟨ω, ⟨a⟩⟩ l hl => ?_
    <;> simp only [computation] <;> split
  · exact Fin.isLt _
  · exact Nat.two_pow_pos _
  · rename_i lt
    change l < w ω at hl
    simp only [run, initialMemory, val_wordOf, Nat.mod_eq_of_lt lt]
    cases a with
    | zero => simp
    | succ a =>
      rw [Fin.val_ofNat, Nat.testBit_mod_two_pow, (leading_bits (fun i => (x ω).getD (a * k ω + i) false) (le ω)).2 l hl]
      simp [lt, hl, bitAt]
  · simp [*]

theorem CheckableMaps.isShallow (maps : CheckableMaps R e w (fun ω => (x ω).length) k (fun ω => bitAt (x ω)) d)
    (hw : PTime e w) (hk : BTime e k) (le : ∀ ω, k ω ≤ w ω) (wide : ∀ ω, w ω ≤ d ω) :
    Computation.IsShallow e (fun ω => R.computation (w ω) (k ω) (x ω)) (fun ω => bitAt (x ω)) d := by
  have bound : BTime e fun ω => 2 ^ w ω := by polytime
  have bits : HasBits (fun ω => 2 ^ w ω) d := .of_le_two_pow fun ω => Nat.pow_le_pow_right Nat.two_pos (wide ω)
  have ofState (r) : CheckableSeq e (fun ω s => (R.registers (wordOf (w ω) s) r).val) Empty (fun ω => bitAt (x ω)) d
      fun _ => 0 := by
    have var : BTime (ext e fun _ => Binary ℕ) fun p => p.2.val := PTime.var
    cases r
    · exact Checkable.of_btime (ptime_wordOf hw.weaken var)
    · exact maps.readAddress.apply hw Sigma.fst ptree_ext var var
    · exact maps.writeAddress.apply hw Sigma.fst ptree_ext var var
    · exact maps.writeData.apply hw Sigma.fst ptree_ext var var
  refine ⟨fun r => ?_, fun _ => checkable_initialMemory hw hk le wide, fun r => ?_⟩
  · exact ((ofState r).comp (maps.start.apply hw id .self hk hk) bound bits fun _ => Fin.isLt _).congr fun _ => by
      rw [wordOf_val]; rfl
  · have seen (q) : BTime (ext e fun _ => Register Unit ⊕ Unit → Binary ℕ) fun p => (p.2 q).val := by polytime
    exact (((ofState r).pull Sigma.fst ptree_ext).comp (maps.next.apply hw Sigma.fst ptree_ext (seen (.inl .state))
      (seen (.inr ()))) bound.weaken (bits.comp _) fun _ => Fin.isLt _).congr fun _ => by rw [wordOf_val]; rfl

theorem seen_lt (w k : ℕ) (x : List Bool) (t : ℕ) : ∀ q, (R.computation w k x).seen t q < 2 ^ w
  | .inl _ => Fin.isLt _
  | .inr _ => by simp [Computation.seen, computation]

end RAM

/-- **A RAM as a formula.** The last bit of the state after `t < H⁴` steps is found by uniform formulas in which a path
passes `H` nodes and sums over `H³` bits, up to a polynomial in the size of the short data. These data include the word
length in unary. -/
theorem RAM.IsUniform.definable {Ω : Type} {e : Ω → Tree} {R : RAM} (hR : R.IsUniform) {x : Ω → List Bool}
    {w k t H : Ω → ℕ} (le : ∀ ω, k ω ≤ w ω) (lt : ∀ ω, t ω < H ω ^ 4) (hn : BTime e fun ω => (x ω).length)
    (hw : PTime e w) (hk : BTime e k) (ht : BTime e t) (hH : BTime e H) :
    ∃ a : ℕ, Definable e (fun ω => (R.run (w ω) (k ω) (x ω) (t ω)).1.val.val % 2 = 1) SumVariable (fun ω => bitAt (x ω))
      (fun ω => H ω * (e ω).size ^ a) fun ω => H ω ^ 3 * (e ω).size ^ a := by
  have pos (ω) : 0 < H ω := Nat.pos_of_ne_zero fun zero => by simpa [zero] using lt ω
  -- The depth `d` covers a word, an instruction and `log H`.
  obtain ⟨b, hb, maps⟩ := hR.checkableMaps (fun ω => bitAt (x ω)) hw hn hk
  obtain ⟨l, hl, log⟩ := hH.exists_length
  obtain ⟨d, hd, covers⟩ := ((hw.pbound.add hb).add hl.pbound).exists_ptime
  have wide (ω) : w ω ≤ d ω := by have := covers ω; omega
  have deep (ω) : b ω ≤ d ω := by have := covers ω; omega
  have long (ω) : l ω ≤ d ω := by have := covers ω; omega
  have words (ω) := Nat.pow_le_pow_right Nat.two_pos (wide ω)
  have states := ((maps d wide deep).isShallow hw hk le wide).speedup hH hd pos
    (fun ω => (log ω).le.trans (Nat.pow_le_pow_right Nat.two_pos (long ω)))
    (fun ω q _ _ => (RAM.seen_lt _ _ _ _ q).trans_le (words ω)) .state
  have last := (Checkable.pull states (fun ω => ⟨ω, ⟨t ω⟩⟩) (PTime.ptree_ext ht)).congr
    (f' := fun ω => (R.run (w ω) (k ω) (x ω) (t ω)).1.val.val) fun ω => (ite_eq_left (lt ω)).symm
  obtain ⟨a, small⟩ := hd.succ.pbound.pow 3
  have cube (ω) : (d ω + 1) ^ 3 ≤ 2 ^ a * (e ω).size ^ a := by
    rw [← Nat.mul_pow]
    exact (small ω).trans (Nat.pow_le_pow_left (by have := (e ω).size_pos; omega) a)
  refine ⟨a, (last.guess (P := fun _ s => s % 2 = 1) (n := fun ω => 2 ^ w ω) (by polytime)
    ((HasBits.of_le_two_pow words).mono fun ω => le_mul_succ_sq (pos ω)) (fun _ => Fin.isLt _) (.of_pdec (by polytime))).mono
    ⟨2 ^ a, fun ω => le_add_right ?_⟩ ⟨2 ^ a, fun ω => ?_⟩⟩ <;> rw [Nat.mul_left_comm] <;> refine Nat.mul_le_mul_left _ ?_
  exacts [(Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ 2)).trans (cube ω), cube ω]

end SizeDepth
