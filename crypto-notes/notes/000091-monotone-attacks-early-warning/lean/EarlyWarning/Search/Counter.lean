import EarlyWarning.Programs.Calculus

/-!
# Counting acceptances

The decoder makes up to `2 ^ 114` runs for each interval, so their count does not fit into a word. It is kept in binary.
-/

noncomputable section
namespace EarlyWarning.Search
open Finset

/-- The lowest `L` binary digits of `n`. -/
def digits (L n : ℕ) : Fin L → Bool := fun j => n.testBit j

theorem digits_succ (L n : ℕ) : digits (L + 1) n = Fin.cons (decide (n % 2 = 1)) (digits L (n / 2)) :=
  funext (Fin.cases (by simp [digits]) fun j => by simp [digits, Nat.testBit_succ])

/-- Adding one bit to a binary number takes two gates for each digit. -/
theorem exists_increment (L : ℕ) : ∃ add : Bool × (Fin L → Bool) → Fin L → Bool,
    Computes add (80 * L) ∧ ∀ b n, add (b, digits L n) = digits L (n + b.toNat) := by
  induction L with
  | zero => exact ⟨fun p => p.2, IsWiring.id.snd.computes.mono (by simp), fun _ _ => funext fun j => j.elim0⟩
  | succ L ih =>
    obtain ⟨add, time, correct⟩ := ih
    refine ⟨fun p => Fin.cons (p.1 ^^ p.2 0) (add (p.1 && p.2 0, fun j => p.2 j.succ)), ?_, fun b n => ?_⟩
    · have input : IsWiring fun p : Bool × (Fin (L + 1) → Bool) => p := .id
      have gate (op : Bool → Bool → Bool) : Computes (fun p : Bool × (Fin (L + 1) → Bool) => op p.1 (p.2 0)) 40 :=
        ((Computes.table fun p : Bool × Bool => op p.1 p.2).comp_wiring _ (input.fst.prodMk (input.snd.eval 0))).mono
          (by norm_num)
      have cons : IsWiring fun p : Bool × (Fin L → Bool) => (Fin.cons p.1 p.2 : Fin (L + 1) → Bool) :=
        .pi (Fin.cases (by simpa using IsWiring.id.fst) fun j => by simpa using IsWiring.id.snd.eval j)
      have higher := time.comp ((gate and).pair (IsWiring.pi fun j : Fin L => input.snd.eval j.succ).computes)
      exact (((gate xor).pair higher).wiring_comp _ cons).mono (by push_cast; linarith)
    · simp only [digits_succ, Fin.cons_zero, Fin.cons_succ]
      rw [correct]
      congr 1
      · cases b <;> rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
      · congr 1
        cases b <;> rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

/-- Whether at least `m` of some bits are set. The counter starts at `2 ^ 128 - m`, so that its highest digit is the answer. -/
theorem computes_atLeast {ι : Type} [Fintype ι] (few : Fintype.card ι < 2 ^ 128) (m : ℕ) :
    Computes (fun b : ι → Bool => decide (m ≤ #{i | b i = true})) (Fintype.card ι * 2 ^ 14) := by
  classical
  obtain ⟨add, time, correct⟩ := exists_increment 129
  have count (start : ℕ) (S : Finset ι) :
      Computes (fun b : ι → Bool => digits 129 (start + #{i ∈ S | b i = true})) (#S * 2 ^ 14) := by
    induction S using Finset.induction_on with
    | empty => simpa using (IsWiring.const (digits 129 start)).computes
    | insert i S hi ih =>
      refine ((time.comp ((IsWiring.apply i).computes.pair ih)).mono ?_).congr fun b => ?_
      · rw [card_insert_of_notMem hi]
        push_cast
        linarith
      · rw [correct, filter_insert]
        cases b i <;> simp [hi, add_assoc]
  refine ((count (2 ^ 128 - m) univ).wiring_comp (· (Fin.last 128)) (.apply _)).congr fun b => ?_
  have : #{i | b i = true} ≤ Fintype.card ι := card_le_univ _
  rw [digits, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
  omega

end EarlyWarning.Search
