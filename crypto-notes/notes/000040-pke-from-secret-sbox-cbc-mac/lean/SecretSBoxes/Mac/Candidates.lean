import SecretSBoxes.Circuits
import SecretSBoxes.Mac.Equations

/-!
# Checking candidates

A circuit can test whether a table is consistent with the samples. So to solve the puzzle it is enough to write down a
list of tables, one of which is right up to a constant word.
-/

set_option synthInstance.maxSize 4096
namespace SecretSBoxes.Mac
open Complexity

/-- A circuit computes the tag from the table and the message, with polynomially many gates for each word. -/
theorem tag_circuit : ∃ s : ℕ → ℕ,
    (∀ r w, HasCirc (fun p : Table w × Message r w => tag p.1 p.2) (r * s w)) ∧ PolyInN s := by
  obtain ⟨s, step, poly⟩ : ∃ s : ℕ → ℕ,
      (∀ w, HasCirc (fun p : (Table w × Word w) × Word w => p.1.1 (p.2 + p.1.2)) (s w)) ∧ PolyInN s :=
    ⟨_, fun w => (wires fun p : (Table w × Word w) × Word w => p.1.1).lookup
      ((wires fun p : (Table w × Word w) × Word w => p.2).add (wires fun p : (Table w × Word w) × Word w => p.1.2)),
      by poly_in_N⟩
  refine ⟨s, fun r w => ?_, poly⟩
  induction r with
  | zero => exact (IsProj.const 0).hasCirc.congr fun p => chain_nil p.1 0 p.2
  | succ r shorter =>
    have state := shorter.comp (wires fun p : Table w × Message (r + 1) w => (p.1, fun i : Fin r => p.2 i.castSucc))
    have next := (step w).comp ((wires fun p : Table w × Message (r + 1) w => (p.1, p.2 (Fin.last r))).prodMk state)
    exact (next.congr fun p => chain_last p.1 0 p.2).mono (by rw [Nat.succ_mul]; omega)

/-- Consistency can be tested in size linear in the number of samples. -/
theorem consistent_circuit (r : ℕ) : ∃ s : ℕ → ℕ,
    (∀ w M, Decides (fun p : Table w × Data r w M => Consistent p.1 p.2) ((M + 1) * s w)) ∧ PolyInN s := by
  obtain ⟨a, onto, _⟩ : ∃ a : ℕ → ℕ, (∀ w, Decides (fun T : Table w => ∀ y, ∃ v, T v = y) (a w)) ∧ PolyInN a :=
    ⟨_, fun w => .all fun y => .any fun v => .eq (wires fun T : Table w => T v) (wires fun _ => y), by poly_in_N⟩
  obtain ⟨b, tags, _⟩ := tag_circuit
  refine ⟨fun w => a w + (r * b w + 2 * len (Word w) + 1), fun w M => ?_, by poly_in_N⟩
  have fits (i : Fin M) := Decides.eq ((tags r w).comp (wires fun p : Table w × Data r w M => (p.1, (p.2 i).1)))
    (wires fun p => (p.2 i).2)
  have both := Decides.connective And ((onto w).comp (wires fun p : Table w × Data r w M => p.1)) (.all fits)
  exact (both.congr fun p => and_congr_left' Finite.surjective_iff_bijective.symm).hasCirc.mono
    (Nat.le.intro (k := M * a w + r * b w + 2 * len (Word w)) (by rw [Fintype.card_fin]; ring))

/-- Given circuits for a list of tables, one circuit tries each of them with each constant word, and outputs a consistent
table if there is one. -/
theorem check_candidates (r : ℕ) : ∃ c : ℕ, ∀ w ≥ 1, ∀ (M Z : ℕ) (L : Type) [Fintype L] (C : L → Data r w M → Table w),
    (∀ l, HasCirc (C l) Z) → ∃ A : Data r w M → Table w, HasCirc A (Fintype.card L * (Z + (M + 1) * N w ^ c)) ∧
      ∀ data, (∃ l d, Consistent (fun v => C l data v + d) data) → Consistent (A data) data := by
  obtain ⟨s, test, _⟩ := consistent_circuit r
  obtain ⟨c, bound⟩ : PolyInN fun w => N w * (s w + 5 * len (Table w)) := by poly_in_N
  refine ⟨c, fun w w_pos M Z L _ C sizes => ?_⟩
  -- The tables of the list are computed once. The rest of the circuit reads them along with the samples.
  have shifted (i : L × Word w) : HasCirc (fun (p : Data r w M × (L → Table w)) v => p.2 i.1 v + i.2) _ :=
    (wires fun p : Data r w M × (L → Table w) => p.2 i.1).add (wires fun _ _ => i.2)
  have tested (i : L × Word w) := (test w M).comp ((shifted i).prodMk (wires fun p => p.1))
  dsimp only at tested
  obtain ⟨A, size, finds⟩ := Decides.select (good := fun (p : Data r w M × (L → Table w)) T => Consistent T p.1)
    (candidate := fun (i : L × Word w) p v => p.2 i.1 v + i.2) tested shifted
  have list : HasCirc (fun data l => C l data) _ := .pi_const sizes
  refine ⟨_, (list.share size).mono ?_, fun data ⟨l, d, consistent⟩ => finds (data, fun l => C l data) ⟨(l, d), consistent⟩⟩
  rw [Fintype.card_prod, card_word, mul_assoc, ← mul_add]
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul_left _ (bound w w_pos))) _)
  exact Nat.le.intro (k := 5 * M * N w * len (Table w)) (by ring)

end SecretSBoxes.Mac
