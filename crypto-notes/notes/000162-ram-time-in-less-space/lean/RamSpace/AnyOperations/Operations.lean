import RamSpace.AnyOperations.Statement
import RamSpace.Background.Numerals

/-! # Operations are exactly what the calculus computes in space `O(w)` -/

namespace RamSpace.AnyOperations

open Complexity Context

variable {α : Type} {Γ : Context α} {k : ℕ} {w : α → ℕ} {u : ∀ a, Fin k → Word (w a)}

/-- To read a fixed number of words, one after another, is to compute each of them. -/
theorem reads_words (hw : Γ.Computes w) (fits : Γ.Fits w) :
    (Γ.Reads fun a => (List.ofFn (u a)).flatMap wordBits) ↔ ∀ i, Γ.Computes fun a => u a i := by
  induction k with
  | zero => exact iff_of_true ((Reads.const []).congr (by simp)) (·.elim0)
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatMap_cons, Fin.forall_fin_succ, ← ih (u := fun a i => u a i.succ)]
    exact ⟨fun h => ⟨(h.readWord hw fits).congr (by simp), (h.drop hw).congr (by simp)⟩,
      fun ⟨first, rest⟩ => (Reads.wordBits hw first).append rest⟩

theorem Operation.computes (o : Operation k) (hw : Γ.Computes w) (fits : Γ.Fits w) (hu : ∀ i, Γ.Computes fun a => u a i) :
    Γ.Computes fun a => o.eval (u a) := by
  obtain ⟨T, c, run⟩ := o.small
  have printed := Computes.of_machine (fun a => run _ (u a)) ((Reads.unary hw).append ((reads_words hw fits).2 hu)) (by space)
    (by simpa only [length_wordBits])
  simpa only [readWord_wordBits] using printed.reads.readWord hw fits

def Operation.ofComputes (f : ∀ {w : ℕ}, (Fin k → Word w) → Word w)
    (h : ∀ ⦃α : Type⦄ ⦃Γ : Context α⦄ ⦃w : α → ℕ⦄ ⦃u : ∀ a, Fin k → Word (w a)⦄, Γ.Computes w → Γ.Fits w →
      (∀ i, Γ.Computes fun a => u a i) → Γ.Computes fun a => f (u a)) : Operation k where
  eval := f
  small := by
    let Γ := initial (fun a : Σ w, Fin k → Word w => unary a.1 ++ (List.ofFn a.2).flatMap wordBits) fun a => a.1
    have fits : Γ.Fits fun a => a.1 := .space
    have input : Γ.Reads fun a => unary a.1 ++ (List.ofFn a.2).flatMap wordBits :=
      Reads.input (Γ := Γ) <| ((fits.add (.const 1)).add (fits.const_mul k)).of_le fun a => (natSize_le_self _).trans <| by
        simp [Γ, -List.map_ofFn]
    obtain ⟨hw, words⟩ := input.of_unary
    have value := h hw fits ((reads_words hw fits).1 words)
    obtain ⟨T, c, run⟩ := ((Reads.wordBits hw value).computes (by simpa only [length_wordBits])).exists_machine
    exact ⟨T, c, fun w u => run ⟨w, u⟩⟩

end RamSpace.AnyOperations
