import Shared.Cryptography.Writing

/-! # A space of bit strings is a set of plain strings -/

noncomputable section
namespace Cryptography
open Complexity

/-- Tuples and tables of bits are identified with plain strings by reordering the bits, in polynomial time. -/
theorem exists_flattening (X : ℕ → Type) [∀ n, Coded (X n)] [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))]
    [∀ n, AddCommGroup (X n)] [∀ n, LinearBits (X n)] (h : PSpace enc X) :
    ∃ (a : ℕ → ℕ) (φ : ∀ n, X n ≃ Str (a n)), (∀ n, a n = len (X n)) ∧ PTime enc a ∧
      (Efficient fun n x => φ n x) ∧ (Efficient fun n z => (φ n).symm z) ∧ ∀ n, IsProj (φ n) ∧ IsProj (φ n).symm := by
  obtain ⟨W⟩ := exists_writing h
  have bijective (n : ℕ) : Function.Bijective (W.write n) := by
    refine ⟨fun x y e => Faithful.inj (funext fun i => ?_), fun z => ?_⟩
    · simpa [W.write_eq, bits] using congrFun e ((W.position n).symm i)
    · obtain ⟨x, hx⟩ := LinearBits.surj (α := X n) fun i => z ((W.position n).symm i)
      exact ⟨x, funext fun i => by simpa [W.write_eq, bits] using congrFun hx (W.position n i)⟩
  let φ (n : ℕ) := Equiv.ofBijective _ (bijective n)
  have inverse (n z) : W.write n ((φ n).symm z) = z := (φ n).apply_symm_apply z
  refine ⟨W.length, φ, fun n => by simpa [len] using Nat.card_congr (W.position n), W.ptime_length,
    efficient_iff.2 W.ptime_write, efficient_iff.2 ?_, fun n => ⟨W.isProj n, fun i => ?_⟩⟩
  · exact W.readable (n := fun p : Σ n, Str (W.length n) => p.1) PTime.self.weaken (PTime.var.congr fun p => inverse ..)
  · have same (z : Str (W.length n)) : bit i ((φ n).symm z) = z ((W.position n).symm i) := by
      simpa [W.write_eq] using congrFun (inverse n z) ((W.position n).symm i)
    simp only [same]
    exact IsProj.apply (δ := fun _ => F2) ((W.position n).symm i) ()

end Cryptography
