import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Collision
import Foundations.Prob.Hiding

/-! The leftover hash lemma when a function of the hashed point is also given; truncation of uniform strings. -/

noncomputable section

namespace Pke

open Finset

/-- A universal hash of `x` is close to uniform jointly with `f x`: apply the leftover hash lemma fiber by
fiber. -/
theorem leftover_hash_given {X Y Z A : Type} [Fintype X] [Nonempty X] [DecidableEq Y] [Finite Z] [Nonempty Z]
    [Fintype A] [Nonempty A] (f : X → Y) {H : Z → X → A}
    (universal : ∀ x x', x ≠ x' → ((unif Z).pr fun z => H z x = H z x') ≤ 1 / Fintype.card A) {δ : X → ℝ}
    (hδ : ∀ x, 0 ≤ δ x) (card : ∀ x, (Fintype.card A : ℝ) ≤ 4 * δ x ^ 2 * #{x' | f x' = f x}) :
    Close ((unif X).ex δ) (law fun p : X × Z => (f p.1, p.2, H p.2 p.1)) (law fun p : X × Z × A => (f p.1, p.2)) := by
  have real : (law fun p : X × Z => (f p.1, p.2, H p.2 p.1)) = (unif X).bind fun x =>
      (law fun p : Z × {x' // f x' = f x} => (p.1, H p.1 p.2)).map fun q => (f x, q) := by
    conv_lhs => rw [law_prod, ← unif_bind_fiber f, Law.bind_bind]
    refine Law.bind_congr _ fun x => ?_
    rw [law_map, law_prod', law_bind]
    exact Law.bind_congr _ fun w => law_congr fun z => by rw [w.2]
  rw [real, law_prod]
  refine Close.bind_ex _ fun x => Close.map (leftover_hash_of_universal (fun z (w : {x' // f x' = f x}) => H z w)
    (fun w w' h => universal _ _ (Subtype.val_injective.ne h)) (hδ x) ?_) fun q => (f x, q)
  rw [Fintype.card_subtype]
  exact card x

theorem law_resize {m n : ℕ} (h : n ≤ m) : law (resize m n) = unif (V n) :=
  law_of_surjective (resize m n).toAddMonoidHom (Function.LeftInverse.surjective (resize_resize h))

/-- A space of bit strings has a projection to a shorter one that preserves the uniform law. -/
theorem exists_isProj_law_eq_unif {X Y : Type} [Bits X] [AddCommGroup X] [LinearBits X] [Finite X] [Bits Y]
    [AddCommGroup Y] [LinearBits Y] [Finite Y] (le : len X ≤ len Y) :
    ∃ cut : Y → X, IsProj cut ∧ law cut = unif X := by
  obtain ⟨φ, hφ⟩ := exists_isRenaming X
  obtain ⟨ψ, hψ⟩ := exists_isRenaming Y
  exact ⟨fun y => φ.symm (resize _ _ (ψ y)), hφ.proj_symm.comp (isProj_resize.comp hψ.proj),
    (law_equiv ψ fun v => φ.symm (resize _ _ v)).trans
      ((law_comp (law_resize le) φ.symm).trans (law_bijective φ.symm.bijective))⟩

end Pke
