import AndGates.Average.Linear
import AndGates.Background.Signs
import AndGates.Background.Subspaces
import Shared.Algebra.Fields.Trace

/-!
# The hash maps a large subspace onto the field (the second half of Lemma 5.7)

For a random key, a nontrivial sum of bits of the hash is unlikely to vanish on a given subspace. This is the argument of
Alon, Goldreich, Håstad and Peralta. A union bound over these sums completes the proof.
-/

namespace AndGates

open Finset Module Signs

variable {q m χ e : ℕ}

/-- The polynomial of a nonzero string has few roots. -/
theorem BinaryField.pr_evalBits_eq_zero (E : BinaryField m) {x : Vec q} (hx : x ≠ 0) :
    ((unif E).pr fun z => E.evalBits x z = 0) ≤ q / 2 ^ m := by
  classical
  have roots := Polynomial.card_filter_eval_eq_zero_le (E.toPolynomial_ne_zero hx) univ
  have degree := (E.natDegree_toPolynomial_lt hx).le.trans ((ceilDiv_le_iff_le_mul E.pos).2 (Nat.le_mul_of_pos_left q E.pos))
  rw [pr_unif, E.card_eq]
  push_cast
  gcongr
  simpa only [E.eval_toPolynomial] using roots.trans degree

/-- A nonzero linear form `l` of the product `ω₂ x(ω₁)` seldom vanishes for all `x` in `U`. -/
theorem BinaryField.pr_form_vanishes (E : BinaryField m) {l : E → 𝔽₂} (add : ∀ a b, l (a + b) = l a + l b)
    (ne : ∃ y, l y ≠ 0) (U : Submodule 𝔽₂ (Vec q)) :
    ((unif (E × E)).pr fun ω => ∀ x ∈ U, l (ω.2 * E.evalBits x ω.1) = 0) ≤ 1 / 2 ^ finrank 𝔽₂ U + q / 2 ^ m := by
  classical
  have multiples (c : E) : (∀ a, l (a * c) = 0) ↔ c = 0 := by
    obtain ⟨y, hy⟩ := ne
    refine ⟨fun h => by_contra fun hc => hy (by simpa [hc] using h (y / c)), fun h a => by simpa [h] using add 0 0⟩
  calc ((unif (E × E)).pr fun ω => ∀ x ∈ U, l (ω.2 * E.evalBits x ω.1) = 0)
      = (unif (E × E)).ex fun ω => (unif U).ex fun x => bitSign (l (ω.2 * E.evalBits x.1 ω.1)) := by
        rw [Law.pr_eq]
        exact Law.ex_congr _ fun ω => (ex_additive (by simp [E.evalBits_add, mul_add, add]) (by simp)).symm
    _ = (unif U).ex fun x => (unif E).pr fun z => E.evalBits x.1 z = 0 := by
        rw [Law.ex_comm]
        refine Law.ex_congr _ fun x => ?_
        rw [ex_unif_pair, Law.pr_eq]
        exact Law.ex_congr _ fun z => ex_additive (by simp [add_mul, add]) (multiples (E.evalBits x.1 z))
    _ ≤ (unif U).ex fun x => (if x = 0 then 1 else 0) + q / 2 ^ m := by
        refine Law.ex_mono _ fun x => ?_
        split_ifs with hx
        · exact le_add_of_le_of_nonneg (Law.pr_le_one ..) (by positivity)
        · simpa using E.pr_evalBits_eq_zero (x := x.1) (by simpa using hx)
    _ = 1 / 2 ^ finrank 𝔽₂ U + q / 2 ^ m := by
        rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, ← Law.mass, mass_unif', card_submodule]
        norm_num

/-- For all but a few keys, the hash maps a given large subspace onto the whole field. -/
theorem Construction.pr_hash_not_onto (P : Construction q m χ e) (hχ : χ ≤ m) (U : Submodule 𝔽₂ (Vec q)) :
    ((unif (P.E × P.E)).pr fun ω => U.map (P.hashMap ω) ≠ ⊤) ≤ 2 ^ χ * (1 / 2 ^ finrank 𝔽₂ U + q / 2 ^ m) := by
  classical
  let firstBits (y : P.E) : P.K := P.K.ofBits (slice (P.E.ofBits.symm y) 0 χ)
  have onto : Function.Surjective firstBits := fun z => by
    have pad (x : Vec χ) : slice (slice x 0 m) 0 χ = x := funext fun i => by simp [slice, i.2.trans_le hχ]
    exact ⟨P.E.ofBits (slice (P.K.ofBits.symm z) 0 m), by simp [firstBits, pad]⟩
  calc ((unif (P.E × P.E)).pr fun ω => U.map (P.hashMap ω) ≠ ⊤)
      ≤ (unif (P.E × P.E)).pr fun ω => ∃ α ∈ univ.erase 0, ∀ x ∈ U, Algebra.trace 𝔽₂ P.K (α * P.hash ω x) = 0 := by
        refine Law.pr_mono _ fun ω h => ?_
        obtain ⟨z, missed⟩ := not_forall.1 (mt Submodule.eq_top_iff'.2 h)
        obtain ⟨l, one, zero⟩ := Submodule.exists_dual_eq_one_of_notMem missed
        obtain ⟨α, eq⟩ := FiniteField.exists_forall_eq_trace_mul l
        exact ⟨α, mem_erase.2 ⟨fun h => by simp [eq, h] at one, mem_univ α⟩, fun x hx => eq _ ▸ zero _ ⟨x, hx, rfl⟩⟩
    _ ≤ #(univ.erase (0 : P.K)) * (1 / 2 ^ finrank 𝔽₂ U + q / 2 ^ m) := by
        refine Law.pr_exists_mem_le_card_mul _ _ fun α hα => ?_
        obtain ⟨y, hy⟩ := onto.exists.1 (FiniteField.exists_trace_mul_eq 𝔽₂ (ne_of_mem_erase hα) 1)
        exact P.E.pr_form_vanishes (l := fun y => Algebra.trace 𝔽₂ P.K (α * firstBits y))
          (by simp [firstBits, slice_add, mul_add]) ⟨y, hy ▸ one_ne_zero⟩ U
    _ ≤ 2 ^ χ * (1 / 2 ^ finrank 𝔽₂ U + q / 2 ^ m) := by
        gcongr
        exact_mod_cast (card_le_univ _).trans_eq P.K.card_eq

end AndGates
