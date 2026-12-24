import TwoSource.FoldedCodes.Equations

/-!
# Folded Reed–Solomon codes (Section 10)

The code that hands the labels down a tree needs two properties. Its distance keeps the trees for different labels
apart, and list recovery is the reason that there are few ways for a label to be bad. Throughout, `γ` generates the
multiplicative group of the field, a symbol has length `ℓ`, a message has length `r ℓ`, and a codeword has `N` symbols.
-/

noncomputable section

namespace TwoSource

open Polynomial hiding funext
open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {γ : F} {ℓ r N s : ℕ}

/-- **Lemma 10.1(a).** Two codewords have fewer than `r` symbols in common. -/
theorem folded_distance (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (fits : N * ℓ < Fintype.card F)
    {f f' : List F} (hf : f.length = r * ℓ) (hf' : f'.length = r * ℓ) (ne : f ≠ f') :
    #{b ∈ range N | foldedSymbol γ ℓ f b = foldedSymbol γ ℓ f' b} < r := by
  obtain ⟨nonzero, degree⟩ := toPoly_sub hf hf' ne
  refine Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt
    (card_blocks_le hγ (Nat.le_sub_one_of_lt fits) le_rfl nonzero (filter_subset _ _) fun b hb i hi => ?_) degree)
  rw [eval_sub, ← getD_foldedSymbol γ f b hi, (mem_filter.1 hb).2, getD_foldedSymbol γ f' b hi, sub_self]

/-- **Lemma 10.1(b).** Fewer than `q ^ s` codewords have `2 s r` symbols in a set of fewer than `2 ^ s / ℓ`. -/
theorem folded_list_recovery (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (fits : N * ℓ < Fintype.card F)
    (r_pos : 0 < r) (r_le : r ≤ N) (s_pos : 0 < s) (s_le : 2 * s ≤ ℓ) (B : Finset (List F)) (few : ℓ * #B < 2 ^ s) :
    ∃ B' : Finset (List F), #B' < Fintype.card F ^ s ∧
      ∀ f : List F, f.length = r * ℓ → 2 * s * r ≤ #{b ∈ range N | foldedSymbol γ ℓ f b ∈ B} → f ∈ B' := by
  classical
  -- One multilinear polynomial vanishes on every run of `s` consecutive entries of a member of `B`.
  obtain ⟨Q, nonzero, vanishes⟩ := exists_multilinear (fun (x : Fin ℓ × B) (i : Fin s) => x.2.val.getD (x.1 + i) 0)
    (by simpa using few)
  let equation (f : List F) := multilinear Q fun i => (toPoly f).comp (C (γ ^ i.val) * X)
  obtain ⟨messages, mem_messages⟩ := (List.finite_length_eq F (r * ℓ)).exists_finset
  refine ⟨{f ∈ messages | equation f = 0}, few_solutions hγ ((Nat.mul_le_mul_right ℓ r_le).trans_lt fits) nonzero _
    fun f hf => (mem_filter.1 hf).imp_left (mem_messages f).1, fun f length many => ?_⟩
  -- Each symbol of `f` in `B` gives `ℓ - s` roots of `Q(f(Z), f(γ Z), …)`, which is more than its degree allows.
  refine mem_filter.2 ⟨(mem_messages f).2 length, by_contra fun ne => ?_⟩
  have roots := card_blocks_le hγ (Nat.le_sub_one_of_lt fits) (Nat.sub_le ℓ s) ne
    (filter_subset (foldedSymbol γ ℓ f · ∈ B) _) fun b hb j hj => by
      rw [eval_multilinear]
      refine Eq.trans (congrArg _ (funext fun i => ?_)) (vanishes (⟨j, by omega⟩, ⟨_, (mem_filter.1 hb).2⟩))
      rw [eval_comp, eval_C_mul, eval_X, getD_foldedSymbol γ f b (by simp only; omega), ← pow_add]
      exact congrArg (fun k => (toPoly f).eval (γ ^ k)) (by simp only; omega)
  have degree : (equation f).natDegree ≤ s * (r * ℓ - 1) := by
    have low := Nat.le_sub_one_of_lt (natDegree_toPoly_lt length (Nat.mul_pos r_pos (by omega)))
    exact (natDegree_multilinear_le Q fun i => natDegree_comp_le.trans
      (Nat.mul_le_mul low ((natDegree_C_mul_le _ _).trans natDegree_X_le))).trans_eq (by simp)
  refine absurd ((Nat.mul_le_mul_right _ many).trans (roots.trans degree)) (not_le.2 ?_)
  calc s * (r * ℓ - 1) < s * (r * ℓ) :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.mul_pos r_pos (by omega)) one_pos) s_pos
    _ ≤ s * (r * (2 * (ℓ - s))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * s * r * (ℓ - s) := by ring

end TwoSource
