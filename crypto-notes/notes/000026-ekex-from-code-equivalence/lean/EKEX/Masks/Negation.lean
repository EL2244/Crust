import EKEX.Masks.Unmarking

/-! # Bob's mask hides his negation

First we let the shuffle move the four coordinates that Bob may negate. Now negate a coordinate before the shuffle. If we
undo this afterwards at the wrong place, two signs have changed, and doing so twice changes all four. Finally we fix the four
coordinates again. -/

noncomputable section
namespace EKEX.Masks
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {O : Observers} {T τ ε ρ : ℝ} {h j q : ℕ}
  {pair : Fin q × Bool ↪ I} {A : Finset I} {a b : I} {r : Code p I → Code p I → ℝ}

/-- The observer who first negates `S` in the second code. -/
def negating (S : Finset I) (r : Code p I → Code p I → ℝ) (U V : Code p I) : ℝ := r U (negateOn S V)

/-- The observer who first negates `a` in the first code and shuffles it. -/
def scrambling (A : Finset I) (a : I) (r : Code p I → Code p I → ℝ) (U V : Code p I) : ℝ :=
  (shuffle A).ex fun π => r ((negateOn {a} U).restrict π) V

theorem PairTest.negating (test : PairTest O T ρ pair r) (short : Fintype.card I ≤ 2 ^ 14) {S : Finset I}
    (apart : ∀ k, pair k ∉ S) : PairTest O (T + overhead) ρ pair (negating S r) where
  bias := bias_after test.bias (cheap_negating short S)
  range _ _ _ _ := test.range _ _ _ _
  reads _ _ _ _ left right := test.reads _ _ _ _ left (by rw [keptBy_negateOn apart, keptBy_negateOn apart, right])

theorem pair_notMem (marked : ∀ k, pair k ∈ A) (ha : a ∉ A) (k) : pair k ∉ ({a} : Finset I) :=
  fun m => ha (Finset.mem_singleton.1 m ▸ marked k)

theorem PairTest.scrambling (test : PairTest O T ρ pair r) (short : Fintype.card I ≤ 2 ^ 14) (marked : ∀ k, pair k ∈ A)
    (ha : a ∉ A) : PairTest O (T + overhead) ρ pair (scrambling A a r) where
  bias := bias_after test.bias (cheap_scrambling short A {a})
  range _ _ _ _ := ex_sub_ex_le fun _ _ => test.range _ _ _ _
  reads _ _ _ _ left right := Law.ex_congr_support _ fun π hπ => by
    have fix (k) := fixes_of_mem hπ _ (marked k)
    refine test.reads _ _ _ _ ?_ right
    simp only [keptBy_restrict fix, keptBy_negateOn (pair_notMem marked ha), left]

/-- On a copy permuted by `σ`, the negation of `a` shows up at the place where `a` has gone. -/
theorem ex_scrambling {σ : Equiv.Perm I} (fix : ∀ i ∈ A, σ i = i) :
    ((randomCode p I h).ex fun U => scrambling A a r U (U.restrict σ)) = onCopies h A (negating {σ⁻¹ a} r) := by
  simp only [scrambling, onCopies, negating]
  rw [Law.ex_comm, ← ex_shuffle_inv_mul fix fun π => (randomCode p I h).ex fun U => r U (negateOn {σ⁻¹ a} (U.restrict π))]
  refine Law.ex_congr _ fun π => ?_
  rw [← ex_randomCode_restrict π fun U => r U (negateOn {σ⁻¹ a} (U.restrict ⇑(π⁻¹ * σ)))]
  refine Eq.trans ?_ (ex_randomCode_negateOn {a} _)
  refine Law.ex_congr _ fun U => ?_
  rw [restrict_mul, mul_inv_cancel_left, restrict_negateOn (π := σ), negateOn_negateOn]

section
variable (short : Fintype.card I ≤ 2 ^ 14) (test : PairTest O T ρ pair r) (few : A.card ≤ j) (marked : ∀ k, pair k ∈ A)
include short test few marked

/-- Negating a given coordinate is like negating a random one. -/
theorem one_sign (hard : O.Unmatchable p (T + overhead + overhead) (Fintype.card I) h j q τ ε) (ha : a ∉ A) :
    |onCopies h A (negating {a} r) - (shuffle A).ex fun σ => onCopies h A (negating {σ⁻¹ a} r)| ≤ τ * ρ + ε := by
  have fixed : onCopies h (insert a A) (scrambling A a r) = onCopies h A (negating {a} r) := by
    refine (Law.ex_congr_support _ fun σ hσ => ?_).trans (Law.ex_const (shuffle (insert a A)) _)
    rw [ex_scrambling fun i hi => fixes_of_mem hσ i (Finset.mem_insert_of_mem hi),
      inv_fixes (fixes_of_mem hσ) a (Finset.mem_insert_self _ _)]
  have moved : onCopies h A (scrambling A a r) = (shuffle A).ex fun σ => onCopies h A (negating {σ⁻¹ a} r) :=
    Law.ex_congr_support _ fun σ hσ => ex_scrambling (fixes_of_mem hσ)
  rw [← fixed, ← moved]
  exact unmark hard short (test.scrambling short marked ha) few marked ha

/-- So two signs can be changed unnoticed. -/
theorem two_signs (hard : O.Unmatchable p (T + overhead + overhead + overhead) (Fintype.card I) h j q τ ε)
    (ha : a ∉ A) (hb : b ∉ A) (ne : a ≠ b) : |onCopies h A r - onCopies h A (negating {a, b} r)| ≤ 2 * (τ * ρ + ε) := by
  have test' := test.negating short (pair_notMem marked ha)
  have first := one_sign short test' few marked hard ha
  have second := one_sign short test' few marked hard hb
  have same : ((shuffle A).ex fun σ => onCopies h A (negating {σ⁻¹ b} (negating {a} r))) =
      (shuffle A).ex fun σ => onCopies h A (negating {σ⁻¹ a} (negating {a} r)) := by
    rw [← ex_shuffle_left (swap_fixes ha hb)]
    simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  rw [show negating {a} (negating {a} r) = r by funext U V; simp only [negating, negateOn_negateOn]] at first
  rw [same, show negating {b} (negating {a} r) = negating {a, b} r by
    funext U V; simp only [negating]; rw [negateOn_insert (by simpa using ne)]] at second
  rw [abs_le] at first second ⊢
  constructor <;> linarith [first.1, first.2, second.1, second.2]

/-- And so can four. -/
theorem four_signs (hard : O.Unmatchable p (T + overhead + overhead + overhead + overhead) (Fintype.card I) h j q τ ε)
    {S : Finset I} (apart : Disjoint S A) (four : S.card = 4) :
    |onCopies h A r - onCopies h A (negating S r)| ≤ 4 * (τ * ρ + ε) := by
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_four.1 four
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at apart
  obtain ⟨na, nb, nc, nd⟩ := apart
  have first := two_signs short (test.mono (le_add_of_nonneg_right overhead_nonneg)) few marked hard na nb ab
  have second := two_signs short (test.negating (S := {a, b}) short fun k => by
    rw [Finset.mem_insert, not_or, ← Finset.mem_singleton]; exact ⟨pair_notMem marked na k, pair_notMem marked nb k⟩)
    few marked hard nc nd cd
  rw [show negating {c, d} (negating {a, b} r) = negating {a, b, c, d} r by
    funext U V
    simp only [negating]
    rw [negateOn_insert (show a ∉ ({b, c, d} : Finset I) by simp [ab, ac, ad]), negateOn_insert (show b ∉ ({c, d} : Finset I) by simp [bc, bd]),
      negateOn_insert (show a ∉ ({b} : Finset I) by simpa using ab)]] at second
  rw [abs_le] at first second ⊢
  constructor <;> linarith [first.1, first.2, second.1, second.2]

end

/-- **Bob's mask**, from distinguishers with `m`, …, `m + 3` marked coordinates. -/
theorem hidesNegation {N m : ℕ} {τ ε : ℕ → ℝ} (short : N ≤ 2 ^ 14)
    (hard : ∀ i < 4, O.Unmatchable p (T + 5 * overhead) N h (m + i) q (τ i) (ε i)) :
    O.HidesNegation p T (2 * ∑ i ∈ Finset.range 4, τ i + 4 * τ 0) (2 * ∑ i ∈ Finset.range 4, ε i + 4 * ε 0) N h (m + 4) q := by
  rintro I _ A S pair rfl hA sub four marked φ ρ bias range
  rw [show T + 5 * overhead = T + overhead + overhead + overhead + overhead + overhead by ring] at hard
  have test : PairTest O (T + overhead) ρ pair fun U V : Code p I => φ (keptBy pair U, keptBy pair V) :=
    ⟨bias_after bias (cheap_keeping short pair), fun _ _ _ _ => range _ _, fun _ _ _ _ left right => by rw [left, right]⟩
  have card : (A \ S).card = m := by have := Finset.card_sdiff_add_card_eq_card sub; omega
  have positive := overhead_nonneg
  have hard' := hard
  rw [← card, ← four] at hard'
  have before := unmark_all short (test.mono (by linarith)) marked S Finset.disjoint_sdiff hard'
  have signs := four_signs short test card.le marked (hard 0 (by omega)) Finset.disjoint_sdiff four
  have after := unmark_all short ((test.negating short fun k => (Finset.mem_sdiff.1 (marked k)).2).mono (by linarith))
    marked S Finset.disjoint_sdiff hard'
  rw [Finset.union_sdiff_of_subset sub, four] at before after
  simp only [Law.ex_bind, Law.ex_map]
  rw [Law.ex_comm, Law.ex_comm (randomCode p I h)]
  simp only [onCopies, negating] at before signs after
  rw [abs_le] at before signs after ⊢
  constructor <;> linarith [before.1, before.2, signs.1, signs.2, after.1, after.2]

end EKEX.Masks
