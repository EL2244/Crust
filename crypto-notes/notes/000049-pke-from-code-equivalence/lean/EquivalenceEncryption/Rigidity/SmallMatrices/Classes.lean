import EquivalenceEncryption.Rigidity.Modules.Invariants

/-! # There are few conjugacy classes with a given `r` (Lemma 10.5)

Let `π` be the minimal polynomial of the eigenvalue with the largest eigenspace. A class is given by `π` and the elementary
divisors of the image of `π(A)`. These form a list of monic polynomials whose degrees add up to at most `r + 1`. (The paper lists
invariant factors, and gets half of our bound.) -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Finset
open scoped Classical
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- A list of monic polynomials of positive degrees that add up to at most `m`. -/
structure IsShortList (m : ℕ) (l : List F[X]) : Prop where
  monic : ∀ f ∈ l, f.Monic ∧ f.natDegree ≠ 0
  degree : (l.map natDegree).sum ≤ m

/-- There are at most `(2 p) ^ m` such lists. Each degree adds a coefficient, which starts a new polynomial or extends the last. -/
theorem exists_finset_shortLists (F : Type) [Field F] [Fintype F] (m : ℕ) :
    ∃ L : Finset (List F[X]), #L ≤ (2 * Fintype.card F) ^ m ∧ ∀ l, IsShortList m l → l ∈ L := by
  induction m with
  | zero =>
    refine ⟨{[]}, by simp, ?_⟩
    rintro (_ | ⟨f, l⟩) ⟨monic, degree⟩
    · simp
    · rw [List.map_cons, List.sum_cons] at degree
      exact absurd (by omega) (monic f List.mem_cons_self).2
  | succ m ih =>
    obtain ⟨L, card, all⟩ := ih
    let grow : Bool × F × List F[X] → List F[X] := fun (new, c, l) => if new then (X + C c) :: l else l.modifyHead (X * · + C c)
    refine ⟨(univ ×ˢ univ ×ˢ L).image grow, card_image_le.trans ?_, ?_⟩
    · simpa [pow_succ', mul_assoc] using Nat.mul_le_mul_left (Fintype.card F) card
    suffices ∀ l, IsShortList (m + 1) l → ∃ new c l', IsShortList m l' ∧ grow (new, c, l') = l from fun l short =>
      let ⟨new, c, l', short', same⟩ := this l short
      mem_image.2 ⟨(new, c, l'), by simpa using all l' short', same⟩
    rintro (_ | ⟨f, l⟩) ⟨monic, degree⟩
    · exact ⟨false, 0, [], ⟨by simp, by simp⟩, rfl⟩
    rw [List.forall_mem_cons] at monic
    rw [List.map_cons, List.sum_cons] at degree
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero monic.1.2
    obtain ⟨g, c, hg, lower, horner⟩ := exists_horner monic.1.1 hk
    by_cases constant : g.natDegree = 0
    · exact ⟨true, c, l, ⟨monic.2, by omega⟩, by simp [grow, horner, eq_one_of_monic_natDegree_zero hg constant]⟩
    · refine ⟨false, c, g :: l, ⟨List.forall_mem_cons.2 ⟨⟨hg, constant⟩, monic.2⟩, ?_⟩, by simp [grow, horner]⟩
      rw [List.map_cons, List.sum_cons]
      omega

/-- The Weyr characteristic that a list describes, if the eigenspaces for its first polynomial have the dimension `largest`. -/
def weyrOfList (largest : ℕ) : List F[X] → Index F → ℕ
  | [], _ => 0
  | π :: divisors, (ρ, j, i) =>
    if MonicIrreducible ρ ∧ i < ρ.natDegree then
      if ρ = π ∧ j = 0 then largest
      else (divisors.map fun f => if ρ ^ (if ρ = π then j else j + 1) ∣ f then 1 else 0).sum
    else 0

/-- Every class has such a description. -/
theorem exists_shortList (A : V →ₗ[F] V) (pos : 0 < finrank F V) :
    ∃ l, IsShortList (minRank (weyr A) + 1) l ∧ weyrOfList (finrank F V - minRank (weyr A)) l = weyr A := by
  obtain ⟨D⟩ := nonempty_decomposition A
  obtain ⟨π, hπ, largest⟩ := exists_largest_eigenspace A
  let exponent (i : D.Summand) : ℕ := D.exponent i - if D.prime i = π then 1 else 0
  refine ⟨π :: (univ.filter (exponent · ≠ 0)).toList.map fun i => D.prime i ^ exponent i, ⟨?_, ?_⟩, funext fun ⟨ρ, j, k⟩ => ?_⟩
  · refine List.forall_mem_cons.2 ⟨⟨hπ.monic, hπ.natDegree_pos.ne'⟩, List.forall_mem_map.2 fun i hi => ?_⟩
    rw [natDegree_pow]
    exact ⟨(D.irreducible i).monic.pow _, mul_ne_zero (mem_filter.1 (mem_toList.1 hi)).2 (D.irreducible i).natDegree_pos.ne'⟩
  · -- The degrees add up to `deg π + n - (n - r) deg π`.
    have rank : ∑ i ∈ univ.filter (exponent · ≠ 0), (D.prime i ^ exponent i).natDegree ≤
        finrank F (LinearMap.range (aeval A π)) := by
      rw [← pow_one π, D.rank_eq hπ]
      simp only [natDegree_pow]
      exact sum_le_sum_of_subset (subset_univ _)
    obtain ⟨m, hm⟩ : ∃ m, weyr A (π, 0, 0) = m + 1 := Nat.exists_eq_add_one_of_ne_zero (by have := minRank_lt A pos; omega)
    have kernel := weyr_first_mul_natDegree A hπ
    rw [hm] at kernel largest
    simp only [List.map_cons, List.sum_cons, List.map_map, sum_map_toList, Function.comp_def]
    linarith [rank_add_nullity A π, Nat.le_mul_of_pos_right m hπ.natDegree_pos]
  · rw [weyrOfList]
    by_cases valid : MonicIrreducible ρ ∧ k < ρ.natDegree
    swap
    · exact (ite_eq_right valid).trans (ite_eq_right valid).symm
    rw [ite_eq_left valid]
    by_cases first : ρ = π ∧ j = 0
    · rw [ite_eq_left first, ← largest, Nat.add_sub_cancel]
      obtain ⟨rfl, rfl⟩ := first
      simp only [D.weyr_eq, mem_block, valid.2, hπ.natDegree_pos]
    have positive : (if ρ = π then j else j + 1) ≠ 0 := by grind
    rw [ite_eq_right first, List.map_map, sum_map_toList, sum_filter, D.weyr_eq]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_def, mem_block, valid.1.pow_dvd_pow_iff (D.irreducible i) positive, valid.2, exponent]
    grind

/-- **Lemma 10.5.** At most `(2 p) ^ (r + 1)` conjugacy classes have a given value of `r`. -/
theorem card_classes_le (pos : 0 < finrank F V) (r : ℕ) (T : Finset (Index F →₀ ℕ))
    (hT : ∀ μ ∈ T, (∃ A : V →ₗ[F] V, weyr A = μ) ∧ minRank μ = r) : #T ≤ (2 * Fintype.card F) ^ (r + 1) := by
  obtain ⟨L, card, all⟩ := exists_finset_shortLists F (r + 1)
  have described : T.image DFunLike.coe ⊆ L.image (weyrOfList (finrank F V - r)) := image_subset_iff.2 fun μ hμ => by
    obtain ⟨⟨A, rfl⟩, rfl⟩ := hT μ hμ
    obtain ⟨l, short, same⟩ := exists_shortList A pos
    exact mem_image.2 ⟨l, all l short, same⟩
  exact (card_image_of_injective T DFunLike.coe_injective).ge.trans ((card_le_card described).trans (card_image_le.trans card))

end EquivalenceEncryption.Rigidity
