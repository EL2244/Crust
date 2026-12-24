import TowerOpeningStatements
/-! The count behind a fold (`johnson_count` with `fold_fit_card`, from folded-tower-openings), restated like
`plain_power_bound` so that it can be read with Mathlib definitions only: how many y make u₀ + y·u₁ agree with a polynomial of degree below k on a or more points on which u₀ and u₁ do not both agree with such polynomials. -/
open Polynomial Finset PolyMultLevels FoldTowerTests
open scoped Classical
namespace TowerLevels
theorem plain_pair_agreement_count {F : Type} [Field F] [Fintype F] (Dom : Finset F) {k a ω d₁ d₂ : ℕ} (h2 : 2 ≤ k)
    (hn : k < #Dom) (hk : k ≤ a) (ha : a ≤ #Dom) (h : 1 ≤ ω ∧ 1 ≤ d₁ ∧ d₁ ≤ d₂ ∧ ω ≤ d₂ + 1 ∧
      (k - 1) * d₁ < ω * a ∧ #Dom * ∑ i ∈ range ω, (ω - i) * (d₂ + 1 - i) <
        ∑ i ∈ range (d₁ + 1), (ω * a - (k - 1) * i) * (d₂ + 1 - i)) (u₀ u₁ : F → F) :
    #{y : F | ∃ g : F[X], g.degree < k ∧ ∃ S ⊆ Dom, a ≤ #S ∧ (∀ x ∈ S, g.eval x = u₀ x + y * u₁ x) ∧
        ¬ ∃ p₀ p₁ : F[X], p₀.degree < k ∧ p₁.degree < k ∧ ∀ x ∈ S, p₀.eval x = u₀ x ∧ p₁.eval x = u₁ x}
      ≤ 2 * d₁ * d₂ + d₁ * (1 + 4 * (k - 1) * d₂) * (#Dom - (k - 1)) / (a - (k - 1)) +
        d₁ * (1 + (#Dom - a)) := by
  obtain ⟨idx, hi, -⟩ := TowerResults.cells_standard (F := F) (Nat.lt_two_pow_self (n := k)).le
  have hb := isBasis_graded (K := F) (Xb := fun j => X ^ j) (fun j => degree_X_pow j) k
  let c : Code F F := ⟨Dom, k, k, fun I => X ^ (I : ℕ), hb.2, hb.1, cellsOf idx, hi, false, h2, hn⟩
  let U : c.Oracle (0 + 1) := fun x b => if b 0 then u₁ x else u₀ x
  obtain ⟨L, E, l1, l2, l3⟩ := TowerResults.johnson_count c (τ := 0) h hk U ![] ![] ![]
  have dg : ∀ r : c.Row, (c.poly r).degree < k := fun r => deg_sum_lt _ fun I _ =>
    deg_mul_lt (natDegree_C _).le (by rw [degree_map]; exact hb.2 I) le_rfl
  refine (card_le_card (t := E ∪ L.biUnion fun l => {y | a ≤ #(c.fit (fold c.lag y l) (c.foldO y U)) ∧
    0 < #(c.fit (fold c.lag y l) (c.foldO y U) \ c.fit l U)}) fun y hy => ?_).trans
    ((card_union_le _ _).trans (add_le_add l2 ((card_biUnion_le_card_mul _ _ _ fun l _ =>
      TowerResults.fold_fit_card c ha l U).trans (Nat.mul_le_mul l1 (by simp [cc, c])))))
  obtain ⟨g, hg, S, hS, hc, he, no⟩ := (mem_filter.1 hy).2
  by_cases hE : y ∈ E
  · exact mem_union_left _ hE
  let G : Tab 0 c.Row := fun _ I => g.coeff I
  have eG : c.poly (G ![]) = g := by
    simp only [Code.poly, G, c, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]
    exact (sum_fin (fun i x => monomial i x) (by simp) hg).trans (sum_monomial_eq g)
  have sub : S.subtype (· ∈ Dom) ⊆ c.fit G (c.foldO y U) := fun x hx => mem_filter.2 ⟨mem_univ _,
    funext fun b => by
      rw [Code.col, Subsingleton.elim b ![], eG]
      simpa [ev, Code.foldO, FoldTowerTests.fold, FoldTowerTests.slope, lo, FoldTowerTests.hi, U, c] using he x (mem_subtype.1 hx)⟩
  have big : a ≤ #(c.fit G (c.foldO y U)) :=
    le_trans (by rw [card_subtype, filter_true_of_mem hS]; exact hc) (card_le_card sub)
  obtain ⟨l, hl, e⟩ := l3 y hE G ⟨big, fun p => p.elim0⟩
  refine mem_union_right _ (mem_biUnion.2 ⟨l, hl, mem_filter.2 ⟨mem_univ _, e ▸ big, ?_⟩⟩)
  rw [← e, card_pos, sdiff_nonempty]
  refine fun q => no ⟨c.poly (l ![false]), c.poly (l ![true]), dg _, dg _, fun x hx => ?_⟩
  have := (mem_filter.1 (q (sub (mem_subtype.2 (show (⟨x, hS hx⟩ : Dom).1 ∈ S from hx))))).2
  exact ⟨by simpa [Code.col, ev, U] using congrFun this ![false],
    by simpa [Code.col, ev, U] using congrFun this ![true]⟩
end TowerLevels
