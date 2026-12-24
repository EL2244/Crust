import TwoWeak.Circuits.Ciphers
import TwoWeak.Circuits.UnitaryAccess
import TwoWeak.Product.Scores
import TwoWeak.Statements.Concrete
import TwoWeak.Unitaries.Concentration

/-! # The product theorem, in each of the three groups -/

noncomputable section
namespace TwoWeak

theorem productBound {Name G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] {A : Access Name G} (lawful : A.IsLawful)
    (wiring : A.AllowsWiring) : ProductBound (10 ^ 8) A List.prod := by
  rw [← overhead_sq]
  intro s Q m c k μ ε p _ _ some size runs circuits secure test
  have bound := test.advantage_product_le (δ := 0) (s' := overhead * (s + Q * m * c)) (ε := ε) lawful wiring some runs
    (by linarith [Nat.le_mul_of_pos_left s overhead_pos]) (fun j lt => (circuits j lt).isWord size)
    fun j lt p test => secure j lt p (test.mono (by linarith) (by linarith))
  simpa only [abs_zero, mul_zero, add_zero] using bound

/-- **Theorem 8.6.** -/
theorem product_theorem : ProductTheorem :=
  ⟨fun n ℓ => productBound (G := FunctionGroup n ℓ) (isLawful_functionGroupAccess n ℓ) (allowsWiring_functionGroupAccess n ℓ),
    fun sides n => productBound (isLawful_permutationAccess sides n) (allowsWiring_permutationAccess sides n),
    fun S n => productBound (isLawful_unitaryAccess S n) (allowsWiring_unitaryAccess S n)⟩

/-- The sum in Theorem 8.6 is a geometric series. -/
theorem concrete_product_of_unitaries : ConcreteProductOfUnitaries := by
  intro S n s Q m c k μ ε p large hs hQ hm hc hk nonneg lt_one A circuits secure test
  have bound := product_theorem.2.2 S n s Q m c k μ (fun _ => ε) p hs hQ hm hc hk circuits secure test
  have concentrated := concentration_for_unitaries S n s Q p large test
  have series : ∑ j ∈ Finset.range (m - 1), ε ^ j ≤ 1 / (1 - ε) := by
    rw [le_div_iff₀' (sub_pos.2 lt_one), mul_neg_geom_sum]
    exact sub_le_self 1 (pow_nonneg nonneg _)
  simp only [Finset.prod_const, Finset.card_range] at bound
  refine bound.trans (add_le_add le_rfl ((mul_comm ..).trans_le ?_))
  exact (mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ => pow_nonneg nonneg _)).trans
    (mul_le_mul_of_nonneg_right series (by positivity))

end TwoWeak
