import SumsOfProducts.Statements
import SumsOfProducts.Products
import SumsOfProducts.Knowledge

/-! # A protocol for numbers on foreheads gives a sum of disjoint products (Section 1) -/

namespace SumsOfProducts

/-- Each announcement doubles the number of products, and the speaker's factor checks it. -/
theorem Protocol.exists_products {X : Type} {T : ℕ} {B : Fin T → Set X} (π : Protocol fun i => ↥(B i)ᶜ → 𝔽₂) :
    ∃ (J : Type) (_ : Fintype J) (g : J → BoolFun X), Fintype.card J ≤ 2 ^ π.cost ∧ (∀ j, g j ∈ products B) ∧
      (∀ x, π.run (fun i => foreheadView (B i) x) = ∑ j, g j x) ∧ ∀ x j j', g j x = 1 → g j' x = 1 → j = j' := by
  induction π with
  | answer b =>
    obtain rfl | rfl := bit_cases b
    · exact ⟨Fin 0, inferInstance, 0, by simp, by simp, by simp [run], by simp⟩
    · exact ⟨Unit, inferInstance, 1, le_rfl, fun _ => one_mem_products, by simp [run], by simp⟩
  | announce a bit next ih =>
    choose J _ g few areProducts sum disjoint using ih
    let heard (b : 𝔽₂) : BoolFun X := fun x => if bit (foreheadView (B a) x) = b then 1 else 0
    have checks (b) : heard b ∈ products B := mem_products_of_ignores (i := a) fun x y same => by
      simp only [heard, show foreheadView (B a) x = foreheadView (B a) y from Set.dependsOn_domRestrict _ same]
    have passes {b j x} (h : (heard b * g b j) x = 1) : bit (foreheadView (B a) x) = b ∧ g b j x = 1 := by
      by_cases said : bit (foreheadView (B a) x) = b <;> simpa [heard, said] using h
    refine ⟨Σ b, J b, inferInstance, fun j => heard j.1 * g j.1 j.2, ?_,
      fun j => mul_mem_products (checks _) (areProducts _ _), fun x => ?_, ?_⟩
    · rw [Fintype.card_sigma, cost, pow_succ']
      refine (Finset.sum_le_sum (g := fun _ => 2 ^ max (next 0).cost (next 1).cost) fun b _ => ?_).trans (by simp)
      exact (few b).trans (Nat.pow_le_pow_right two_pos (by obtain rfl | rfl := bit_cases b <;> omega))
    · rw [Fintype.sum_sigma, run, sum]
      simp only [Pi.mul_apply, ← Finset.mul_sum]
      simp [heard]
    · rintro x ⟨b, j⟩ ⟨b', j'⟩ h h'
      obtain rfl : b = b' := (passes h).1.symm.trans (passes h').1
      rw [disjoint b x j j' (passes h).2 (passes h').2]

theorem protocols_give_sums : ProtocolsGiveSums := by
  rintro X T B Λ f ⟨π, cost, correct⟩
  obtain ⟨J, _, g, few, areProducts, sum, disjoint⟩ := π.exists_products
  choose h ignores product using areProducts
  have value (j x) : ∏ i, h j i x = g j x := by rw [← product, Finset.prod_apply]
  let number := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => h (number j), ?_, fun j => ignores _, fun x => ?_, fun x j j' => ?_⟩
  · exact (Nat.cast_le.2 few).trans (by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two cost)
  · simp only [value]
    rw [← correct, sum, number.sum_comp fun j => g j x]
  · simpa only [value, number.injective.eq_iff] using disjoint x (number j) (number j')

end SumsOfProducts
