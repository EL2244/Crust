import AndGates.Average
import AndGates.Checks
import AndGates.Monomial
import AndGates.NonMalleable

/-!
# Examples for the definitions

Objects that meet the definitions, and objects that fail them.
-/

namespace AndGates.Examples

open Complexity Module
open scoped fwdDiff

variable {n : ℕ}

/-- The product of two bits. -/
def product (x : Vec 2) : 𝔽₂ := x 0 * x 1

theorem MC_product : MC product = 1 := by
  have := product_of_all_bits 2
  simp only [Fin.prod_univ_two] at this
  exact this

/-- A family of hard functions is not explicit. -/
theorem exists_not_explicit : ∃ f, ¬Explicit f := by
  classical
  let f (n : ℕ) : Vec n → 𝔽₂ := if h : ∃ f : Vec n → 𝔽₂, 2 ^ (n / 2 - 1) < MC f then h.choose else 0
  refine ⟨f, fun h => ?_⟩
  obtain ⟨c, cheap⟩ := explicit_is_cheap f h
  have large : ∀ᶠ j : ℕ in Filter.atTop, (2 * j + 3) ^ c + c ≤ 2 ^ j := by growth
  obtain ⟨n, hard, large⟩ := (hard_functions_exist.and (tendsto_half.eventually large)).exists
  have : 2 ^ (n / 2 - 1) < MC (f n) := by simpa only [f, dite_eq_left hard] using hard.choose_spec
  have : n ^ c ≤ (2 * (n / 2 - 1) + 3) ^ c := Nat.pow_le_pow_left (by omega) c
  have := cheap n
  omega

/-! ## Dispersers -/

/-- The product is a disperser for dimension 2, and it meets the bound `⌈3n/2⌉ - k = 1` of Theorem 1.2 exactly. -/
theorem product_disperser : IsDirectionalDisperser 2 product := by
  refine .of_not_constant fun d hd x U dim constant => ?_
  obtain rfl : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using dim)
  exact (by decide : ∀ d x : Vec 2, d ≠ 0 → ¬∀ u, product (x + u + d) - product (x + u) = product (x + d) - product x)
    d x hd fun u => constant u trivial

/-- It is not a disperser for dimension 1. -/
theorem product_not_disperser : ¬IsDirectionalDisperser 1 product := fun h => by
  have := h.gates (by decide)
  rw [MC_product] at this
  omega

/-- On 31 bits, `Tr(α x ^ 31)` is a disperser for dimension 15, where Theorem 1.2 gives more than `n` gates. -/
theorem monomial_disperser (L : BinaryField 31) {α : L} (hα : α ≠ 0) : IsDirectionalDisperser 15 (L.traceMonomial α 31) :=
  (Monomial.formsNonzero_four (k := 14) (by decide) (by decide) (by decide)).disperser (by decide) hα

/-! ## Extractors -/

/-- A function with a constant derivative is not an extractor with error below 1/2, for any dimension up to `n`. -/
theorem not_extractor {f : Vec n → 𝔽₂} {d : Vec n} {b : 𝔽₂} (hd : d ≠ 0) (constant : ∀ x, Δ_[d] f x = b) {k ε : ℝ}
    (hk : k ≤ n) (hε : ε < 1 / 2) : ¬IsNonMalleableExtractor k ε f := fun h => by
  have : Nonempty (⊤ : AffineSubspace 𝔽₂ (Vec n)) := ⟨0, trivial⟩
  have := (h.isDirectionalDisperser hε hk).finrank_lt (F := ⊤) hd fun x _ => constant x
  rw [AffineSubspace.direction_top, finrank_top, finrank_fin_fun] at this
  omega

/-- With error 1/2 every function is an extractor, so `LiZhong` has to ask for less. -/
theorem extractor_half (k : ℝ) (f : Vec n → 𝔽₂) : IsNonMalleableExtractor k (1 / 2) f := by
  classical
  intro F _ _ T _ E
  rw [Law.pr_eq, Law.pr_eq, Law.ex_prod, Law.ex_comm]
  simp only [law, Law.ex_map]
  refine Law.abs_ex_sub_le_const _ fun x => ?_
  rw [ex_unif_F2]
  obtain h | h := F2.eq_zero_or_one (f x) <;> rw [h] <;> split_ifs <;> norm_num [abs_le]

/-! ## Monomials -/

/-- The two examples of Section 3 are cases of Theorem 3.3. -/
theorem largeEnough_examples : LargeEnough 31 4 14 ∧ LargeEnough 1009 11 201 := by
  refine ⟨⟨by decide, .inr (.inl (by decide))⟩, by decide, .inr (.inr ⟨by norm_num, by decide, by norm_num, ?_⟩)⟩
  rw [← le_div_iff₀' two_pos, Real.sqrt_le_left (by positivity)]
  norm_num

/-- The power `x ^ 1` needs no gates. -/
theorem not_powerNeeds_one (pos : 0 < n) {A : ℝ} (hA : 0 < A) : ¬PowerNeeds n 1 A := fun h => by
  obtain ⟨L⟩ := fields_exist n pos
  have free : (MC fun x => L.power 1 x ⟨0, pos⟩) = 0 :=
    (free_iff_affine n _).2 ⟨Pi.single ⟨0, pos⟩ 1, 0, fun x => by simp [BinaryField.power]⟩
  have := h.bit L ⟨0, pos⟩
  rw [free, Nat.cast_zero] at this
  linarith

/-! ## Correlation -/

/-- A function has correlation 1 with itself and with its negation. -/
theorem correlation_self (f : Vec n → 𝔽₂) (c : 𝔽₂) : correlation f (f · + c) = 1 := by
  simp [correlation, ← add_assoc, CharTwo.add_self_eq_zero]

/-- The product of two bits is 0 on three inputs out of four. -/
theorem correlation_product : correlation product 0 = 1 / 2 := by
  rw [correlation, ← ex_unif_equiv (finTwoArrowEquiv 𝔽₂).symm, ex_unif_pair]
  simp [ex_unif_F2, product]

/-- The choices in Construction 5.2 can be made for the parameters of Remark 5.4. -/
theorem construction_example : Nonempty (Construction (2 ^ 20 - 2 * 1340) 1340 1276 114) :=
  constructions_exist _ _ _ _ _ _ _ _ correlation_example.1

end AndGates.Examples
