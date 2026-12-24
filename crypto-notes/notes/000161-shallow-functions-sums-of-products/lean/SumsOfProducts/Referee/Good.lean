import SumsOfProducts.Referee.Exposing
import SumsOfProducts.Referee.Sections
import SumsOfProducts.Referee.Determinant

/-!
# Good functions, and Step 1 of Lemma 7.3

The strings `x` and `y` are now read as polynomials, so the functions on `Ω` have polynomials as values. Such a function
is `d`-good if the referee knows its product with any `d` bits of `y`, up to an error of degree `d` in `y`. The
functions of interest are linear in `y`, so this is one less than the trivial bound.
-/

noncomputable section

namespace SumsOfProducts.Referee

open Set Submodule

variable {Ω J : Type} {q : ℕ}

variable (q) in
/-- The functions with polynomials as values whose coefficients all lie in `V`. -/
def coeffsIn (V : Space Ω) : Submodule 𝔽₂ (Ω → Poly q) := span 𝔽₂ {μ | ∃ g ∈ V, ∃ r : Poly q, (fun ω => g ω • r) = μ}

section

variable {V V' W : Space Ω} {g : Ω → 𝔽₂} {μ : Ω → Poly q}

theorem smul_const_mem_coeffsIn (hg : g ∈ V) (r : Poly q) : (fun ω => g ω • r) ∈ coeffsIn q V :=
  subset_span ⟨g, hg, r, rfl⟩

theorem sum_smul_mem_coeffsIn {ι : Type} [Fintype ι] {g : ι → Ω → 𝔽₂} (hg : ∀ i, g i ∈ V) (r : ι → Poly q) :
    (fun ω => ∑ i, g i ω • r i) ∈ coeffsIn q V := by
  rw [← Finset.sum_fn]
  exact Submodule.sum_mem _ fun i _ => smul_const_mem_coeffsIn (hg i) (r i)

theorem coeffsIn_mono (h : V ≤ V') : coeffsIn q V ≤ coeffsIn q V' := span_mono fun _ ⟨g, hg, rest⟩ => ⟨g, h hg, rest⟩

theorem coeffsIn_sup_le : coeffsIn q (V ⊔ V') ≤ coeffsIn q V ⊔ coeffsIn q V' := span_le.2 <| by
  rintro _ ⟨_, mem, r, rfl⟩
  obtain ⟨f, hf, g, hg, rfl⟩ := mem_sup.1 mem
  simp only [Pi.add_apply, add_smul]
  exact add_mem_sup (smul_const_mem_coeffsIn hf r) (smul_const_mem_coeffsIn hg r)

theorem coeffsIn_mul_le (h : V * V' ≤ W) : coeffsIn q V * coeffsIn q V' ≤ coeffsIn q W := span_mul_span_le.2 <| by
  rintro _ ⟨f, hf, r, rfl⟩ _ ⟨g, hg, r', rfl⟩
  exact subset_span ⟨f * g, h (mul_mem_mul hf hg), r * r', funext fun ω => (smul_mul_smul_comm ..).symm⟩

theorem coeffsIn_pow_le (n : ℕ) : coeffsIn q V ^ n ≤ coeffsIn q (V ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Submodule.one_le.2 (subset_span ⟨1, one_mem_one, 1, funext fun _ => one_smul _ _⟩)
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih le_rfl).trans (coeffsIn_mul_le (pow_succ V n).ge)

theorem smul_mem_coeffsIn (hg : g ∈ V) (hμ : μ ∈ coeffsIn q V') (h : V * V' ≤ W) :
    (fun ω => g ω • μ ω) ∈ coeffsIn q W := by
  convert coeffsIn_mul_le h (mul_mem_mul (smul_const_mem_coeffsIn hg 1) hμ) using 1
  exact funext fun ω => (smul_one_mul _ _).symm

/-- A fixed linear map acts on the polynomials and leaves the coefficients' dependence on `Ω` alone. -/
theorem comp_mem_of_mem_coeffsIn {M : Type} [AddCommGroup M] [Module 𝔽₂ M] (φ : Poly q →ₗ[𝔽₂] M)
    {U : Submodule 𝔽₂ (Ω → M)} (hμ : μ ∈ coeffsIn q V) (h : ∀ g ∈ V, ∀ r : M, (fun ω => g ω • r) ∈ U) :
    (fun ω => φ (μ ω)) ∈ U := by
  refine (span_le (p := U.comap (φ.compLeft Ω))).2 ?_ hμ
  rintro _ ⟨g, hg, r, rfl⟩
  show (fun ω => φ (g ω • r)) ∈ U
  simpa only [map_smul] using h g hg (φ r)

theorem map_mem_coeffsIn (φ : Poly q →ₗ[𝔽₂] Poly q) (hμ : μ ∈ coeffsIn q V) : (fun ω => φ (μ ω)) ∈ coeffsIn q V :=
  comp_mem_of_mem_coeffsIn φ hμ fun _ => smul_const_mem_coeffsIn

end

namespace Scene

variable (s : Scene Ω J)

/-- The linear forms in `y`. -/
def linear : Space Ω := span 𝔽₂ (range s.y)

variable (q) in
/-- The `d`-good functions. -/
def good (d : ℕ) : Submodule 𝔽₂ (Ω → Poly q) where
  carrier := {μ | ∀ m ∈ s.linear ^ d, (fun ω => m ω • μ ω) ∈ coeffsIn q (s.visible ⊔ s.low d)}
  zero_mem' _ _ := by simp only [Pi.zero_apply, smul_zero]; exact Submodule.zero_mem _
  add_mem' hμ hν m hm := by simp only [Pi.add_apply, smul_add]; exact Submodule.add_mem _ (hμ m hm) (hν m hm)
  smul_mem' c _ hμ m hm := by
    simp only [Pi.smul_apply, smul_comm (m _) c]
    exact Submodule.smul_mem _ c (hμ m hm)

variable {s} {d d' : ℕ} {μ : Ω → Poly q}

theorem linear_pow_le : s.linear ^ d ≤ polys d (range s.y) := pow_le_pow_left' (span_mono (subset_insert _ _)) d

theorem map_mem_good (φ : Poly q →ₗ[𝔽₂] Poly q) (hμ : μ ∈ s.good q d) : (fun ω => φ (μ ω)) ∈ s.good q d :=
  fun m hm => by simpa only [map_smul] using map_mem_coeffsIn φ (hμ m hm)

theorem good_mono (h : d ≤ d') : s.good q d ≤ s.good q d' := fun μ hμ m hm => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm] at hm
  refine Submodule.mul_induction_on hm (fun a ha m hm => ?_) fun m m' hm hm' => ?_
  · simp only [Pi.mul_apply, mul_smul]
    exact smul_mem_coeffsIn (linear_pow_le ha) (hμ m hm) ((mul_comm _ _).trans_le sup_mul_polys_le)
  · simp only [Pi.add_apply, add_smul]
    exact Submodule.add_mem _ hm hm'

variable (s q) in
/-- Polynomials that are linear in `y` and have the bits of `y` among their coefficients. At first this is `y` itself,
read as a polynomial, and later its sections. -/
structure Carriers (N : ℕ) where
  /-- The polynomial that carries the bit `j`. -/
  poly : J → Ω → Poly q
  /-- The exponents at which it does so. -/
  place : J → Fin q → Fin N
  linear : ∀ j, poly j ∈ coeffsIn q s.linear
  small : ∀ j ω, poly j ω ∈ box q N
  coeff_place : ∀ j ω, (poly j ω).coeff (exponents (place j)) = s.y j ω

/-- The determinant, with the row `a` multiplied by a product `m a` of `d` bits of `y`. -/
theorem pow_mul_mem {b n : ℕ} (size : n + 1 = 2 * 2 ^ b) {u : Fin (n + 1) → Ω → Poly q} {v : Fin n → Ω → Poly q}
    (linear : ∀ a, u a ∈ coeffsIn q s.linear) (good : ∀ a a', u a * v a' + (if a = a'.succ then μ else 0) ∈ s.good q d)
    {m : Fin (n + 1) → Ω → 𝔽₂} (hm : ∀ a, m a ∈ s.linear ^ d) :
    (fun ω => (∏ a, m a ω) • (μ ω ^ 2 ^ b * u 0 ω)) ∈ coeffsIn q (s.visible ⊔ s.low ((n + 1) * d + 1)) := by
  have both {e} {ν : Ω → Poly q} (h : ν ∈ coeffsIn q (s.linear ^ e)) :
      ν ∈ coeffsIn q s.visible ⊓ coeffsIn q (s.low e) :=
    ⟨coeffsIn_mono (linear_pow_le.trans polys_le_visible) h, coeffsIn_mono (linear_pow_le.trans polys_le_low) h⟩
  have key := pow_mul_mem_of_bordered size (c := fun a ω => m a ω • u a ω) (m := fun a ω => m a.succ ω • (1 : Poly q))
    (v := v) (μ := μ) (fun a => both (smul_mem_coeffsIn (hm a) (linear a) (pow_succ _ d).ge))
    (fun a => both (smul_const_mem_coeffsIn (hm a.succ) 1)) fun a a' => by
      convert coeffsIn_sup_le (good a a' _ (hm a)) using 1
      funext ω
      by_cases diagonal : a = a'.succ <;> simp [diagonal]
  have visible_pow : s.visible * s.visible ^ n ≤ s.visible :=
    mul_le_determined le_rfl (pow_le_of_prod_mem fun _ h => prod_mem_determined fun i _ => h i)
  have low_pow : s.low (d + 1) * s.low d ^ n ≤ s.low ((n + 1) * d + 1) :=
    (mul_le_mul' le_rfl (low_pow_le n)).trans (low_mul_le.trans (low_mono (le_of_eq (by ring))))
  convert sup_le
    ((mul_le_mul' le_rfl (coeffsIn_pow_le n)).trans (coeffsIn_mul_le (le_sup_of_le_left visible_pow)))
    ((mul_le_mul' le_rfl (coeffsIn_pow_le n)).trans (coeffsIn_mul_le (le_sup_of_le_right low_pow)))
    key using 1
  funext ω
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Algebra.smul_def, Fin.prod_univ_succ, _root_.map_mul,
    map_prod, mul_one]
  ring

/-- **Step 1.** Suppose that a matrix of rank one plus `μ` on the diagonal is good, and that it stays good when a row is
added for any carrier. Then `μ` is good, at a cost of the factor `2 N` in the degree. The carrier supplies one more bit
of `y`, and a Cartier operator takes the `N`-th root. -/
theorem good_of_rank_one {b n : ℕ} (size : n + 1 = 2 * 2 ^ b) (Y : s.Carriers q (2 ^ b)) {u v : Fin n → Ω → Poly q}
    (linear : ∀ a, u a ∈ coeffsIn q s.linear) (matrix : ∀ a a', u a * v a' + (if a = a' then μ else 0) ∈ s.good q d)
    (row : ∀ j a', Y.poly j * v a' ∈ s.good q d) : μ ∈ s.good q ((n + 1) * d + 1) := by
  let times : (Ω → 𝔽₂) →ₗ[𝔽₂] Ω → Poly q := .pi fun ω => LinearMap.toSpanSingleton 𝔽₂ _ (μ ω) ∘ₗ .proj ω
  suffices s.linear ^ ((n + 1) * d + 1) ≤ comap times (coeffsIn q (s.visible ⊔ s.low ((n + 1) * d + 1))) from this
  rw [pow_succ, pow_mul']
  refine mul_le.2 fun m hm ξ hξ => mul_mem_of_mem_span hξ ?_
  rintro _ ⟨j, rfl⟩
  refine (mem_comap (f := LinearMap.mulRight 𝔽₂ (s.y j))).1 (pow_le_of_prod_mem (fun m hm => ?_) hm)
  have power := pow_mul_mem size (u := Fin.cons (Y.poly j) u) (v := v) (μ := μ)
    (Fin.cases (by simpa using Y.linear j) (by simpa using linear))
    (Fin.cases (fun a' => by simpa [(Fin.succ_ne_zero a').symm] using row j a') (by simpa using matrix)) hm
  have root := map_mem_coeffsIn (cartier (Y.place j)) power
  simp only [Fin.cons_zero, map_smul, cartier_pow_mul _ _ (Y.small j _), Y.coeff_place] at root
  show (fun ω => ((∏ a, m a) * s.y j) ω • μ ω) ∈ coeffsIn q _
  simpa only [Pi.mul_apply, Finset.prod_apply, mul_smul] using root

end Scene

end SumsOfProducts.Referee
