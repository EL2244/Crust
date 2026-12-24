import Shared.Algebra.Polynomial.Roots

/-!
# The symbols of a folded Reed–Solomon code

A message is the list of the coefficients of a polynomial, with the constant term first. Its `b`-th symbol consists of
the values of the polynomial at the `b`-th run of `ℓ` consecutive powers of `γ`.
-/

noncomputable section

namespace TwoSource

open Polynomial Finset

variable {F : Type} [CommRing F] [DecidableEq F]

/-- The polynomial with the coefficients `f`. -/
def toPoly (f : List F) : F[X] := ofFn f.length f.get

/-- The `b`-th `ℓ`-folded symbol of `f`, counting from 0: equation (10.1). -/
def foldedSymbol (γ : F) (ℓ : ℕ) (f : List F) (b : ℕ) : List F :=
  (List.range ℓ).map fun i => (toPoly f).eval (γ ^ (b * ℓ + i))

@[simp] theorem length_foldedSymbol (γ : F) (ℓ : ℕ) (f : List F) (b : ℕ) : (foldedSymbol γ ℓ f b).length = ℓ := by
  simp [foldedSymbol]

theorem getD_foldedSymbol (γ : F) {ℓ i : ℕ} (f : List F) (b : ℕ) (hi : i < ℓ) :
    (foldedSymbol γ ℓ f b).getD i 0 = (toPoly f).eval (γ ^ (b * ℓ + i)) := by
  simp [foldedSymbol, hi]

theorem eval_toPoly (f : List F) (x : F) : (toPoly f).eval x = ∑ i ∈ range f.length, f.getD i 0 * x ^ i := by
  simp [toPoly, ofFn_eq_sum_monomial, eval_finsetSum, sum_range]

theorem natDegree_toPoly_lt {f : List F} {K : ℕ} (hf : f.length = K) (pos : 0 < K) : (toPoly f).natDegree < K :=
  hf ▸ ofFn_natDegree_lt (by omega) _

/-- Two messages of the same length differ by a nonzero polynomial of lower degree. -/
theorem toPoly_sub {f f' : List F} {K : ℕ} (hf : f.length = K) (hf' : f'.length = K) (ne : f ≠ f') :
    toPoly f - toPoly f' ≠ 0 ∧ (toPoly f - toPoly f').natDegree < K := by
  obtain ⟨i, hi, hi', differ⟩ : ∃ (i : ℕ) (hi : i < f.length) (hi' : i < f'.length), f[i] ≠ f'[i] := by
    by_contra! same
    exact ne (List.ext_getElem (hf.trans hf'.symm) same)
  exact ⟨fun zero => differ (by simpa [toPoly, hi, hi', sub_eq_zero] using congrArg (coeff · i) zero),
    (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_toPoly_lt hf (by omega)) (natDegree_toPoly_lt hf' (by omega)))⟩

/-- The points of evaluation are distinct. So a nonzero polynomial that vanishes at the first `a` points of each block
in `A` has degree at least `|A| a`. -/
theorem card_blocks_le [IsDomain F] {γ : F} {n N ℓ a : ℕ} (hγ : IsPrimitiveRoot γ n) (fits : N * ℓ ≤ n) (ha : a ≤ ℓ)
    {p : F[X]} (ne : p ≠ 0) {A : Finset ℕ} (sub : A ⊆ range N)
    (roots : ∀ b ∈ A, ∀ i < a, p.eval (γ ^ (b * ℓ + i)) = 0) : #A * a ≤ p.natDegree := by
  have inside {b i : ℕ} (hb : b ∈ A) (hi : i < a) : b * ℓ + i < n := by nlinarith [mem_range.1 (sub hb)]
  refine le_trans (le_of_eq ?_) (card_le_natDegree_of_eval_eq_zero ne
    (Z := (A ×ˢ range a).image fun x => γ ^ (x.1 * ℓ + x.2))
    (forall_mem_image.2 fun x hx => roots _ (mem_product.1 hx).1 _ (mem_range.1 (mem_product.1 hx).2)))
  rw [card_image_of_injOn, card_product, card_range]
  rintro ⟨b, i⟩ h ⟨b', i'⟩ h' e
  simp only [mem_coe, mem_product, mem_range] at h h'
  have same := hγ.pow_inj (inside h.1 h.2) (inside h'.1 h'.2) e
  obtain rfl : b = b' := le_antisymm (not_lt.1 fun lt => by nlinarith [h'.2]) (not_lt.1 fun lt => by nlinarith [h.2])
  rw [Nat.add_left_cancel same]

end TwoSource
