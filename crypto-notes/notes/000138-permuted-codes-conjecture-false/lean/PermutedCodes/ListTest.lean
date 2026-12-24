import PermutedCodes.Interpolation.CommonZeros
import PermutedCodes.Interpolation.Computing
import PermutedCodes.Interpolation.Curve
import PermutedCodes.Interpolation.Errors

/-!
# Interpolating through every guess (Section 2)

Undoing every relabeling and every light error pattern turns a column into a list of candidates. The test finds the
polynomials that vanish to order `T` at *all* the candidates for all columns but the last, and accepts if some candidate for
the last column is a common zero of them.

On disguised codewords most lists contain their true points, which force the polynomials to vanish at the true point of the
last column. The wrong candidates do no harm, since they only shrink the space. On uniform input the last column is
independent of the common zeros, and those are few.
-/

noncomputable section

namespace PermutedCodes.ListTest

open Complexity Finset Equiv
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {N Q T j r : ℕ} {W : Submodule K (MvPolynomial (Fin T) K)} {η δ z Λ : ℝ}

variable (K) in
/-- A guess is a relabeling, with a pattern of errors in at most one entry out of `r`. -/
def guesses (T r : ℕ) : Finset (Perm K × (Fin T → K)) := univ ×ˢ errors K (Fin T) (T / r)

/-- The point that the column `y` came from, if the guess is right. -/
def undo (g : Perm K × (Fin T → K)) (y : Fin T → K) : Fin T → K := fun t => g.1.symm (y t - g.2 t)

/-- The list `L(y)`. -/
def candidates (r : ℕ) (y : Fin T → K) : Finset (Fin T → K) := (guesses K T r).image fun g => undo g y

/-- The space `V`: the members of `W` that vanish to order `T` at every candidate for every column but `last`. -/
def interpolants (W : Submodule K (MvPolynomial (Fin T) K)) (r : ℕ) (y : Fin N → Fin T → K) (last : Fin N) :
    Submodule K (MvPolynomial (Fin T) K) :=
  W ⊓ vanishing T ((univ.erase last).biUnion fun i => candidates r (y i))

/-- **The test.** Some candidate for the last column is a common zero of `V`. -/
def Accepts (W : Submodule K (MvPolynomial (Fin T) K)) (j r : ℕ) (y : Fin N → Fin T → K) : Prop :=
  ∃ last : Fin N, last.1 + 1 = N ∧ ∃ a ∈ candidates r (y last), a ∈ commonZeros j (interpolants W r y last)

theorem accepts_iff {y : Fin (N + 1) → Fin T → K} : Accepts W j r y ↔
    ∃ g ∈ guesses K T r, undo g (y (Fin.last N)) ∈ commonZeros j (interpolants W r y (Fin.last N)) := by
  have last (i : Fin (N + 1)) : i.1 + 1 = N + 1 ↔ i = Fin.last N := by simp [Fin.ext_iff]
  simp only [Accepts, last, exists_eq_left, candidates, mem_image, exists_exists_and_eq_and]

theorem card_guesses : #(guesses K T r) = (Fintype.card K).factorial * #(errors K (Fin T) (T / r)) := by
  rw [guesses, card_product, card_univ, Fintype.card_perm]

/-- **The uniform case.** (Candidates interpolated) × (candidates tested) × (one candidate's share). -/
theorem pr_uniform_le (few : FewZeros W T j z) (one : 1 ≤ Λ) (lists : #(guesses K T r) ≤ Λ) :
    (unif (Fin N → Fin T → K)).pr (Accepts W j r) ≤ N * Λ * Λ * z := by
  obtain _ | N := N
  · simpa using (Law.pr_eq_zero _ fun y ⟨i, _⟩ => i.elim0).le
  have total : 1 ≤ (N + 1 : ℕ) * Λ := one_le_mul_of_one_le_of_one_le (by simp) one
  have count (y : Fin (N + 1) → Fin T → K) :
      #((univ.erase (Fin.last N)).biUnion fun i => candidates r (y i)) ≤ (N + 1) * #(guesses K T r) :=
    (card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le).trans (Nat.mul_le_mul_right _ (by simp))
  have blind (y y' : Fin (N + 1) → Fin T → K) (h : ∀ i ≠ Fin.last N, y i = y' i) :
      commonZeros j (interpolants W r y (Fin.last N)) = commonZeros j (interpolants W r y' (Fin.last N)) := by
    rw [interpolants, biUnion_congr rfl fun i hi => congrArg (candidates r) (h i (ne_of_mem_erase hi)), interpolants]
  have bound := pr_heldBack_one_le (Fin.last N) _ blind
    (fun y => few _ _ total (le_trans (mod_cast count y) (mul_le_mul_of_nonneg_left lists (Nat.cast_nonneg _))))
    (guesses K T r) undo fun g _ => Finite.injective_iff_bijective.1 fun y y' h => by simpa [undo, funext_iff] using h
  rw [Law.pr_congr _ fun _ => accepts_iff]
  linarith [mul_le_mul_of_nonneg_right lists (mul_nonneg few.nonneg (zero_le_one.trans total))]

/-- A list rarely misses its true point. -/
theorem pr_missed_le (hr : 0 < r) (η0 : 0 ≤ η) (hη : η ≤ 1 / (2 * r)) (π : Perm K) (a : Fin T → K) :
    (Law.pi fun t => resample η (π (a t))).pr (fun y => a ∉ candidates r y) ≤ r ^ 2 / T := by
  have pos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have tail := pr_many_independent_le (fun t => resample η (π (a t))) (fun t x => x ≠ π (a t)) (δ := 1 / (2 * r))
    (fun t => (pr_resample_ne η0 _).trans hη) (by positivity)
  rw [Fintype.card_fin, ← div_div 1 _ (T : ℝ), show 1 / (4 * (1 / (2 * r : ℝ)) ^ 2) = r ^ 2 by field_simp; ring,
    show (1 / (2 * r) + 1 / (2 * r) : ℝ) * T = T / r by field_simp; ring] at tail
  refine le_trans (Law.pr_mono _ fun y missed => not_le.1 fun light => missed ?_) tail
  refine mem_image.2 ⟨(π, fun t => y t - π (a t)), mem_product.2 ⟨mem_univ _, sub_mem_errors.2 ?_⟩, by ext; simp [undo]⟩
  exact (Nat.le_div_iff_mul_le hr).2 (mod_cast (le_div_iff₀ pos).1 light)

/-- If the last list and most of the others contain their true points, the test accepts, whatever else they contain. -/
theorem accepts_of_few_missed {c : Fin T → Fin N → K} (forces : Forces W T j c (N - δ * N - 1)) (σ : Perm (Fin N))
    {y : Fin N → Fin T → K} {last : Fin N} (isLast : last.1 + 1 = N) (hit : (fun t => c t (σ last)) ∈ candidates r (y last))
    (few : #{i | (fun t => c t (σ i)) ∉ candidates r (y i)} ≤ δ * N) : Accepts W j r y := by
  let good : Finset (Fin N) := {i | (fun t => c t (σ i)) ∈ candidates r (y i)}
  refine ⟨last, isLast, _, hit, fun Ψ hΨ => forces Ψ hΨ.1 ((good.erase last).image σ) ?_ (fun _ h => ?_) _⟩
  · have all := card_filter_add_card_filter_not (s := univ) fun i => (fun t => c t (σ i)) ∈ candidates r (y i)
    rw [← card_erase_add_one (s := good) (mem_filter.2 ⟨mem_univ _, hit⟩), card_univ, Fintype.card_fin] at all
    rw [card_image_of_injective _ σ.injective]
    have := congrArg (Nat.cast (R := ℝ)) all
    push_cast at this
    linarith
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    exact mem_vanishing.1 hΨ.2 _
      (mem_biUnion.2 ⟨i, mem_erase.2 ⟨ne_of_mem_erase hi, mem_univ i⟩, (mem_filter.1 (mem_of_mem_erase hi)).2⟩)

/-- **The structured case.** -/
theorem le_pr_structured {c : Fin T → Fin N → K} (forces : Forces W T j c (N - δ * N - 1)) (hN : 0 < N) (hδ : 0 < δ)
    (hr : 0 < r) (η0 : 0 ≤ η) (hη : η ≤ 1 / (2 * r)) (σ : Perm (Fin N)) (π : Fin N → Perm K) :
    1 - (1 + 1 / δ) * (r ^ 2 / T) ≤ (Law.pi fun i => Law.pi fun t => resample η (π i (c t (σ i)))).pr (Accepts W j r) := by
  set μ := Law.pi fun i => Law.pi fun t => resample η (π i (c t (σ i)))
  let last : Fin N := ⟨N - 1, by omega⟩
  have each (i) : μ.pr (fun y => (fun t => c t (σ i)) ∉ candidates r (y i)) ≤ r ^ 2 / T :=
    (pr_missed_le hr η0 hη (π i) fun t => c t (σ i)).trans_eq'
      (Law.pr_pi_apply (fun i => Law.pi fun t => resample η (π i (c t (σ i)))) i _).symm
  have many := pr_many_le μ _ (by positivity) each hδ
  have rejects := (μ.pr_le_add (E := (¬ Accepts W j r ·)) fun y h => by
    contrapose! h
    exact accepts_of_few_missed forces σ (last := last) (Nat.sub_add_cancel hN) h.1 (by simpa using h.2)).trans
      (add_le_add (each last) many)
  rw [Law.pr_not, div_eq_mul_one_div _ δ] at rejects
  linarith

/-- **The advantage of the test,** for any key and any words whose first `T` have columns on a curve. -/
theorem le_adv {A : Test K} (hA : ∀ Y, A ⟨Q, N, Y⟩ ↔ Accepts W j r (columns T Y)) (hQ : T ≤ Q) {c : Fin Q → Fin N → K}
    (forces : Forces W T j (fun t => c (t.castLE hQ)) (N - δ * N - 1)) (few : FewZeros W T j z) (one : 1 ≤ Λ)
    (lists : #(guesses K T r) ≤ Λ) (hN : 0 < N) (hδ : 0 < δ) (hr : 0 < r) (η0 : 0 ≤ η) (hη : η ≤ 1 / (2 * r)) (σ π) :
    1 - (1 + 1 / δ) * (r ^ 2 / T) - N * Λ * Λ * z ≤ Adv A (disguise η σ π c) :=
  adv_disguise hA hQ σ π c ▸ sub_le_sub (le_pr_structured forces hN hδ hr η0 hη σ π) (pr_uniform_le few one lists)

/-! ## The test as an algorithm -/

variable (K) in
/-- The test on `T = ⌈k log₂ N⌉` rows, with the polynomials (or only the homogeneous ones) of degree `τ = T + ⌊T / u⌋`, and
the least `j` with `τ < q j`. -/
def test (homogeneous : Bool) (k u r : ℕ) : Test K := fun Y =>
  let T := height k Y.2.1
  let τ := T + T / u
  Accepts (bif homogeneous then forms K T τ else polys K T τ) (τ / Fintype.card K + 1) r (columns T Y.2.2)

/-- Because `T` is logarithmic, the lists and the linear system have polynomial size. -/
theorem polyTime_test [Coded K] (homogeneous : Bool) (k u r : ℕ) : PolyTime (test K homogeneous k u r) := by
  have short : PBound enc fun Y : Input K => 2 ^ height k Y.2.1 := pbound_two_pow_height (by polytime) k
  have monomials := pbound_monomials (τ := fun Y : Input K => height k Y.2.1 + height k Y.2.1 / u) short 2 fun Y => by
    linarith [Nat.div_le_self (height k Y.2.1) u]
  have patterns := ptime_errors K (e := enc) (ι := fun Y : Input K => Fin (height k Y.2.1))
    (R := fun Y => height k Y.2.1 / r) (by polytime) (by simpa using short) (by polytime)
  have points : Listed enc fun Y : Input K => Fin (height k Y.2.1) → K := .words (by polytime) short
  unfold test Accepts interpolants
  cases homogeneous
  · simp only [Bool.cond_false]
    polytime [pdec_commonZeros_polys]
  · simp only [Bool.cond_true]
    polytime [pdec_commonZeros_forms]

end PermutedCodes.ListTest
