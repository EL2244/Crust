import DegreeFalls.Regularity.Hilbert
import Shared.Algebra.MvPolynomial.Determinant

/-!
# Regularity is an open condition

Let a list of forms depend polynomially on parameters. A largest nonzero minor of the Macaulay matrix at one point is a
polynomial in the parameters. Wherever it is nonzero the quotient is no larger than at that point, so regularity
persists.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ Module

variable {k V G ι Ω σ E : Type} [Field k] [AddCommMonoid G] [AddCommGroup E] [Module k E]

/-- The vector `a x` depends polynomially, with degree at most `e`, on the parameters `v x`. -/
def IsPolynomialIn (v : Ω → σ → k) (a : Ω → E) (e : ℕ) : Prop := ∀ ℓ : E →ₗ[k] k, HasDegreeLEIn v (fun x => ℓ (a x)) e

namespace IsPolynomialIn
variable {v : Ω → σ → k} {a b : Ω → E} {e e' : ℕ}

theorem const (a : E) : IsPolynomialIn v (fun _ => a) e := fun ℓ => HasDegreeLEIn.const (ℓ a)

theorem mono (h : IsPolynomialIn v a e) (le : e ≤ e') : IsPolynomialIn v a e' := fun ℓ => (h ℓ).mono le

theorem add (ha : IsPolynomialIn v a e) (hb : IsPolynomialIn v b e) : IsPolynomialIn v (fun x => a x + b x) e :=
  fun ℓ => by simpa only [map_add] using (ha ℓ).add (hb ℓ)

theorem sum {a : ι → Ω → E} {S : Finset ι} (h : ∀ i ∈ S, IsPolynomialIn v (a i) e) :
    IsPolynomialIn v (fun x => ∑ i ∈ S, a i x) e :=
  fun ℓ => by simpa only [map_sum] using HasDegreeLEIn.sum fun i hi => h i hi ℓ

theorem smul {c : Ω → k} (h : HasDegreeLEIn v c e) (a : E) : IsPolynomialIn v (fun x => c x • a) e :=
  fun ℓ => by simpa only [map_smul, smul_eq_mul] using h.mul_const (ℓ a)

end IsPolynomialIn

variable {v : Ω → σ → k} {e : ℕ}

/-- Vectors that are independent at one point stay independent wherever a certain minor is nonzero. -/
theorem exists_minor {B : Type} [Fintype B] {a : Ω → B → E} (poly : ∀ j, IsPolynomialIn v (a · j) e) {x₀ : Ω}
    (h : LinearIndependent k (a x₀)) :
    ∃ P : Ω → k, HasDegreeLEIn v P (Fintype.card B * e) ∧ P x₀ ≠ 0 ∧ ∀ x, P x ≠ 0 → LinearIndependent k (a x) := by
  classical
  obtain ⟨π, hπ⟩ := (Fintype.linearCombination k (a x₀)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 h))
  let A (x : Ω) : Matrix B B k := .of fun j => π (a x j)
  have one : A x₀ = 1 := by
    ext j l
    have := congrFun (LinearMap.congr_fun hπ (Pi.single j 1)) l
    simpa [A, Fintype.linearCombination_apply, Pi.single_apply, Matrix.one_apply, eq_comm (a := l)] using this
  refine ⟨fun x => (A x).det, ?_, by simp [one], fun x hx => ?_⟩
  · simpa using HasDegreeLEIn.det (A := A) (d := fun _ => e) fun j l => poly j (LinearMap.proj l ∘ₗ π)
  · exact LinearIndependent.of_comp π (Matrix.linearIndependent_rows_of_det_ne_zero hx)

variable [Fintype V] {w : V → G} {δ : ι → G} {I : Ideal (Λ k V)} {S : Finset ι} {T : Set G}

/-- The row of the Macaulay matrix for a monomial and a form. -/
private def row (I : Ideal (Λ k V)) (f : ι → Λ k V) (p : Finset V × ι) :=
  (I.restrictScalars k).mkQ (monomial p.1 * f p.2)

/-- The rows whose degree is in `T`. -/
private def rows (w : V → G) (δ : ι → G) (S : Finset ι) (T : Set G) : Set (Finset V × ι) :=
  {p | p.2 ∈ S ∧ degree w p.1 + δ p.2 ∈ T}

variable [DecidableEq G]

/-- The forms lower the Hilbert series by the rank of their Macaulay matrix. -/
private theorem hilbert_eq_add_rank {f : ι → Λ k V} (h : Graded w δ I f) (S : Finset ι) (T : Set G) :
    hilbert w I T = hilbert w (I ⊔ idealOf f S) T + finrank k (Submodule.span k (row I f '' rows w δ S T)) := by
  have : (piece k w T ⊓ (I ⊔ idealOf f S).restrictScalars k).map (I.restrictScalars k).mkQ =
      Submodule.span k (row I f '' rows w δ S T) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨u, ⟨hu, mem⟩, rfl⟩
      obtain ⟨c, deg, hc⟩ := h.ideal.exists_multipliers h.form hu mem
      rw [show (I.restrictScalars k).mkQ u = (I.restrictScalars k).mkQ (∑ i ∈ S, c i * f i) from
        (Submodule.Quotient.eq _).2 hc, map_sum]
      exact sum_mem fun i hi => map_mem_of_supported ((I.restrictScalars k).mkQ ∘ₗ LinearMap.mulRight k (f i)) (deg i)
        fun s hs => Submodule.subset_span ⟨(s, i), ⟨hi, hs⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨monomial p.1 * f p.2, ⟨mul_mem_piece (monomial_mem_supported hp.2) (h.form p.2),
        Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (mem_idealOf hp.1))⟩, rfl⟩
  rw [← this]
  exact hilbert_eq_add_finrank le_sup_left

/-- Wherever a certain minor is nonzero, the quotient is no larger than at `x₀`. The size of the minor is at most the
number of columns, so `columns` has to contain the monomials outside `I` that have the degree of a product. -/
theorem exists_minor_hilbert_le {f : Ω → ι → Λ k V} (h : ∀ x, Graded w δ I (f x))
    (poly : ∀ i ∈ S, IsPolynomialIn v (f · i) e) (columns : Finset (Finset V))
    (hcolumns : ∀ s, monomial s ∉ I → degree w s ∈ T → (∃ d, ∃ i ∈ S, degree w s = d + δ i) → s ∈ columns) (x₀ : Ω) :
    ∃ P : Ω → k, HasDegreeLEIn v P (#columns * e) ∧ P x₀ ≠ 0 ∧
      ∀ x, P x ≠ 0 → ∀ T' ⊆ T, hilbert w (I ⊔ idealOf (f x) S) T' ≤ hilbert w (I ⊔ idealOf (f x₀) S) T' := by
  classical
  -- Choose a basis `B` among the rows at `x₀`.
  obtain ⟨B, sub, -, spans, independent⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty k (row I (f x₀))) (Set.empty_subset (rows w δ S T))
  have finite : B.Finite := (univ ×ˢ S).finite_toSet.subset fun p hp => by simpa using (sub hp).1
  have : Fintype B := finite.fintype
  obtain ⟨P, deg, nonzero, hP⟩ := exists_minor (v := v) (e := e) (a := fun x (p : B) => row I (f x) p) (x₀ := x₀)
    (fun p ℓ => poly _ (sub p.2).1 (ℓ ∘ₗ (I.restrictScalars k).mkQ ∘ₗ LinearMap.mulLeft k (monomial p.1.1))) independent
  refine ⟨P, deg.mono (Nat.mul_le_mul_right _ ?_), nonzero, fun x hx T' hT' => ?_⟩
  · rw [← finrank_span_eq_card independent, ← finrank_supported (k := k) columns]
    refine (Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans
      (Submodule.finrank_map_le (I.restrictScalars k).mkQ _)
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    refine map_mem_of_supported _ (mul_mem_forms (monomial_mem_forms w p.1) ((h x₀).form p.2))
      fun s (hs : degree w s = _) => ?_
    by_cases zero : monomial s ∈ I
    · exact ⟨0, zero_mem _, (Submodule.Quotient.eq _).2 (sub_mem (zero_mem _) zero)⟩
    · exact ⟨_, monomial_mem_supported (hcolumns s zero (hs ▸ (sub hp).2) ⟨_, _, (sub hp).1, hs⟩), rfl⟩
  -- Its members in the degrees `T'` span the rows of these degrees at `x₀`, and are independent at `x`.
  let B' := B ∩ rows w δ S T'
  have : Fintype B' := (finite.subset Set.inter_subset_left).fintype
  let π := (I.restrictScalars k).mapQ (I.restrictScalars k) (component w T') fun _ => (h x₀).ideal.component_mem T'
  have π_row (p : Finset V × ι) :
      π (row I (f x₀) p) = if degree w p.1 + δ p.2 ∈ T' then row I (f x₀) p else 0 := by
    change (I.restrictScalars k).mkQ (component w T' (monomial p.1 * f x₀ p.2)) = _
    rw [component_mul ((h x₀).form p.2)]
    split_ifs with hp
    · rw [part_monomial_of_mem (by exact hp), row]
    · rw [part_monomial_of_notMem (by exact hp), zero_mul, map_zero]
  have spans' : Submodule.span k (row I (f x₀) '' rows w δ S T') ≤
      Submodule.span k (Set.range fun p : B' => row I (f x₀) p) := by
    refine le_trans (Submodule.span_le.2 ?_) ((Submodule.map_span_le π (row I (f x₀) '' B) _).2 ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, spans ⟨p, ⟨hp.1, hT' hp.2⟩, rfl⟩, (π_row p).trans (ite_eq_left hp.2)⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [π_row]
      split_ifs with hT
      exacts [Submodule.subset_span ⟨⟨p, hp, (sub hp).1, hT⟩, rfl⟩, zero_mem _]
  have independent' : LinearIndepOn k (row I (f x)) B' := LinearIndepOn.mono (hP x hx) Set.inter_subset_left
  have ranks := calc
    finrank k (Submodule.span k (row I (f x₀) '' rows w δ S T'))
      ≤ Fintype.card B' := (Submodule.finrank_mono spans').trans (finrank_range_le_card _)
    _ = _ := (finrank_span_eq_card independent').symm
    _ ≤ finrank k (Submodule.span k (row I (f x) '' rows w δ S T')) :=
      Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨p, p.2.2, rfl⟩))
  have := hilbert_eq_add_rank (h x) S T'
  have := hilbert_eq_add_rank (h x₀) S T'
  omega

/-- **Regularity is an open condition.** A list that is regular at one point is regular wherever a certain polynomial
is nonzero. Its degree is at most the number of columns of the Macaulay matrix, times the degree of the entries. -/
theorem Regular.exists_minor [CharP k 2] [PartialOrder G] [CanonicallyOrderedAdd G] {f : Ω → ι → Λ k V}
    (h : ∀ x, Graded w δ I (f x)) (hT : IsLowerSet T) {x₀ : Ω} (reg : Regular w δ T I (f x₀) S)
    (poly : ∀ i ∈ S, IsPolynomialIn v (f · i) e) (columns : Finset (Finset V))
    (hcolumns : ∀ s, monomial s ∉ I → degree w s ∈ T → (∃ i ∈ S, δ i ≤ degree w s) → s ∈ columns) :
    ∃ P : Ω → k, HasDegreeLEIn v P (#columns * e) ∧ P x₀ ≠ 0 ∧ ∀ x, P x ≠ 0 → Regular w δ T I (f x) S := by
  obtain ⟨P, deg, nonzero, hP⟩ := exists_minor_hilbert_le h poly columns
    (fun s survives mem ⟨_, i, hi, eq⟩ => hcolumns s survives mem ⟨i, hi, eq ▸ le_add_self⟩) x₀
  exact ⟨P, deg, nonzero, fun x hx => reg.of_hilbert_le (h x₀) hT (h x).form (hP x hx)⟩

end
end DegreeFalls
