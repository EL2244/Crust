import DegreeFalls.Falls.Boolean
import DegreeFalls.Regularity.Syzygies

/-!
# Trivial syzygies cause no degree falls

Suppose that the top terms in a sum of products `∑ uᵢ Fᵢ` cancel. Then they form a syzygy of the top forms. If that
syzygy is trivial, the identities `Fᵢ Fⱼ = Fⱼ Fᵢ` and `Fᵢ² = Fᵢ` rewrite the sum with multipliers of lower degree.

This one argument proves Lemma 5.1 and both parts of Lemma 11.1. For the last of these, only the *high* terms cancel,
which are those of high degree in the variables that will not be guessed.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ

variable {V G ι : Type} [AddCommMonoid G]

/-- The span of the products of each equation `F i` with the monomials in `A i`. -/
def products (F : ι → BoolPoly V) (A : ι → Set (Finset V)) : Submodule 𝔽₂ (BoolPoly V) :=
  Submodule.span 𝔽₂ {P | ∃ s i, s ∈ A i ∧ P = BoolPoly.monomial s * F i}

variable {F : ι → BoolPoly V} {A B : ι → Set (Finset V)} {P : BoolPoly V}

theorem monomial_mul_mem_products {s : Finset V} {i : ι} (h : s ∈ A i) : BoolPoly.monomial s * F i ∈ products F A :=
  Submodule.subset_span ⟨s, i, h, rfl⟩

theorem mul_mem_products {i : ι} (h : P ∈ BoolPoly.supported (A i)) : P * F i ∈ products F A :=
  BoolPoly.mul_mem_of_supported h fun _ => monomial_mul_mem_products

theorem products_le {N : Submodule 𝔽₂ (BoolPoly V)} (h : ∀ i, ∀ s ∈ A i, BoolPoly.monomial s * F i ∈ N) :
    products F A ≤ N :=
  Submodule.span_le.2 (by rintro _ ⟨s, i, hs, rfl⟩; exact h i s hs)

theorem products_mono (h : ∀ i, A i ⊆ B i) : products F A ≤ products F B :=
  products_le fun i _ hs => monomial_mul_mem_products (h i hs)

/-- The monomials in the free variables whose product with the equation `i` has its formal degree in `T`. -/
def multipliers (w : V → G) (δ : ι → G) (free : Finset V) (T : Set G) (i : ι) : Set (Finset V) :=
  {s | s ⊆ free ∧ degree w s + δ i ∈ T}

variable [PartialOrder G]

/-- Each `F i` is a quadratic polynomial in the free variables. Its quadratic part `f i` is a form of degree `δ i`, and
its other terms have degrees below `δ i`. -/
structure HasTopForms (w : V → G) (δ : ι → G) (free : Finset V) (F : ι → BoolPoly V) (f : ι → Λ 𝔽₂ V) : Prop where
  top : ∀ i, f i ∈ supported 𝔽₂ {t | t ⊆ free ∧ #t = 2 ∧ degree w t = δ i}
  rest : ∀ i, F i - toBoolPoly (f i) ∈ BoolPoly.supported {t | t ⊆ free ∧ #t ≤ 1 ∧ degree w t ≤ δ i}

namespace HasTopForms
variable {w : V → G} {δ : ι → G} {free : Finset V} {f : ι → Λ 𝔽₂ V} {T : Set G} {N : ℕ}

theorem terms (h : HasTopForms w δ free F f) (i : ι) :
    F i ∈ BoolPoly.supported {t | t ⊆ free ∧ #t ≤ 2 ∧ degree w t ≤ δ i} := by
  rw [← sub_add_cancel (F i) (toBoolPoly (f i))]
  refine add_mem (BoolPoly.supported_mono ?_ (h.rest i)) (toBoolPoly_mem_supported (supported_mono ?_ (h.top i)))
  · exact fun t ht => ⟨ht.1, ht.2.1.trans one_le_two, ht.2.2⟩
  · exact fun t ht => ⟨ht.1, ht.2.1.le, ht.2.2.le⟩

variable [DecidableEq V] [CanonicallyOrderedAdd G]

private theorem degree_union_mem (hT : IsLowerSet T) {s t : Finset V} {e : G} (below : degree w t ≤ e)
    (mem : degree w s + e ∈ T) : degree w (s ∪ t) ∈ T :=
  hT ((degree_union_le w s t).trans (by gcongr)) mem

/-- Up to lower terms, a product with an equation is the product in `Λ` with its top form. -/
theorem mul_sub_mem (h : HasTopForms w δ free F f) (hT : IsLowerSet T) {i : ι} {u : Λ 𝔽₂ V}
    (hu : u ∈ supported 𝔽₂ {s ∈ multipliers w δ free T i | #s + 2 = N}) :
    toBoolPoly u * F i - toBoolPoly (u * f i) ∈ BoolPoly.supported {t | (t ⊆ free ∧ degree w t ∈ T) ∧ #t < N} := by
  rw [← sub_add_sub_cancel _ (toBoolPoly u * toBoolPoly (f i)), ← mul_sub]
  refine add_mem (BoolPoly.mul_mem_supported (toBoolPoly_mem_supported hu) (h.rest i) ?_)
    (toBoolPoly_mul_sub_mem hu (h.top i) ?_)
  · rintro s ⟨⟨hs, mem⟩, card⟩ t ⟨ht, small, below⟩
    exact ⟨⟨union_subset hs ht, degree_union_mem hT below mem⟩, (card_union_le s t).trans_lt (by omega)⟩
  · rintro s ⟨⟨hs, mem⟩, card⟩ t ⟨ht, two, deg⟩ overlap
    exact ⟨⟨union_subset hs ht, degree_union_mem hT deg.le mem⟩, by omega⟩

variable [Fintype ι]

/-- Let the multipliers of some products of total degree `N` be a trivial syzygy, apart from monomials outside `Δ`. Then
the sum of the products can be written with only these monomials and products of lower total degree. -/
theorem rewrite_trivial (h : HasTopForms w δ free F f) (hT : IsLowerSet T) {ω : G} (hω : ω ∈ T) {Δ : Set (Finset V)}
    (hΔ : IsLowerSet Δ) {u : ι → Λ 𝔽₂ V} (hu : ∀ i, u i ∈ supported 𝔽₂ {s ∈ multipliers w δ free {ω} i | #s + 2 = N})
    (trivial : TrivialMod (outside 𝔽₂ Δ) f univ u) :
    ∑ i, toBoolPoly (u i) * F i ∈ products F (fun i => multipliers w δ free {ω} i \ Δ) ⊔
      products F fun i => {s ∈ multipliers w δ free T i | #s + 2 < N} := by
  classical
  -- Refine the grading, so that it also counts all variables and the variables that are not free.
  let w' (v : V) : G × ℕ × ℕ := (w v, 1, if v ∈ free then 0 else 1)
  have refined (s : Finset V) (e : G) (n : ℕ) :
      degree w' s + (e, n, 0) = (ω, N, 0) ↔ (s ⊆ free ∧ degree w s + e = ω) ∧ #s + n = N := by
    simp [w', degree, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, subset_iff, -sum_boole]
    tauto
  have graded : Graded w' (fun i => (δ i, 2, 0)) (outside 𝔽₂ Δ) f := by
    refine ⟨isHomogeneous_outside _ _, fun i => supported_mono ?_ (h.top i), by simp [Prod.ext_iff]⟩
    rintro t ⟨sub, two, deg⟩
    simpa [w', degree, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, -sum_boole] using ⟨deg, two, sub⟩
  have hu' (i) : u i ∈ piece 𝔽₂ w' (shift {(ω, N, 0)} (δ i, 2, 0)) :=
    supported_mono (fun s hs => (refined s _ _).2 hs) (hu i)
  obtain ⟨U, symm, deg, hU⟩ := trivial.exists_matrix graded fun i _ => hu' i
  have entries (i j) : U i j ∈ supported 𝔽₂ {s ∈ multipliers w δ free (shift T (δ i)) j | #s + 2 = N - 2} := by
    refine supported_mono (fun s hs => ?_) (deg i j)
    obtain ⟨⟨sub, eq⟩, card⟩ := (refined s (δ j + δ i) 4).1 ((add_assoc _ _ _).symm.trans hs)
    exact ⟨⟨sub, by rwa [mem_shift, add_assoc, eq]⟩, by omega⟩
  have identity : ∑ i, toBoolPoly (u i) * F i = ∑ i, toBoolPoly (u i - ∑ j, U i j * f j) * F i +
      ∑ i, (toBoolPoly (U i i) - ∑ j, (toBoolPoly (U i j) * F j - toBoolPoly (U i j * f j))) * F i := by
    have := sum_symmetric (U := fun i j => toBoolPoly (U i j)) (fun i j => by rw [symm]) F univ
    simp only [BoolPoly.mul_self] at this
    simp only [map_sub, map_sum, sum_sub_distrib, sub_mul, this]
    ring
  rw [identity]
  refine Submodule.add_mem_sup (sum_mem fun i _ => mul_mem_products (toBoolPoly_mem_supported ?_))
    (sum_mem fun i _ => mul_mem_products (sub_mem ?_ (sum_mem fun j _ => ?_)))
  · have degrees := mem_supported.1 (sub_mem (hu' i) (sum_mem fun j (_ : j ∈ univ) =>
      mul_mem_piece (deg i j) (graded.form j)))
    refine mem_supported.2 fun s hs => by_contra fun ne => hs ⟨?_, fun mem => ne ?_⟩
    · exact ((refined s _ _).1 (not_imp_comm.1 (degrees s) ne)).1
    · exact (mem_outside hΔ).1 (hU i (mem_univ i)) s mem
  · refine toBoolPoly_mem_supported (supported_mono ?_ (entries i i))
    rintro s ⟨⟨sub, mem⟩, card⟩
    exact ⟨⟨sub, hT le_self_add mem⟩, by omega⟩
  · refine BoolPoly.supported_mono ?_ (h.mul_sub_mem (hT.shift _) (entries i j))
    rintro s ⟨mem, card⟩
    exact ⟨mem, by omega⟩

variable [Fintype V] {Low : Set (Finset V)} {low : ι → Set (Finset V)}

omit [Fintype V] [DecidableEq V] in
/-- Separates the products of the highest total degree from the others. -/
private theorem exists_top_products (mem : P ∈ products F fun i => {s ∈ A i | #s + 2 < N + 1}) :
    ∃ u : ι → Λ 𝔽₂ V, (∀ i, u i ∈ supported 𝔽₂ {s ∈ A i | #s + 2 = N}) ∧
      P - ∑ i, toBoolPoly (u i) * F i ∈ products F fun i => {s ∈ A i | #s + 2 < N} := by
  classical
  induction mem using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨s, i, ⟨hs, card⟩, rfl⟩ := hP
    by_cases top : #s + 2 = N
    · refine ⟨fun j => if j = i then monomial s else 0, fun j => ?_, by simp [apply_ite toBoolPoly]⟩
      by_cases e : j = i
      · simp only [e, ite_true]
        exact monomial_mem_supported ⟨hs, top⟩
      · simp [e]
    · refine ⟨0, fun _ => zero_mem _, ?_⟩
      simp only [Pi.zero_apply, map_zero, zero_mul, sum_const_zero, sub_zero]
      exact monomial_mul_mem_products ⟨hs, by omega⟩
  | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add P Q _ _ hP hQ =>
    obtain ⟨u, hu, hP⟩ := hP
    obtain ⟨v, hv, hQ⟩ := hQ
    refine ⟨u + v, fun i => add_mem (hu i) (hv i), ?_⟩
    simpa only [Pi.add_apply, map_add, add_mul, sum_add_distrib, add_sub_add_comm] using add_mem hP hQ
  | smul c P _ hP =>
    obtain ⟨u, hu, hP⟩ := hP
    refine ⟨c • u, fun i => Submodule.smul_mem _ c (hu i), ?_⟩
    simpa only [Pi.smul_apply, map_smul, smul_mul_assoc, smul_sub, smul_sum] using Submodule.smul_mem _ c hP

/-- If a sum of products has only low terms, then so has the sum of their top terms. -/
private theorem top_terms_low (h : HasTopForms w δ free F f) (hT : IsLowerSet T) {u : ι → Λ 𝔽₂ V}
    (hu : ∀ i, u i ∈ supported 𝔽₂ {s ∈ multipliers w δ free T i | #s + 2 = N}) (hP : P ∈ BoolPoly.supported Low)
    (rest : P - ∑ i, toBoolPoly (u i) * F i ∈ products F fun i => {s ∈ multipliers w δ free T i | #s + 2 < N}) :
    ∑ i, u i * f i ∈ supported 𝔽₂ Low := by
  have top : ∑ i, u i * f i ∈ supported 𝔽₂ {t | #t = N} :=
    sum_mem fun i _ => mul_mem_supported (hu i) (h.top i) fun s hs t ht disjoint =>
      (card_union_of_disjoint disjoint).trans (ht.2.1 ▸ hs.2)
  have lower : P - toBoolPoly (∑ i, u i * f i) ∈ BoolPoly.supported {t | #t < N} := by
    rw [← sub_add_sub_cancel P (∑ i, toBoolPoly (u i) * F i), map_sum, ← sum_sub_distrib]
    refine add_mem (products_le (fun i s hs => ?_) rest)
      (sum_mem fun i _ => BoolPoly.supported_mono (fun _ ht => ht.2) (h.mul_sub_mem hT (hu i)))
    exact BoolPoly.mul_mem_supported (BoolPoly.monomial_mem_supported hs) (h.terms i) fun s hs t ht =>
      (card_union_le s t).trans_lt ((Nat.add_le_add_left ht.2.1 _).trans_lt hs.2)
  refine mem_supported.2 fun t high => by_contra fun ne => ne ?_
  have := BoolPoly.mem_supported.1 lower t (Eq.not_lt (not_imp_comm.1 (mem_supported.1 top t) ne))
  rwa [map_sub, BoolPoly.mem_supported.1 hP t high, zero_sub, neg_eq_zero, BoolPoly.coeff_toBoolPoly] at this

/-- **The lifting lemma.** Call some monomials `Low`, and call a multiplier `low` if its product has only such terms.
Suppose that in each degree the top forms are regular on a quotient that keeps the other multipliers and kills the low
terms. Then a sum of products that has only low terms is a sum of low products. -/
theorem mem_products_low (h : HasTopForms w δ free F f) (hT : IsLowerSet T)
    (low_terms : products F low ≤ BoolPoly.supported Low)
    (regular : ∀ ω ∈ T, ∃ Δ, IsLowerSet Δ ∧ Regular w δ {ω} (outside 𝔽₂ Δ) f univ ∧
      (∀ i, multipliers w δ free {ω} i \ Δ ⊆ low i) ∧ ∀ t ∈ Low, degree w t = ω → t ∉ Δ)
    (mem : P ∈ products F (multipliers w δ free T)) (hP : P ∈ BoolPoly.supported Low) : P ∈ products F low := by
  suffices ∀ N, ∀ P ∈ products F fun i => {s ∈ multipliers w δ free T i | #s + 2 < N},
      P ∈ BoolPoly.supported Low → P ∈ products F low by
    refine this (Fintype.card V + 3) P (products_mono ?_ mem) hP
    exact fun i s hs => ⟨hs, by have := card_le_univ s; omega⟩
  intro N
  induction N with
  | zero => exact fun P mem _ => products_mono (fun _ _ hs => (Nat.not_lt_zero _ hs.2).elim) mem
  | succ N ih =>
    intro P mem hP
    obtain ⟨u, hu, rest⟩ := exists_top_products mem
    obtain ⟨degrees, sub, split⟩ := exists_sum_components (k := 𝔽₂) w δ univ T
    -- In each degree the top terms are a syzygy on the quotient, and so the products can be rewritten.
    have each (ω) (hω : ω ∈ degrees) : ∑ i, toBoolPoly (component w (shift {ω} (δ i)) (u i)) * F i ∈
        products F low ⊔ products F fun i => {s ∈ multipliers w δ free T i | #s + 2 < N} := by
      obtain ⟨Δ, hΔ, reg, keeps, kills⟩ := regular ω (sub ω hω)
      have hv (i) : component w (shift {ω} (δ i)) (u i) ∈
          supported 𝔽₂ {s ∈ multipliers w δ free {ω} i | #s + 2 = N} := by
        refine supported_mono ?_ (part_mem_supported_inter (hu i))
        exact fun s hs => ⟨⟨hs.2.1.1, hs.1⟩, hs.2.2⟩
      refine sup_le_sup_right (products_mono keeps) _
        (h.rewrite_trivial hT (sub ω hω) hΔ hv (reg _ (fun i _ => part_mem_supported _ _) ?_))
      have form (i) : f i ∈ forms 𝔽₂ w (δ i) := supported_mono (fun _ ht => ht.2.2) (h.top i)
      rw [← sum_congr rfl fun i _ => component_mul (form i) {ω} (u i), ← map_sum, mem_outside_iff_supported hΔ]
      exact supported_mono (fun t ht => kills t ht.2 ht.1) (part_mem_supported_inter (h.top_terms_low hT hu hP rest))
    have whole (i) :
        ∑ ω ∈ degrees, toBoolPoly (component w (shift {ω} (δ i)) (u i)) * F i = toBoolPoly (u i) * F i := by
      rw [← sum_mul, ← map_sum, split i (mem_univ i) _ (supported_mono (fun _ hs => hs.1.2) (hu i))]
    have all := add_mem (Submodule.mem_sup_right rest) (sum_mem each)
    rw [sum_comm] at all
    simp only [whole, sub_add_cancel] at all
    obtain ⟨Q, hQ, R, hR, rfl⟩ := Submodule.mem_sup.1 all
    exact add_mem hQ (ih R hR ((Submodule.add_mem_iff_right _ (low_terms hQ)).1 hP))

/-- **Regularity excludes degree falls.** If a sum of products with formal degrees in `T` has its own degrees in `E`,
then it is a sum of products with formal degrees in `E`. -/
theorem mem_products (h : HasTopForms w δ free F f) (hT : IsLowerSet T) {E : Set G} (hE : IsLowerSet E)
    (regular : ∀ ω ∈ T, Regular w δ {ω} (outside 𝔽₂ {t | t ⊆ free}) f univ)
    (mem : P ∈ products F (multipliers w δ free T)) (hP : P ∈ BoolPoly.supported {t | degree w t ∈ E}) :
    P ∈ products F (multipliers w δ free E) := by
  refine h.mem_products_low hT (products_le fun i s hs => ?_) (fun ω hω => ?_) mem hP
  · exact BoolPoly.mul_mem_supported (BoolPoly.monomial_mem_supported hs) (h.terms i)
      fun s hs t ⟨_, _, below⟩ => degree_union_mem hE below hs.2
  by_cases low : ω ∈ E
  · exact ⟨∅, isLowerSet_empty, .of_no_multipliers fun _ _ _ _ => monomial_mem_outside id,
      fun i s hs => ⟨hs.1.1, (hs.1.2 : _ = ω) ▸ low⟩, fun _ _ _ => id⟩
  · exact ⟨_, isLowerSet_Iic free, regular ω hω, fun i s hs => (hs.2 hs.1.1).elim,
      fun t ht eq => (low (eq ▸ ht)).elim⟩

end HasTopForms

end
end DegreeFalls
