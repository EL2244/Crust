import ShamirLeakage.Background.Fourier
import ShamirLeakage.Relations.Orthogonal

/-!
# Linear relations, and the Fourier expansion (Section 2.2)

Over a coset of a linear code, the average of a product has one term for each linear relation, that is, for each word of
the dual code. The code here consists of the values on `J` of the multiples `q g`, for `g` of degree less than `s`. The
expansion is used twice: above one half, and to recover the linear terms that derivatives do not see.
-/

noncomputable section

namespace ShamirLeakage

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {J K : Finset (ZMod p)} {q : (ZMod p)[X]} {s : ℕ} {ξ ζ : ZMod p → ZMod p}

/-- The vectors that are zero outside `J`. -/
def vectorsOn (J : Finset (ZMod p)) : Finset (ZMod p → ZMod p) := Fintype.piFinset fun z => if z ∈ J then univ else {0}

theorem mem_vectorsOn : ξ ∈ vectorsOn J ↔ ∀ z ∉ J, ξ z = 0 := by
  rw [vectorsOn, Fintype.mem_piFinset]
  exact forall_congr' fun z => by split_ifs <;> simp [*]

theorem prod_sum_eq_sum_vectorsOn {A : Type} [CommRing A] (J : Finset (ZMod p)) (φ : ZMod p → ZMod p → A) :
    ∏ z ∈ J, ∑ a, φ z a = ∑ ξ ∈ vectorsOn J, ∏ z ∈ J, φ z (ξ z) := by
  have := prod_univ_sum (fun z => if z ∈ J then univ else {(0 : ZMod p)}) fun z a => if z ∈ J then φ z a else 1
  rw [prod_congr rfl (g := fun z => if z ∈ J then ∑ a, φ z a else 1) fun z _ => by split_ifs <;> simp] at this
  simpa [vectorsOn] using this

open Classical in
/-- The words of the dual code. -/
def dualWords (J : Finset (ZMod p)) (q : (ZMod p)[X]) (s : ℕ) : Finset (ZMod p → ZMod p) :=
  {ξ ∈ vectorsOn J | Orthogonal J ξ q (q.natDegree + s)}

theorem mem_dualWords : ξ ∈ dualWords J q s ↔ (∀ z ∉ J, ξ z = 0) ∧ Orthogonal J ξ q (q.natDegree + s) := by
  simp only [dualWords, mem_filter, mem_vectorsOn]

theorem zero_mem_dualWords : 0 ∈ dualWords J q s := mem_dualWords.2 ⟨fun _ _ => rfl, Orthogonal.zero⟩

/-- A linear sum with any bias at all is a relation. -/
theorem orthogonal_of_biased (ne : q ≠ 0) (biased : 𝔼 h ∼ randomMultiple q s, e (∑ z ∈ J, ξ z * h.eval z) ≠ 0) :
    Orthogonal J ξ q (q.natDegree + s) := by
  rintro _ ⟨g, rfl⟩ deg
  by_contra nonzero
  rw [natDegree_mul ne (by rintro rfl; simp at nonzero)] at deg
  rw [randomMultiple, cex_map] at biased
  exact biased <| mean_e_eq_zero (p := p) (Ξ := fun g => ∑ z ∈ J, ξ z * (q * g).eval z)
    (by simp [mul_add, sum_add_distrib]) (mem_degreeLT_of_natDegree_lt (by omega)) nonzero

theorem Orthogonal.mean_eq_one (dual : Orthogonal J ξ q (q.natDegree + s)) :
    𝔼 h ∼ randomMultiple q s, e (∑ z ∈ J, ξ z * h.eval z) = 1 := by
  refine (mean_congr fun h hh => ZMod.stdAddChar_eq_one_iff.2 ?_).trans (cex_const _ 1)
  obtain rfl | ne := eq_or_ne h 0
  · simp
  · exact dual h (dvd_of_mem_randomMultiple hh)
      (natDegree_lt_of_mem_degreeLT (mem_degreeLT_of_mem_randomMultiple hh le_rfl) ne)

/-- **Identity (2.2),** the Fourier expansion of an average over the coset through `y`. -/
theorem fourier_expansion (ne : q ≠ 0) (ψ : ZMod p → ZMod p → ℂ) (y : ZMod p → ZMod p) :
    𝔼 h ∼ randomMultiple q s, ∏ z ∈ J, ψ z (y z + h.eval z) =
      ∑ ξ ∈ dualWords J q s, ∏ z ∈ J, fourier (ψ z) (ξ z) * e (ξ z * y z) := by
  have expand (h : (ZMod p)[X]) : ∏ z ∈ J, ψ z (y z + h.eval z) =
      ∑ ξ ∈ vectorsOn J, (∏ z ∈ J, fourier (ψ z) (ξ z) * e (ξ z * y z)) * e (∑ z ∈ J, ξ z * h.eval z) := by
    rw [← prod_congr rfl fun z _ => fourier_inversion (ψ z) (y z + h.eval z), prod_sum_eq_sum_vectorsOn]
    simp only [map_sum_eq_prod, ← prod_mul_distrib, mul_add, map_add_eq_mul, mul_assoc]
  simp only [expand, cex_sum, cex_const_mul, dualWords, sum_filter]
  refine sum_congr rfl fun ξ _ => ?_
  split_ifs with dual
  · rw [dual.mean_eq_one, mul_one]
  · exact mul_eq_zero_of_right _ (not_not.1 (mt (orthogonal_of_biased ne) dual))

variable {w : ZMod p → ZMod p → ℝ}

/-- The sea of small terms, by a union bound over the `r` places `T` at which the factors are small. -/
theorem sum_small_terms_le {𝓑 : Finset (ZMod p → ZMod p)} {r : ℕ} {η M : ℝ} (nonneg : ∀ z a, 0 ≤ w z a) (hη : 0 ≤ η)
    (hM : 0 ≤ M) (small : ∀ ξ ∈ 𝓑, r ≤ #{z ∈ J | w z (ξ z) < η})
    (outside : ∀ T ⊆ J, #T = r → ∑ ξ ∈ 𝓑, ∏ z ∈ J \ T, w z (ξ z) ≤ M) :
    ∑ ξ ∈ 𝓑, ∏ z ∈ J, w z (ξ z) ≤ 2 ^ #J * M * η ^ r := by
  have rest (ξ : ZMod p → ZMod p) (T : Finset (ZMod p)) : 0 ≤ ∏ z ∈ J \ T, w z (ξ z) :=
    prod_nonneg fun z _ => nonneg z _
  calc _ ≤ ∑ ξ ∈ 𝓑, ∑ T ∈ J.powersetCard r, (∏ z ∈ J \ T, w z (ξ z)) * η ^ r := by
        refine sum_le_sum fun ξ hξ => ?_
        obtain ⟨T, sub, rfl⟩ := exists_subset_card_eq (small ξ hξ)
        have inside := sub.trans (filter_subset _ _)
        refine le_trans ?_ (single_le_sum (fun T _ => mul_nonneg (rest ξ T) (pow_nonneg hη _))
          (mem_powersetCard.2 ⟨inside, rfl⟩))
        rw [← prod_sdiff inside, ← prod_const]
        exact mul_le_mul_of_nonneg_left
          (prod_le_prod₀ (fun z _ => nonneg z _) fun z hz => (mem_filter.1 (sub hz)).2.le) (rest ξ T)
    _ ≤ ∑ _T ∈ J.powersetCard r, M * η ^ r := by
        rw [sum_comm]
        refine sum_le_sum fun T hT => ?_
        obtain ⟨sub, size⟩ := mem_powersetCard.1 hT
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (outside T sub size) (pow_nonneg hη _)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow _ _) (by positivity)

variable (away : ∀ z ∈ J, q.eval z ≠ 0)
include away

/-- **Linear relations are long.** Two that differ at no more than `s` parties are equal. -/
theorem eq_of_mem_dualWords (hξ : ξ ∈ dualWords J q s) (hζ : ζ ∈ dualWords J q s) (few : #K ≤ s)
    (differ : ∀ z ∈ J, ξ z ≠ ζ z → z ∈ K) : ξ = ζ := by
  rw [mem_dualWords] at hξ hζ
  ext z
  by_cases hz : z ∈ J
  · exact sub_eq_zero.1 <| (hξ.2.sub hζ.2).eq_zero_of_light (fun y hy _ ne => differ y hy (sub_ne_zero.1 ne))
      (by omega) hz (away z hz)
  · rw [hξ.1 z hz, hζ.1 z hz]

/-- The entries in `K` determine the relation, so a sum over the relations is at most a sum over all entries there. -/
theorem sum_dualWords_le (nonneg : ∀ z a, 0 ≤ w z a) (few : #(J \ K) ≤ s) :
    ∑ ξ ∈ dualWords J q s, ∏ z ∈ K, w z (ξ z) ≤ ∏ z ∈ K, ∑ a, w z a := by
  let restrict (ξ : ZMod p → ZMod p) (z : ZMod p) := if z ∈ K then ξ z else 0
  have injective : Set.InjOn restrict (dualWords J q s) := fun ξ hξ ζ hζ same =>
    eq_of_mem_dualWords away hξ hζ few fun z hz ne =>
      mem_sdiff.2 ⟨hz, fun mem => ne (by simpa [restrict, mem] using congrFun same z)⟩
  calc _ = ∑ ξ ∈ (dualWords J q s).image restrict, ∏ z ∈ K, w z (ξ z) := by
        rw [sum_image injective]
        exact sum_congr rfl fun ξ _ => prod_congr rfl fun z hz => by simp only [restrict, ite_eq_left hz]
    _ ≤ ∑ ξ ∈ vectorsOn K, ∏ z ∈ K, w z (ξ z) :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun ξ _ => mem_vectorsOn.2 fun z hz => ite_eq_right hz)
          fun _ _ _ => prod_nonneg fun z _ => nonneg z _
    _ = _ := (prod_sum_eq_sum_vectorsOn K w).symm

end ShamirLeakage
