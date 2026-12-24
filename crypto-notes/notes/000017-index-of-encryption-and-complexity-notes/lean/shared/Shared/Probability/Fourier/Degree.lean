import Shared.Probability.Fourier.Cube

/-! # Degree, juntas and restrictions on the cube -/

noncomputable section

open Finset

namespace Cube

variable {ι ι' κ : Type*} {B B' : Type} [BitType B] [BitType B']

/-! ## Flipping a bit -/

section Flip
variable [DecidableEq ι]

theorem flipAt_eq_update (i : ι) (x : ι → B) : flipAt i x = Function.update x i (BitType.not (x i)) := rfl
@[simp] theorem flipAt_self (i : ι) (x : ι → B) : flipAt i x i = BitType.not (x i) := Function.update_self ..
theorem flipAt_of_ne {i j : ι} (h : j ≠ i) (x : ι → B) : flipAt i x j = x j := Function.update_of_ne h ..
@[simp] theorem flipAt_flipAt (i : ι) (x : ι → B) : flipAt i (flipAt i x) = x := by simp [flipAt_eq_update]
theorem chi_flipAt (S : Finset ι) (i : ι) (x : ι → B) : chi S (flipAt i x) = (if i ∈ S then -1 else 1) * chi S x := by
  rw [← prod_ite_eq' S i fun _ => (-1 : ℝ), chi, chi, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by by_cases h : j = i <;> simp [h, flipAt_of_ne]
end Flip

variable [Fintype ι] [Fintype ι'] [Finite B] [Nonempty B] [Finite B'] [Nonempty B'] {f g : (ι → B) → ℝ} {d e : ℕ}

theorem law_flipAt [DecidableEq ι] (i : ι) : law (flipAt i : (ι → B) → ι → B) = unif (ι → B) :=
  law_bijective (Function.Involutive.bijective (flipAt_flipAt i))
theorem coeff_comp_flipAt [DecidableEq ι] (f : (ι → B) → ℝ) (i : ι) (S : Finset ι) :
    coeff (fun x => f (flipAt i x)) S = (if i ∈ S then -1 else 1) * coeff f S := by
  rw [coeff, ← ex_unif_comp (law_flipAt i), coeff, ← Law.ex_const_mul]
  exact Law.ex_congr _ fun x => by rw [flipAt_flipAt, chi_flipAt, mul_left_comm]
/-- A function of the coordinates in `J` has coefficients only on subsets of `J`. -/
theorem coeff_eq_zero_of_dependsOn {J S : Finset ι} (h : ∀ x y, (∀ i ∈ J, x i = y i) → f x = f y) (hS : ¬S ⊆ J) :
    coeff f S = 0 := by
  classical
  obtain ⟨i, hi, hJ⟩ := not_subset.1 hS
  have flip := coeff_comp_flipAt f i S
  rw [funext fun x => h (flipAt i x) x fun j hj => flipAt_of_ne (ne_of_mem_of_not_mem hj hJ) x, ite_eq_left hi] at flip
  change coeff f S = _ at flip
  linarith

/-! ## Degree -/

theorem DegreeLE.mono (h : DegreeLE f d) (le : d ≤ e) : DegreeLE f e := fun S hS => h S (le.trans_lt hS)
theorem DegreeLE.congr (h : DegreeLE f d) (eq : ∀ x, f x = g x) : DegreeLE g d := funext eq ▸ h
theorem degreeLE_of_dependsOn {J : Finset ι} (h : ∀ x y, (∀ i ∈ J, x i = y i) → f x = f y) (card : J.card ≤ d) :
    DegreeLE f d := fun _ hS => coeff_eq_zero_of_dependsOn h fun sub => not_le.2 hS ((card_le_card sub).trans card)
theorem degreeLE_card (f : (ι → B) → ℝ) : DegreeLE f (Fintype.card ι) := fun S h => absurd (card_le_univ S) (not_le.2 h)
theorem degreeLE_const (c : ℝ) (d : ℕ) : DegreeLE (fun _ : ι → B => c) d :=
  degreeLE_of_dependsOn (J := ∅) (fun _ _ _ => rfl) (Nat.zero_le d)
theorem degreeLE_apply (φ : B → ℝ) (i : ι) : DegreeLE (fun x : ι → B => φ (x i)) 1 :=
  degreeLE_of_dependsOn (J := {i}) (fun _ _ h => congrArg φ (h i (mem_singleton_self i))) (card_singleton i).le
theorem degreeLE_chi (S : Finset ι) : DegreeLE (fun x : ι → B => chi S x) S.card :=
  degreeLE_of_dependsOn (fun _ _ => chi_congr) le_rfl
theorem DegreeLE.add (hf : DegreeLE f d) (hg : DegreeLE g d) : DegreeLE (fun x => f x + g x) d :=
  fun S h => by rw [coeff_add, hf S h, hg S h, add_zero]
theorem DegreeLE.sub (hf : DegreeLE f d) (hg : DegreeLE g d) : DegreeLE (fun x => f x - g x) d :=
  fun S h => by rw [coeff_sub, hf S h, hg S h, sub_zero]
theorem DegreeLE.neg (hf : DegreeLE f d) : DegreeLE (fun x => -f x) d := fun S h => by rw [coeff_neg, hf S h, neg_zero]
theorem DegreeLE.const_mul (hf : DegreeLE f d) (c : ℝ) : DegreeLE (fun x => c * f x) d :=
  fun S h => by rw [coeff_const_mul, hf S h, mul_zero]
theorem DegreeLE.mul_const (hf : DegreeLE f d) (c : ℝ) : DegreeLE (fun x => f x * c) d :=
  (hf.const_mul c).congr fun _ => mul_comm _ _
theorem DegreeLE.div_const (hf : DegreeLE f d) (c : ℝ) : DegreeLE (fun x => f x / c) d :=
  (hf.mul_const c⁻¹).congr fun _ => (div_eq_mul_inv _ _).symm
theorem DegreeLE.sum {s : Finset κ} {f : κ → (ι → B) → ℝ} (h : ∀ k ∈ s, DegreeLE (f k) d) :
    DegreeLE (fun x => ∑ k ∈ s, f k x) d := fun S hS => (coeff_sum s f S).trans (sum_eq_zero fun k hk => h k hk S hS)
theorem DegreeLE.ex (μ : Law κ) {f : κ → (ι → B) → ℝ} (h : ∀ k ∈ μ.support, DegreeLE (f k) d) :
    DegreeLE (fun x => μ.ex fun k => f k x) d := by
  simp only [μ.ex_eq_sum_support]
  exact .sum fun k hk => (h k hk).const_mul _
/-- To bound the degree of a linear image of `f`, it is enough to treat the characters of low degree. -/
theorem DegreeLE.sum_coeff_mul (hf : DegreeLE f d) {g : Finset ι → (ι' → B') → ℝ}
    (hg : ∀ S : Finset ι, S.card ≤ d → DegreeLE (g S) e) : DegreeLE (fun x => ∑ S, coeff f S * g S x) e :=
  .sum fun S _ => (le_or_gt S.card d).elim (fun h => (hg S h).const_mul _)
    fun h => (degreeLE_const 0 e).congr fun x => by rw [hf S h, zero_mul]
theorem DegreeLE.mul (hf : DegreeLE f d) (hg : DegreeLE g e) : DegreeLE (fun x => f x * g x) (d + e) := by
  classical
  refine (hf.sum_coeff_mul fun S hS => hg.sum_coeff_mul (g := fun T (x : ι → B) => chi T x * chi S x) fun T hT =>
    degreeLE_of_dependsOn (J := S ∪ T) (fun x y h => ?_) ((card_union_le S T).trans (Nat.add_le_add hS hT))).congr
    fun x => ?_
  · exact congrArg₂ _ (chi_congr fun i hi => h i (mem_union_right _ hi)) (chi_congr fun i hi => h i (mem_union_left _ hi))
  · simp only [← mul_assoc, ← sum_mul, sum_coeff_mul_chi, mul_right_comm _ (g x)]
theorem DegreeLE.prod {s : Finset κ} {f : κ → (ι → B) → ℝ} {d : κ → ℕ} (h : ∀ k ∈ s, DegreeLE (f k) (d k)) :
    DegreeLE (fun x => ∏ k ∈ s, f k x) (∑ k ∈ s, d k) := by
  induction s using Finset.cons_induction with
  | empty => exact degreeLE_const 1 _
  | cons k s hk ih =>
    simp only [prod_cons, sum_cons]
    exact (h k (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem DegreeLE.pow (hf : DegreeLE f d) (n : ℕ) : DegreeLE (fun x => f x ^ n) (n * d) := by
  simpa using DegreeLE.prod (s := range n) fun _ _ => hf
/-- Substituting bits of degree `e` multiplies the degree by at most `e`. -/
theorem DegreeLE.comp (hf : DegreeLE f d) {g : (ι' → B') → ι → B} (hg : ∀ i, DegreeLE (fun x => bitSign (g x i)) e) :
    DegreeLE (fun x => f (g x)) (d * e) :=
  (hf.sum_coeff_mul (g := fun S x => chi S (g x)) fun S hS => (DegreeLE.prod (s := S) fun i _ => hg i).mono
    (by rw [sum_const]; exact Nat.mul_le_mul_right e hS)).congr fun x => sum_coeff_mul_chi f (g x)
/-- Fixing the coordinates outside `J` does not increase the degree. -/
theorem DegreeLE.restrict [DecidableEq ι] (hf : DegreeLE f d) (J : Finset ι) (z : ι → B) :
    DegreeLE (fun x : ι → B => f (J.piecewise x z)) d :=
  (hf.comp (e := 1) (g := fun x : ι → B => J.piecewise x z) fun i =>
    degreeLE_apply (fun b => bitSign (if i ∈ J then b else z i)) i).mono (mul_one d).le
theorem degreeLE_iff_exists_sum :
    DegreeLE f d ↔ ∃ c : Finset ι → ℝ, ∀ x, f x = ∑ S : Finset ι with S.card ≤ d, c S * chi S x := by
  refine ⟨fun h => ⟨coeff f, fun x => ?_⟩, fun ⟨c, h⟩ => ?_⟩
  · rw [← sum_coeff_mul_chi f x, sum_filter]
    exact sum_congr rfl fun S _ => by split_ifs with hS; exacts [rfl, by rw [h S (not_le.1 hS), zero_mul]]
  · exact (DegreeLE.sum fun S hS => ((degreeLE_chi S).mono (mem_filter.1 hS).2).const_mul (c S)).congr fun x => (h x).symm

/-! ## Bounded independence -/

/-- Two laws that agree on the characters of low degree agree on the polynomials of low degree. -/
theorem DegreeLE.ex_eq_ex (hf : DegreeLE f d) {μ ν : Law (ι → B)}
    (h : ∀ S : Finset ι, S.card ≤ d → (μ.ex fun x => chi S x) = ν.ex fun x => chi S x) : μ.ex f = ν.ex f := by
  rw [ex_eq_sum_coeff μ, ex_eq_sum_coeff ν]
  exact sum_congr rfl fun S _ => (le_or_gt S.card d).elim (fun le => by rw [h S le]) fun lt => by simp [hf S lt]
theorem unif_map_restrict (S : Finset ι) : ((unif (ι → B)).map fun x (i : S) => x i) = unif (S → B) := by
  rw [unif_fun, unif_fun]
  exact Law.pi_map_comp _ Subtype.val_injective
/-- A `d`-wise uniform law fools the polynomials of degree `d` perfectly. -/
theorem _root_.Law.KWiseUniform.ex_eq_of_degreeLE {μ : Law (ι → B)} (h : μ.KWiseUniform d) (hf : DegreeLE f d) :
    μ.ex f = (unif (ι → B)).ex f := hf.ex_eq_ex fun S hS => by
  have := congrArg (·.ex fun y : S → B => ∏ i, bitSign (y i)) ((h S hS).trans (unif_map_restrict S).symm)
  simp only [chi, ← prod_coe_sort S]
  exact this
/-- A law is `d`-wise uniform exactly when every parity of at most `d` bits is unbiased. -/
theorem kWiseUniform_iff {μ : Law (ι → B)} :
    μ.KWiseUniform d ↔ ∀ S : Finset ι, S.Nonempty → S.card ≤ d → (μ.ex fun x => chi S x) = 0 := by
  classical
  refine ⟨fun h S ne le => ?_, fun h J hJ => ?_⟩
  · rw [h.ex_eq_of_degreeLE ((degreeLE_chi S).mono le), ex_chi, ite_eq_right ne.ne_empty]
  · rw [← unif_map_restrict]
    refine Law.ext' fun φ => (degreeLE_of_dependsOn (f := fun x : ι → B => φ fun i : J => x i)
      (fun x y e => congrArg φ (funext fun i => e i i.2)) hJ).ex_eq_ex fun S hS => ?_
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp
    · rw [h S ne hS, ex_chi, ite_eq_right ne.ne_empty]

/-! ## Parts of the expansion -/

/-- The part of the Fourier expansion of `f` on the sets in `F`. -/
def part (F : Finset (Finset ι)) (f : (ι → B) → ℝ) (x : ι → B) : ℝ := ∑ S ∈ F, coeff f S * chi S x

theorem coeff_part [DecidableEq ι] (F : Finset (Finset ι)) (f : (ι → B) → ℝ) (S : Finset ι) :
    coeff (part F f) S = if S ∈ F then coeff f S else 0 := by
  unfold part
  simp [coeff_sum, coeff_const_mul, coeff_chi]
theorem degreeLE_part {F : Finset (Finset ι)} (h : ∀ S ∈ F, S.card ≤ d) (f : (ι → B) → ℝ) : DegreeLE (part F f) d :=
  .sum fun S hS => ((degreeLE_chi S).mono (h S hS)).const_mul _
theorem ex_mul_part (F : Finset (Finset ι)) (f g : (ι → B) → ℝ) :
    ((unif (ι → B)).ex fun x => g x * part F f x) = ∑ S ∈ F, coeff f S * coeff g S := by
  simp only [part, mul_sum, mul_left_comm (g _), Law.ex_sum, Law.ex_const_mul]
  rfl
theorem ex_part_sq (F : Finset (Finset ι)) (f : (ι → B) → ℝ) :
    ((unif (ι → B)).ex fun x => part F f x ^ 2) = ∑ S ∈ F, coeff f S ^ 2 := by
  classical
  simp only [sq, ex_mul_part]
  exact sum_congr rfl fun S hS => by rw [coeff_part, ite_eq_left hS]
theorem ex_sub_part_sq [DecidableEq ι] (F : Finset (Finset ι)) (f : (ι → B) → ℝ) :
    ((unif (ι → B)).ex fun x => (f x - part F f x) ^ 2) = ∑ S ∈ Fᶜ, coeff f S ^ 2 := by
  rw [← ex_part_sq]
  exact Law.ex_congr _ fun x => by rw [← sum_coeff_mul_chi f x, ← sum_add_sum_compl F, part, add_sub_cancel_left, part]
theorem levelWeight_nonneg (f : (ι → B) → ℝ) (k : ℕ) : 0 ≤ levelWeight f k := sum_nonneg fun _ _ => sq_nonneg _
theorem levelL1_nonneg (f : (ι → B) → ℝ) (k : ℕ) : 0 ≤ levelL1 f k := sum_nonneg fun _ _ => abs_nonneg _
/-- A sum over all sets, taken level by level. -/
theorem sum_levels (c : Finset ι → ℝ) :
    ∑ k ∈ range (Fintype.card ι + 1), ∑ S ∈ univ.powersetCard k, c S = ∑ S, c S := by
  rw [← card_univ, ← sum_powerset, powerset_univ]
theorem sum_levelWeight (f : (ι → B) → ℝ) :
    ∑ k ∈ range (Fintype.card ι + 1), levelWeight f k = (unif (ι → B)).ex fun x => f x ^ 2 :=
  (sum_levels _).trans (parseval f)
theorem levelWeight_one (f : (ι → B) → ℝ) : levelWeight f 1 = ∑ i, coeff f {i} ^ 2 := by
  simp [levelWeight, powersetCard_one]
theorem levelL1_sq_le (f : (ι → B) → ℝ) (k : ℕ) : levelL1 f k ^ 2 ≤ (Fintype.card ι).choose k * levelWeight f k := by
  simpa [levelL1, levelWeight] using sq_sum_le_card_mul_sum_sq (s := univ.powersetCard k) (f := fun S => |coeff f S|)

/-! ## Restrictions -/

variable [DecidableEq ι]

/-- The coefficients of `f` with the coordinates outside `J` fixed to those of `z`. -/
theorem coeff_restrict (f : (ι → B) → ℝ) (J S : Finset ι) (z : ι → B) :
    coeff (fun x : ι → B => f (J.piecewise x z)) S = ∑ T : Finset ι with T ∩ J = S, coeff f T * chi (T \ J) z := by
  have split (x : ι → B) : f (J.piecewise x z) = ∑ T, coeff f T * chi (T \ J) z * chi (T ∩ J) x := by
    refine (sum_coeff_mul_chi f _).symm.trans (sum_congr rfl fun T _ => ?_)
    rw [← chi_inter_mul_chi_sdiff T J,
      chi_congr (S := T ∩ J) (x := J.piecewise x z) (y := x) fun i hi => ite_eq_left (mem_inter.1 hi).2,
      chi_congr (S := T \ J) (x := J.piecewise x z) (y := z) fun i hi => ite_eq_right (mem_sdiff.1 hi).2]
    ring
  simp only [split, coeff_sum, coeff_const_mul, coeff_chi, sum_filter, mul_ite, mul_one, mul_zero]
theorem coeff_restrict_eq_chi_mul_part (f : (ι → B) → ℝ) (J S : Finset ι) (z : ι → B) :
    coeff (fun x : ι → B => f (J.piecewise x z)) S = chi S z * part {T | T ∩ J = S} f z := by
  rw [coeff_restrict, part, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [← chi_inter_mul_chi_sdiff T J z, (mem_filter.1 hT).2, mul_left_comm, ← mul_assoc (chi S z), chi_mul_self, one_mul]
theorem ex_coeff_restrict (f : (ι → B) → ℝ) (J S : Finset ι) :
    ((unif (ι → B)).ex fun z => coeff (fun x : ι → B => f (J.piecewise x z)) S) = if S ⊆ J then coeff f S else 0 := by
  simp only [coeff_restrict_eq_chi_mul_part, mul_comm (chi S _)]
  exact (coeff_part _ f S).trans (by simp)
theorem ex_coeff_restrict_sq (f : (ι → B) → ℝ) (J S : Finset ι) :
    ((unif (ι → B)).ex fun z => coeff (fun x : ι → B => f (J.piecewise x z)) S ^ 2) =
      ∑ T : Finset ι with T ∩ J = S, coeff f T ^ 2 := by
  simp only [coeff_restrict_eq_chi_mul_part, mul_pow, chi_sq, one_mul, ex_part_sq]

end Cube
