import AaronsonAmbainis.Certificates
import AaronsonAmbainis.DisjointSupports.Monomials
import AaronsonAmbainis.Statements.DisjointSupports

/-!
# A certificate for one function meets every maximal monomial of the other

Step 2 of the proof of Theorem 9.1.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset
open scoped Real

variable {Ω : ProductSpace} {U V : Type} [AddCommGroup U] [AddCommGroup V] {a : Ω → U} {b : Ω → V} {C : Subcube Ω}
  {A : ℕ}

/-- `w` puts a weight in `[0, 1]` on each free coordinate of `C`. -/
structure Subcube.IsWeighting (C : Subcube Ω) (w : Ω.Coord → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  le_one : ∀ i, w i ≤ 1
  fixed : ∀ i ∉ C.free, w i = 0

/-- At some point of `C`, every change that makes `a` vanish has weight at least `1`. -/
structure CertifiesNonzero (a : Ω → U) (C : Subcube Ω) (w : Ω.Coord → ℝ) : Prop extends C.IsWeighting w where
  far : ∃ x, C.Contains x ∧ ∀ z, C.Contains z → a z = 0 → 1 ≤ changedWeight w x z

/-- Inequality (9.2): if `a` and `b` have disjoint supports, every maximal monomial of `b` has weight at least `1`. -/
theorem CertifiesNonzero.covers {w : Ω.Coord → ℝ} (h : CertifiesNonzero a C w) (disjoint : ∀ x, a x = 0 ∨ b x = 0)
    {S : Finset Ω.Coord} (hS : InMonomial b C S) : ∃ F, S ⊆ F ∧ InMonomial b C F ∧ 1 ≤ ∑ i ∈ F, w i := by
  obtain ⟨F, hSF, hF, maximal⟩ := hS.exists_maximal
  obtain ⟨x, hx, far⟩ := h.far
  obtain ⟨z, hz, nonzero, outside⟩ := hF.exists_nonzero maximal hx
  refine ⟨F, hSF, hF, (far z hz ((disjoint z).resolve_right nonzero)).trans ?_⟩
  rw [changedWeight, ← sum_subset (subset_univ F) fun i _ hi => ite_eq_left (outside i hi).symm]
  exact sum_le_sum fun i _ => by split_ifs; exacts [h.nonneg i, le_rfl]

/-- Weights can be capped at `1`, and removed from the fixed coordinates. -/
theorem certifiesNonzero_capped {w : Ω.Coord → ℝ} (nonneg : ∀ i, 0 ≤ w i) {x : Ω} (hx : C.Contains x)
    (far : ∀ z, C.Contains z → a z = 0 → 1 ≤ changedWeight w x z) :
    CertifiesNonzero a C fun i => if i ∈ C.free then min (w i) 1 else 0 where
  nonneg i := by split_ifs <;> simp [nonneg i]
  le_one i := by split_ifs <;> simp
  fixed i hi := ite_eq_right hi
  far := by
    refine ⟨x, hx, fun z hz zero => ?_⟩
    have free (i) (h : x i ≠ z i) : i ∈ C.free := by_contra fun hi => h ((hx i hi).trans (hz i hi).symm)
    by_cases large : ∃ i, x i ≠ z i ∧ 1 ≤ w i
    · obtain ⟨i, changed, large⟩ := large
      refine le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_univ i))
      · simp [changed, free i changed, large]
      · beta_reduce
        split_ifs <;> simp [nonneg j]
    · refine (far z hz zero).trans (sum_le_sum fun i _ => ?_)
      by_cases changed : x i = z i
      · simp [changed]
      · simp [changed, free i changed, (not_le.1 fun h => large ⟨i, changed, h⟩).le]

/-- A nonzero function with vector values has a real component of the same degree, scaled to have maximum `1`. -/
theorem exists_normalized [Module ℝ U] (degree : DegreeAtMost A a) {y : Ω} (nonzero : a y ≠ 0) :
    ∃ p : Ω → ℝ, DegreeAtMost A p ∧ (∀ z, |p z| ≤ 1) ∧ (∀ z, a z = 0 → p z = 0) ∧ ∃ x, p x = 1 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ nonzero
  obtain ⟨x, -, largest⟩ := exists_max_image univ (fun x : Ω => |φ (a x)|) ⟨y, mem_univ y⟩
  have pos : 0 < |φ (a x)| := (abs_pos.2 hφ).trans_le (largest y (mem_univ y))
  refine ⟨fun z => φ (a z) / φ (a x), degree.map (φ · / φ (a x)) fun _ _ => by simp [add_div], fun z => ?_,
    fun z zero => by simp [zero], x, div_self (abs_pos.1 pos)⟩
  rw [abs_div, div_le_one pos]
  exact largest z (mem_univ z)

/-- The weights for parts (a) and (b) are a fractional certificate at a point where `a` is largest. -/
theorem exists_certifiesNonzero [Module ℝ U] (degree : DegreeAtMost A a) {y : Ω} (hy : C.Contains y)
    (nonzero : a y ≠ 0) : ∃ w, CertifiesNonzero a C w ∧ ∑ i, w i ≤ π ^ 2 * A ^ 2 / 2 := by
  have fill_eq {z : Ω} (hz : C.Contains z) : C.fill z = z :=
    funext fun i => ite_eq_left_iff.2 fun hi => (hz i hi).symm
  obtain ⟨p, degree_p, bounded, zero_p, x, top⟩ :=
    exists_normalized (degree.restrict C) (y := y) (by rwa [fill_eq hy])
  obtain ⟨w, nonneg, total, rise⟩ := exists_rise_weights ((degree_p.const_sub 1).map (1 / 2 * ·) (mul_add _))
    (fun z => by have := abs_le.1 (bounded z); constructor <;> linarith [this.1, this.2]) x
  have nonneg' (i) : 0 ≤ 2 * w i := by linarith [nonneg i]
  refine ⟨_, certifiesNonzero_capped nonneg' (x := C.fill x) (fun i hi => ite_eq_right hi) fun z hz zero => ?_, ?_⟩
  · have same : C.fill (C.free.piecewise z x) = z := funext fun i => by
      by_cases hi : i ∈ C.free <;> simp [Subcube.fill, hi, hz i]
    have half := rise (C.free.piecewise z x)
    rw [top, zero_p _ (by rwa [same])] at half
    calc 1 ≤ 2 * changedWeight w x (C.free.piecewise z x) := by linarith
      _ = _ := by
        rw [changedWeight, mul_sum]
        exact sum_congr rfl fun i _ => by by_cases hi : i ∈ C.free <;> simp [Subcube.fill, hi, hz i]
  · calc _ ≤ ∑ i, 2 * w i := sum_le_sum fun i _ => by split_ifs; exacts [min_le_left _ _, nonneg' i]
      _ ≤ _ := by rw [← mul_sum]; linarith

/-- The weights for part (c) are `1` on an ordinary certificate and `0` elsewhere. -/
theorem SupportIsUnionOfSubcubes.exists_certifiesNonzero (h : SupportIsUnionOfSubcubes A a) {x : Ω} (hx : C.Contains x)
    (nonzero : a x ≠ 0) : ∃ Q : Finset Ω.Coord, CertifiesNonzero a C (fun i => if i ∈ Q then 1 else 0) ∧ Q.card ≤ A := by
  obtain ⟨S, small, certificate⟩ := h x nonzero
  refine ⟨S ∩ C.free, ⟨⟨fun i => by split_ifs <;> simp, fun i => by split_ifs <;> simp, fun i hi => by simp [hi]⟩,
    x, hx, fun z hz zero => ?_⟩, (card_le_card inter_subset_left).trans small⟩
  obtain ⟨i, hi, changed⟩ : ∃ i ∈ S, z i ≠ x i := by
    by_contra! same
    exact certificate z same zero
  have free : i ∈ C.free := by_contra fun hi => changed ((hz i hi).trans (hx i hi).symm)
  refine le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_univ i))
  · simp [changed.symm, hi, free]
  · positivity

end AaronsonAmbainis
