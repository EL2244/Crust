import PermutedCodes.Definitions
import PermutedCodes.FunctionField.Genus
import Shared.Algebra.Codes.Basic

/-!
# The dual distance of a one-point code

The evaluation code of `L(D P)` has dual distance at least `D + 2 - 2 g`. The paper quotes the Riemann–Roch theorem for
this. We use the argument of Feng and Rao, which needs only Riemann's inequality.

A nonzero parity check does not hold for all functions with a pole only at `P`. Let `w > D` be the least pole order at
which it fails. All but at most `g` of the numbers `s ≤ w` are pole orders of functions `f s`, so there are at least
`w + 1 - 2 g` pairs `f s`, `f (w - s)`. The matrix of the values of the check on the products `f s' * f (w - s)` is
triangular and has no zero on its diagonal. But its rank is at most the weight of the check.
-/

noncomputable section

namespace PermutedCodes

open Finset Module

variable {K : Type} [Field K] {N : ℕ}

/-- The rank of a matrix with entries `∑ i, u s i * v t i * h i` is at most the weight of `h`. -/
private theorem card_le_weight_of_triangular [DecidableEq K] (h : Fin N → K) (S : Finset ℕ) (u v : ℕ → Fin N → K)
    (diagonal : ∀ s ∈ S, (u s * v s) ⬝ᵥ h ≠ 0) (above : ∀ s ∈ S, ∀ t ∈ S, s < t → (u s * v t) ⬝ᵥ h = 0) :
    #S ≤ hammingNorm h := by
  let U : Matrix S (Fin N) K := .of fun s i => u s i
  let V : Matrix (Fin N) S K := .of fun i t => v t i
  let A := U * Matrix.diagonal h * V
  have entry (s t : S) : A s t = (u s * v t) ⬝ᵥ h :=
    Matrix.mul_apply.trans (sum_congr rfl fun i _ => by simp [U, V, mul_right_comm])
  have invertible : IsUnit A := by
    rw [A.isUnit_iff_isUnit_det, A.det_of_isLowerTriangular fun s t lt => (entry s t).trans (above s s.2 t t.2 lt)]
    exact (prod_ne_zero_iff.2 fun s _ => (entry s s).trans_ne (diagonal s s.2)).isUnit
  calc #S = A.rank := by simp [A.rank_of_isUnit invertible]
    _ ≤ (Matrix.diagonal h).rank := (Matrix.rank_mul_le_left _ V).trans (U.rank_mul_le_right _)
    _ = hammingNorm h := by rw [Matrix.rank_diagonal, Fintype.card_subtype, hammingNorm]

section PoleOrders

variable {F : Type} [Field F] [Algebra K F] {P : Place K F} {f g : F} {s t : ℤ}

/-- The only pole of `f` is at `P`, and has order exactly `s`. -/
private structure OnlyPole (P : Place K F) (f : F) (s : ℤ) : Prop where
  mem : f ∈ riemannRoch (Finsupp.single P s)
  ne_zero : f ≠ 0
  ord_eq : P.ord f = -s

private theorem OnlyPole.mul (hf : OnlyPole P f s) (hg : OnlyPole P g t) : OnlyPole P (f * g) (s + t) :=
  ⟨Finsupp.single_add P s t ▸ mul_mem_riemannRoch hf.mem hg.mem, mul_ne_zero hf.ne_zero hg.ne_zero,
    by rw [P.ord_mul hf.ne_zero hg.ne_zero, hf.ord_eq, hg.ord_eq, neg_add]⟩

private theorem mem_lower (hf : f ∈ riemannRoch (Finsupp.single P s)) (h : f ∈ P.atLeast (1 - s)) :
    f ∈ riemannRoch (Finsupp.single P (s - 1)) :=
  mem_riemannRoch.2 fun Q => by
    obtain rfl | ne := eq_or_ne P Q
    exacts [by rwa [Finsupp.single_eq_same, neg_sub], by simpa [ne] using mem_riemannRoch.1 hf Q]

variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]

/-- At a rational place, a multiple of `f` cancels the leading term of any pole of the same order. -/
private theorem OnlyPole.exists_cancel (rational : P.degree = 1) (hf : OnlyPole P f s)
    (hg : g ∈ riemannRoch (Finsupp.single P s)) : ∃ a : K, g - a • f ∈ riemannRoch (Finsupp.single P (s - 1)) := by
  obtain ⟨a, ha⟩ := P.exists_hasValue (f := f⁻¹ * g) rational <|
    (Place.mul_mem_iff (inv_ne_zero hf.ne_zero)).2 (by simpa [hf.ord_eq] using mem_riemannRoch.1 hg P)
  refine ⟨a, mem_lower (sub_mem hg (Submodule.smul_mem _ a hf.mem)) ?_⟩
  have := Place.mul_mem (P.mem_of_le_ord hf.ord_eq.ge) ha
  rwa [mul_sub, mul_inv_cancel_left₀ hf.ne_zero, mul_comm, ← Algebra.smul_def, neg_add_eq_sub] at this

open Classical in
/-- There are at least as many pole orders as dimensions. -/
private theorem finrank_le_card_orders (rational : P.degree = 1) (w : ℕ) :
    finrank K (riemannRoch (Finsupp.single P (w - 1))) ≤ #{s ∈ range w | ∃ f, OnlyPole P f (s : ℕ)} := by
  induction w with
  | zero => exact (Submodule.finrank_eq_zero.2 (riemannRoch_single_neg rational)).le
  | succ w ih =>
    rw [card_filter, sum_range_succ, ← card_filter, Nat.cast_succ, add_sub_cancel_right]
    split_ifs with new
    · have := finrank_riemannRoch_single_le rational (m := w - 1) (n := w) (by omega)
      omega
    · refine (Submodule.finrank_mono fun f hf => mem_lower hf (P.mem_atLeast.2 fun f0 => ?_)).trans ih
      have le := Place.le_ord (mem_riemannRoch.1 hf P) f0
      have ne : P.ord f ≠ -w := fun eq => new ⟨f, hf, f0, eq⟩
      rw [Finsupp.single_eq_same] at le
      omega

/-- At least `w + 1 - 2 g` numbers `s` are pole orders together with `w - s`. -/
private theorem exists_pairs {g : ℤ} (genus : GenusAtMost K F g) (rational : P.degree = 1) (w : ℕ) :
    ∃ S : Finset ℕ, w + 1 - 2 * g ≤ #S ∧ ∀ s : ℕ, ∃ f f', s ∈ S → OnlyPole P f s ∧ OnlyPole P f' (w - s) := by
  classical
  let S := {s ∈ range (w + 1) | ∃ f, OnlyPole P f (s : ℕ)}
  have le {s} (hs : s ∈ S) : s ≤ w := Nat.le_of_lt_succ (mem_range.1 (mem_filter.1 hs).1)
  refine ⟨S ∩ S.image (w - ·), ?_, fun s => ?_⟩
  · have many : _ ≤ (#S : ℤ) := (genus _).trans (Int.ofNat_le.2 (finrank_le_card_orders rational (w + 1)))
    have mirror : #(S.image (w - ·)) = #S := card_image_of_injOn fun s hs t ht => by have := le hs; have := le ht; grind
    have within : #(S ∪ S.image (w - ·)) ≤ #(range (w + 1)) :=
      card_le_card (union_subset (filter_subset _ _) (image_subset_iff.2 fun s _ => mem_range.2 (by omega)))
    have := card_union_add_card_inter S (S.image (w - ·))
    simp only [deg_single, rational, card_range] at many within
    omega
  · by_cases hs : s ∈ S ∩ S.image (w - ·)
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_inter.1 hs).2
      obtain ⟨f, hf⟩ := (mem_filter.1 (mem_inter.1 hs).1).2
      obtain ⟨f', hf'⟩ := (mem_filter.1 ht).2
      exact ⟨f, f', fun _ => ⟨hf, by rwa [Nat.cast_sub (le ht), sub_sub_cancel]⟩⟩
    · exact ⟨0, 0, fun h => absurd h hs⟩

end PoleOrders

namespace Curve

variable (X : Curve K N) {h : Fin N → K} {P : Place K X.F}

/-- The sum of the evaluation places. -/
private def points : Divisor K X.F := ∑ i, Finsupp.single (X.P i) 1

private theorem deg_points : deg X.points = N := by simp [points, X.rational]

private theorem points_apply (i : Fin N) : X.points (X.P i) = 1 := by
  classical simp [points, Finsupp.single_apply, X.distinct.eq_iff]

private theorem points_eq_zero (hP : ∀ i, X.P i ≠ P) : X.points P = 0 := by simp [points, hP]

/-- The word `h` is a parity check for the functions whose only pole is at `P` and has order at most `w`. -/
private def Checks (h : Fin N → K) (P : Place K X.F) (w : ℤ) : Prop :=
  ∀ f ∈ riemannRoch (Finsupp.single P w), ∀ c : Fin N → K, (∀ i, (X.P i).HasValue f (c i)) → c ⬝ᵥ h = 0

private theorem exists_word (other : ∀ i, X.P i ≠ P) (f : X.F) :
    ∃ c : Fin N → K, ∀ {w}, f ∈ riemannRoch (Finsupp.single P w) → ∀ i, (X.P i).HasValue f (c i) := by
  by_cases regular : ∀ i, f ∈ (X.P i).atLeast 0
  · choose c hc using fun i => (X.P i).exists_hasValue (X.rational i) (regular i)
    exact ⟨c, fun _ => hc⟩
  · exact ⟨0, fun hf => absurd (fun i => by simpa [other i] using mem_riemannRoch.1 hf (X.P i)) regular⟩

/-- With a pole of high order, a function can vanish at all the evaluation places but one. So every check fails in the
end. -/
private theorem exists_not_checks (rational : P.degree = 1) (other : ∀ i, X.P i ≠ P) (h0 : h ≠ 0) :
    ∃ w : ℕ, ¬ X.Checks h P w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  obtain ⟨d, hd⟩ := exists_one_more_pole K X.F
  obtain ⟨w, large⟩ : ∃ w : ℕ, d + N ≤ w := ⟨_, Int.self_le_toNat _⟩
  obtain ⟨f, hf, nonzero⟩ :=
    hd (Finsupp.single P (w : ℤ) - X.points) (by rw [map_sub, deg_single, rational, deg_points]; omega) (X.P i)
  have mem : f ∈ riemannRoch (Finsupp.single P w) := by
    refine riemannRoch_mono (fun Q => ?_) hf
    obtain ⟨j, rfl⟩ | hQ := exists_or_forall_not (X.P · = Q)
    · obtain rfl | ne := eq_or_ne i j <;> simp [points_apply, X.distinct.ne_iff, *]
    · simp [X.points_eq_zero hQ, hQ i]
  obtain ⟨c, hc⟩ := X.exists_word other f
  have zero (j) (ne : j ≠ i) : c j = 0 := (hc mem j).unique <| Place.hasValue_zero_iff.2 <| by
    simpa [other j, points_apply, X.distinct.ne ne] using mem_riemannRoch.1 hf (X.P j)
  refine ⟨w, fun checks => nonzero ?_⟩
  have := checks f mem c (hc mem)
  rw [dotProduct, Fintype.sum_eq_single i fun j ne => by rw [zero j ne, zero_mul]] at this
  simpa [other i, points_apply, (mul_eq_zero.1 this).resolve_right hi, Place.hasValue_zero_iff] using hc mem i

/-- **The bound of Feng and Rao.** A check that first fails at the pole order `w` has weight at least `w + 1 - 2 g`. -/
private theorem le_weight [DecidableEq K] {g : ℤ} (genus : GenusAtMost K X.F g) (rational : P.degree = 1)
    (other : ∀ i, X.P i ≠ P) {w : ℕ} (holds : X.Checks h P (w - 1)) (fails : ¬ X.Checks h P w) :
    w + 1 - 2 * g ≤ hammingNorm h := by
  choose word value using X.exists_word other
  obtain ⟨S, many, pairs⟩ := exists_pairs genus rational w
  choose f f' hf using pairs
  have product {s t} (hs : s ∈ S) (ht : t ∈ S) (i) : (X.P i).HasValue (f s * f' t) ((word (f s) * word (f' t)) i) :=
    (value _ (hf s hs).1.mem i).mul (value _ (hf t ht).2.mem i)
  refine many.trans (Int.ofNat_le.2 (card_le_weight_of_triangular h S (fun s => word (f s)) (fun s => word (f' s)) ?_ ?_))
  · -- If the check held for one function of pole order `w`, it would hold for all.
    refine fun s hs zero => fails fun u hu c hc => ?_
    obtain ⟨a, lower⟩ := (add_sub_cancel (s : ℤ) w ▸ (hf s hs).1.mul (hf s hs).2).exists_cancel rational hu
    have := holds _ lower (c - a • (word (f s) * word (f' s))) fun i => (hc i).sub ((product hs hs i).smul a)
    rwa [sub_dotProduct, smul_dotProduct, zero, smul_zero, sub_zero] at this
  · exact fun s hs t ht lt =>
      holds _ (riemannRoch_mono (Finsupp.single_mono (by omega)) ((hf s hs).1.mul (hf t ht).2).mem) _ (product hs ht)

/-- **The dual distance of the code of `L(D P)` is at least `D + 2 - 2 g`.** -/
theorem lt_dualDistance {C : LinearCode K (Fin N)} (hC : (C : Set (Fin N → K)) = X.code) {g D : ℤ}
    (genus : GenusAtMost K X.F g) {P : Place K X.F} (rational : P.degree = 1) (other : ∀ i, X.P i ≠ P)
    (hG : X.G = Finsupp.single P D) {d : ℕ} (hd : d ≤ D + 1 - 2 * g) : d < dualDistance C := by
  classical
  refine lt_of_lt_of_le (b := ((d + 1 : ℕ) : ℕ∞)) (by exact_mod_cast d.lt_succ_self)
    (LinearCode.le_minDist_iff.2 fun h hh h0 => ?_)
  have ends := X.exists_not_checks rational other h0
  obtain ⟨w, holds, fails⟩ : ∃ w : ℕ, X.Checks h P (w - 1) ∧ ¬ X.Checks h P w := by
    refine ⟨Nat.find ends, ?_, Nat.find_spec ends⟩
    rcases first : Nat.find ends with _ | w
    · intro f hf c hc
      obtain rfl : f = 0 := (riemannRoch_single_neg rational).le hf
      rw [show c = 0 from funext fun i => (hc i).unique (Place.hasValue_zero_iff.2 (zero_mem _)), zero_dotProduct]
    · simpa using Nat.find_min ends (m := w) (by omega)
  have late : D < w := not_le.1 fun le => fails fun f hf c hc =>
    hh c (hC.ge ⟨f, hG ▸ riemannRoch_mono (Finsupp.single_mono le) hf, hc⟩)
  have := X.le_weight genus rational other holds fails
  exact Nat.cast_le.2 (by omega)

/-- If the degree is below `N - 1`, then no codeword has weight 1. -/
theorem code_ne_top {C : LinearCode K (Fin N)} (hC : (C : Set (Fin N → K)) ⊆ X.code) (pos : 0 < N)
    (h : deg X.G + 1 < N) : C ≠ ⊤ := by
  rintro rfl
  have i : Fin N := ⟨0, pos⟩
  obtain ⟨f, hf, values⟩ := hC (Submodule.mem_top (x := Pi.single i 1))
  have mem : f ∈ riemannRoch (X.G - X.points + Finsupp.single (X.P i) 1) := mem_riemannRoch.2 fun Q => by
    obtain ⟨j, rfl⟩ | hQ := exists_or_forall_not (X.P · = Q)
    · obtain rfl | ne := eq_or_ne j i
      · simpa [X.disjoint, points_apply] using (values j).regular
      · simpa [X.disjoint, points_apply, X.distinct.ne ne, ne, Place.hasValue_zero_iff] using values j
    · simpa [X.points_eq_zero hQ, hQ i] using mem_riemannRoch.1 hf Q
  obtain rfl := eq_zero_of_deg_neg mem (by rw [map_add, map_sub, deg_points, deg_single, X.rational]; omega)
  simpa using (values i).unique (Place.hasValue_zero_iff.2 (zero_mem _))

end Curve

end PermutedCodes
