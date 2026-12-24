import AaronsonAmbainis.Basics.Redrawing
import Shared.Probability.Events

/-!
# Weights for falling and weights for rising

The weights of a high input matter only because they limit how far the function can fall, and those of a low input only
because they limit how far it can rise. Display (6.1) of the paper keeps the two apart.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset Function

variable {Ω : ProductSpace} {f : Ω → ℝ} {W : Ω → Ω.Coord → ℝ} {w : Ω.Coord → ℝ} {L m ε : ℝ}

/-! ## The weight of a change -/

theorem changedWeight_le_of_agree (hw : ∀ i, 0 ≤ w i) {x z : Ω} (S : Finset Ω.Coord) (agree : ∀ i ∉ S, x i = z i) :
    changedWeight w x z ≤ ∑ i ∈ S, w i := by
  rw [changedWeight, ← sum_subset (subset_univ S) fun i _ hi => ite_eq_left (agree i hi)]
  exact sum_le_sum fun i _ => by split_ifs; exacts [hw i, le_rfl]

theorem changedWeight_update_le (hw : ∀ i, 0 ≤ w i) (x : Ω) (i : Ω.Coord) (v : Ω.Value i) :
    changedWeight w x (update x i v) ≤ w i := by
  simpa using changedWeight_le_of_agree hw (x := x) (z := update x i v) {i} fun j hj =>
    (update_of_ne (by simpa using hj) _ _).symm

theorem changedWeight_triangle (hw : ∀ i, 0 ≤ w i) (x y z : Ω) :
    changedWeight w x z ≤ changedWeight w x y + changedWeight w y z := by
  simp only [changedWeight, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := hw i
  split_ifs <;> simp_all

theorem AreWeights.sum_expectedWeight_le (h : AreWeights W L) : ∑ i, expectedWeight W i ≤ L :=
  (Law.ex_sum _ _ fun i x => W x i).ge.trans (Law.ex_le_const _ h.sum_le)

/-! ## Medians -/

theorem exists_median (f : Ω → ℝ) : ∃ x, IsMedian f (f x) := by
  have : Nonempty Ω := Ω.law.nonempty
  obtain ⟨top, -, le_top⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨x, hx, least⟩ := exists_min_image {x : Ω | 1 / 2 ≤ Ω.law.pr fun z => f z ≤ f x} f
    ⟨top, mem_filter.2 ⟨mem_univ _, by rw [Law.pr_eq_one _ fun z => le_top z (mem_univ z)]; norm_num⟩⟩
  refine ⟨x, (mem_filter.1 hx).2, le_of_not_gt fun few => ?_⟩
  have many : 1 / 2 ≤ Ω.law.pr fun z => ¬f x ≤ f z := by rw [Law.pr_not]; linarith
  obtain ⟨z, hz⟩ := Law.exists_of_pr_pos _ (one_half_pos.trans_le many)
  obtain ⟨y, hy, greatest⟩ := exists_max_image {y : Ω | ¬f x ≤ f y} f ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  exact (mem_filter.1 hy).2 <| least y <| mem_filter.2
    ⟨mem_univ _, many.trans (Law.pr_mono _ fun z hz => greatest z (mem_filter.2 ⟨mem_univ _, hz⟩))⟩

/-! ## Turning a function upside down -/

theorem IsMedian.const_sub (h : IsMedian f m) (c : ℝ) : IsMedian (fun x => c - f x) (c - m) :=
  ⟨by simpa only [sub_le_sub_iff_left] using h.above, by simpa only [sub_le_sub_iff_left] using h.below⟩

theorem IsCertificate.const_sub (h : IsCertificate f W L) (c : ℝ) : IsCertificate (fun x => c - f x) W L :=
  ⟨h.toAreWeights, fun x z => by rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact h.change_le x z⟩

/-- The lower tail of `f` is the upper tail of `c - f`. -/
theorem two_tails {k : ℕ} (c : ℝ) (upper : Ω.law.pr (fun x => m + ε < f x) ≤ 1 / 2 ^ k)
    (lower : Ω.law.pr (fun x => c - m + ε < c - f x) ≤ 1 / 2 ^ k) : Ω.law.pr (fun x => ε < |f x - m|) ≤ 2 / 2 ^ k := by
  refine (Law.pr_le_add _ fun x hx => ?_).trans ((add_le_add upper lower).trans_eq (by ring))
  exact (lt_abs.1 hx).imp (fun _ => by linarith) fun _ => by linarith

/-! ## The setting -/

/-- `y` is a low input: starting from it, `F` gets above `m` only by as much as the weight of the changes. -/
def IsLow (F : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (m : ℝ) (y : Ω) : Prop := ∀ z, F z ≤ m + changedWeight (W y) y z

/-- **Display (6.1).** The weights `U` limit how fast `F` falls from any input, and the weights `W` limit how fast it rises
above `m` from half of the inputs. -/
structure FallsAndRises (F : Ω → ℝ) (U W : Ω → Ω.Coord → ℝ) (L m : ℝ) : Prop where
  pos : 0 < L
  fallWeights : AreWeights U L
  fall : ∀ x z, F x - F z ≤ changedWeight (U x) x z
  nonneg : ∀ y i, 0 ≤ W y i
  half_low : 1 / 2 ≤ Ω.law.pr (IsLow F W m)

/-- A certificate serves for both systems of weights. -/
theorem IsCertificate.fallsAndRises (h : IsCertificate f W L) (hL : 0 < L) (median : IsMedian f m) :
    FallsAndRises f W W L m where
  pos := hL
  fallWeights := h.toAreWeights
  fall x z := by linarith [(abs_le.1 (h.change_le x z)).1]
  nonneg := h.nonneg
  half_low := median.below.trans (Law.pr_mono _ fun y hy z => by linarith [(abs_le.1 (h.change_le y z)).2])

end AaronsonAmbainis
