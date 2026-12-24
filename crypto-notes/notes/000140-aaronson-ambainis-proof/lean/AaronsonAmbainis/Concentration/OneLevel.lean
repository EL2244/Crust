import AaronsonAmbainis.Concentration.Setting
import AaronsonAmbainis.Determinant

/-!
# Hard to get into, easy to fall out of

Lemma 6.2: the set of inputs above a level has a large boundary. The determinant lemma is applied in the cube of hybrids
of two random inputs, with the heavy coordinates of the low input as the shortcuts.

The proof is for the superlevel sets `{F ≥ θ}`. The form of the paper, with `{F > θ}`, follows at a slightly higher level.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset Function

variable {Ω : ProductSpace} {F : Ω → ℝ} {U W : Ω → Ω.Coord → ℝ} {L m θ τ : ℝ}

/-- `Bᵢ(θ)`: the probability that drawing coordinate `i` again takes `F` below the level `θ`. -/
def boundary (F : Ω → ℝ) (θ : ℝ) (i : Ω.Coord) : ℝ := exRedraw i fun x x' => if θ ≤ F x ∧ F x' < θ then 1 else 0

/-- The coordinates whose weight at `y` is above their cutoff. -/
def heavy (W : Ω → Ω.Coord → ℝ) (cutoff : Ω.Coord → ℝ) (y : Ω) : Finset Ω.Coord := {i | cutoff i < W y i}

/-- `x` is high, `y` is low, and the coordinates that are heavy at `y` carry little weight at `x`. -/
structure GoodPair (F : Ω → ℝ) (U W : Ω → Ω.Coord → ℝ) (cutoff : Ω.Coord → ℝ) (m θ τ : ℝ) (x y : Ω) : Prop where
  high : θ + τ ≤ F x
  low : IsLow F W m y
  apart : ∑ i ∈ heavy W cutoff y, U x i ≤ τ

/-! ## Step 1: large weights at `y` are small at `x` -/

/-- A weight is rarely far above its expectation. -/
theorem pr_heavy_le (nonneg : ∀ y i, 0 ≤ W y i) {c : ℝ} (hc : 0 < c) (i : Ω.Coord) :
    Ω.law.pr (fun y => c * expectedWeight W i < W y i) ≤ c⁻¹ := by
  obtain zero | pos := (Law.ex_nonneg Ω.law _ (nonneg · i)).eq_or_lt
  · refine (Law.pr_eq_zero_iff.2 fun y hy => ?_).trans_le (by positivity)
    simp [expectedWeight, ← zero, (Law.ex_eq_zero_iff _ (nonneg · i)).1 zero.symm y hy]
  · exact (Law.pr_gt_le _ (nonneg · i) (mul_pos hc pos)).trans_eq (by field_simp)

/-- A high input forms a good pair with a quarter of all inputs. -/
theorem FallsAndRises.many_good_pairs (h : FallsAndRises F U W L m) (hτ : 0 < τ) {x : Ω} (high : θ + τ ≤ F x) :
    1 / 4 ≤ Ω.law.pr (GoodPair F U W (4 * L / τ * expectedWeight W ·) m θ τ x) := by
  have hL := h.pos
  set overlap : Ω → ℝ := fun y => ∑ i ∈ heavy W (4 * L / τ * expectedWeight W ·) y, U x i with overlap_def
  have mean : Ω.law.ex overlap ≤ τ / 4 := calc
    _ = ∑ i, Ω.law.pr (fun y => 4 * L / τ * expectedWeight W i < W y i) * U x i := by
      simp only [overlap_def, heavy, sum_filter, Law.ex_sum, Law.ex_ite, mul_zero, add_zero]
    _ ≤ ∑ i, (4 * L / τ)⁻¹ * U x i := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (pr_heavy_le h.nonneg (by positivity) i) (h.fallWeights.nonneg x i)
    _ ≤ (4 * L / τ)⁻¹ * L := by rw [← mul_sum]; gcongr; exact h.fallWeights.sum_le x
    _ = τ / 4 := by field_simp
  have rarely : Ω.law.pr (τ < overlap ·) ≤ 1 / 4 :=
    (Law.pr_gt_le _ (φ := overlap) (fun y => sum_nonneg fun i _ => h.fallWeights.nonneg x i) hτ).trans
      (by rw [div_le_iff₀ hτ]; linarith)
  have split := Law.pr_le_add Ω.law (E := IsLow F W m) (F := GoodPair F U W (4 * L / τ * expectedWeight W ·) m θ τ x)
    (G := (τ < overlap ·)) fun y low => (le_or_gt (overlap y) τ).imp (GoodPair.mk high low) id
  linarith [h.half_low]

/-! ## Step 2: the cube of hybrids -/

theorem hybrid_antipode (x y : Ω) (s : Ω.Coord → Bool) : hybrid x y sᶜ = hybrid y x s := by
  funext i
  cases h : s i <;> simp [hybrid, h]

theorem hybrid_flip_one (x y : Ω) (s : Ω.Coord → Bool) (i : Ω.Coord) :
    hybrid x y (flipBits {i} s) = update (hybrid x y s) i (hybrid y x s i) := by
  funext j
  obtain rfl | h := eq_or_ne j i
  · cases h : s j <;> simp [hybrid, flipBits, h]
  · simp [hybrid, flipBits, h]

theorem changedWeight_hybrid_le {w : Ω.Coord → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : Ω) (s : Ω.Coord → Bool)
    (S : Finset Ω.Coord) : changedWeight w (hybrid x y s) (hybrid x y (flipBits S s)) ≤ ∑ i ∈ S, w i :=
  changedWeight_le_of_agree hw S fun i hi => by simp [hybrid, flipBits, hi]

open Classical in
/-- Among the hybrids of `x` and `y`, each good pair of antipodes accounts for boundary edges of total cost `θ - m`. -/
theorem FallsAndRises.count_in_hybrids (h : FallsAndRises F U W L m) (hτ : 0 < τ) {a : Ω.Coord → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x y : Ω) :
    ∑ s, (if GoodPair F U W a m θ τ (hybrid x y s) (hybrid y x s) then θ - m else 0) ≤
      ∑ s, ∑ i, a i * if θ ≤ F (hybrid x y s) ∧ F (update (hybrid x y s) i (hybrid y x s i)) < θ then 1 else 0 := by
  let A : Finset (Ω.Coord → Bool) := {s | θ ≤ F (hybrid x y s)}
  have mem_A {s} : s ∈ A ↔ θ ≤ F (hybrid x y s) := by simp [A]
  let κ (s) : ℝ := if GoodPair F U W a m θ τ (hybrid x y s) (hybrid y x s) then θ - m else 0
  have of_cheap {s} {S : Finset Ω.Coord} (cheap : ∑ j ∈ S, a j < κ s) :
      GoodPair F U W a m θ τ (hybrid x y s) (hybrid y x s) ∧ ∑ j ∈ S, a j < θ - m := by
    simp only [κ] at cheap
    split_ifs at cheap with good
    exacts [⟨good, cheap⟩, absurd cheap (sum_nonneg fun j _ => ha j).not_gt]
  -- (i) Flips of the shortcuts leave the high input above the level.
  have stays_in : ∀ s ∈ A, ∀ S, ∑ j ∈ S, a j < κ s → S ⊆ heavy W a (hybrid y x s) → flipBits S s ∈ A := by
    intro s _ S cheap inside
    have good := (of_cheap cheap).1
    have nonneg := h.fallWeights.nonneg (hybrid x y s)
    have fall := (h.fall _ _).trans (changedWeight_hybrid_le nonneg x y s S)
    have part := sum_le_sum_of_subset_of_nonneg inside fun i _ _ => nonneg i
    exact mem_A.2 (by linarith [good.high, good.apart])
  -- (ii) Cheap flips of the other coordinates leave the low input below it.
  have stays_out : ∀ s ∈ A, ∀ S, ∑ j ∈ S, a j < κ s → Disjoint S (heavy W a (hybrid y x s)) →
      flipBits S sᶜ ∉ A := by
    intro s _ S cheap outside reached
    obtain ⟨good, cheap⟩ := of_cheap cheap
    have rise := changedWeight_hybrid_le (h.nonneg (hybrid y x s)) x y sᶜ S
    rw [hybrid_antipode] at rise
    have light : ∑ i ∈ S, W (hybrid y x s) i ≤ ∑ i ∈ S, a i :=
      sum_le_sum fun i hi => by simpa [heavy] using disjoint_left.1 outside hi
    linarith [good.low (hybrid x y (flipBits S sᶜ)), mem_A.1 reached]
  calc ∑ s, κ s
      = ∑ s ∈ A, κ s :=
        (sum_subset (subset_univ A) fun s _ hs => ite_eq_right fun good => hs (mem_A.2 (by linarith [good.high]))).symm
    _ ≤ ∑ i, a i * (A.filter fun s => flipBits {i} s ∉ A).card := determinant_lemma _ A a _ κ ha stays_in stays_out
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, sum_boole]
      congr 3
      ext s
      simp [mem_A, hybrid_flip_one]

/-! ## Step 3: averaging -/

/-- An inequality that holds on average in every cube of hybrids holds on average for two independent inputs. -/
theorem ex_le_ex_of_hybrids {φ ψ : Ω → Ω → ℝ}
    (h : ∀ x y, ∑ s, φ (hybrid x y s) (hybrid y x s) ≤ ∑ s, ψ (hybrid x y s) (hybrid y x s)) :
    (Ω.law.ex fun x => Ω.law.ex (φ x)) ≤ Ω.law.ex fun x => Ω.law.ex (ψ x) := by
  have total := Law.ex_mono Ω.law fun x => Law.ex_mono Ω.law (h x)
  simp only [Law.ex_sum, ex_exchange, sum_const, nsmul_eq_mul] at total
  exact le_of_mul_le_mul_left total (Nat.cast_pos.2 univ_nonempty.card_pos)

/-- **Lemma 6.2**, for the sets `{F ≥ θ}`. -/
theorem FallsAndRises.one_level (h : FallsAndRises F U W L m) (hθ : m ≤ θ) (hτ : 0 < τ) :
    (θ - m) * Ω.law.pr (fun x => θ + τ ≤ F x) ≤ 16 * L / τ * ∑ i, expectedWeight W i * boundary F θ i := by
  classical
  let a (i) := 4 * L / τ * expectedWeight W i
  have ha (i) : 0 ≤ a i := mul_nonneg (by have := h.pos; positivity) (Law.ex_nonneg _ _ (h.nonneg · i))
  calc (θ - m) * Ω.law.pr (fun x => θ + τ ≤ F x)
      ≤ (θ - m) * Ω.law.ex fun x => 4 * Ω.law.pr (GoodPair F U W a m θ τ x) :=
        mul_le_mul_of_nonneg_left (Law.pr_le_ex _ (fun x => mul_nonneg (by norm_num) (Law.pr_nonneg _ _))
          fun x high => by linarith [h.many_good_pairs hτ high]) (sub_nonneg.2 hθ)
    _ = 4 * Ω.law.ex fun x => Ω.law.ex fun y => if GoodPair F U W a m θ τ x y then θ - m else 0 := by
        simp only [Law.ex_ite, mul_zero, add_zero, Law.ex_const_mul, Law.ex_mul_const]
        ring
    _ ≤ 4 * Ω.law.ex fun x => Ω.law.ex fun y => ∑ i, a i * if θ ≤ F x ∧ F (update x i (y i)) < θ then 1 else 0 :=
        mul_le_mul_of_nonneg_left (ex_le_ex_of_hybrids (h.count_in_hybrids hτ ha)) (by norm_num)
    _ = 4 * ∑ i, a i * boundary F θ i := by simp only [Law.ex_sum, Law.ex_const_mul, boundary, exRedraw, ← ex_coord]
    _ = _ := by simp only [a, mul_assoc, ← mul_sum]; ring

/-- `F` takes finitely many values, so none of them lies just above `θ`. -/
theorem exists_gap (F : Ω → ℝ) (θ : ℝ) : ∃ η > 0, ∀ η' > 0, η' ≤ η → ∀ x, θ + η' ≤ F x ↔ θ < F x := by
  obtain none | some := ({x | θ < F x} : Finset Ω).eq_empty_or_nonempty
  · refine ⟨1, one_pos, fun η' pos _ x => ⟨fun h => by linarith, fun h => ?_⟩⟩
    exact absurd (mem_filter.2 ⟨mem_univ x, h⟩) (none ▸ notMem_empty x)
  · obtain ⟨y, hy, least⟩ := exists_min_image _ F some
    refine ⟨F y - θ, sub_pos.2 (mem_filter.1 hy).2, fun η' pos le x => ⟨fun h => by linarith, fun h => ?_⟩⟩
    linarith [least x (mem_filter.2 ⟨mem_univ x, h⟩)]

/-- **Lemma 6.2**, for the sets `{F > θ}`. -/
theorem FallsAndRises.one_level_strict (h : FallsAndRises F U W L m) (hθ : m ≤ θ) (hτ : 0 < τ) :
    (θ - m) * Ω.law.pr (fun x => θ + τ < F x) ≤
      16 * L / τ * ∑ i, expectedWeight W i * exRedraw i fun x x' => if θ < F x ∧ F x' ≤ θ then 1 else 0 := by
  obtain ⟨η₁, pos₁, gap₁⟩ := exists_gap F θ
  obtain ⟨η₂, pos₂, gap₂⟩ := exists_gap F (θ + τ)
  have pos := lt_min pos₁ pos₂
  have level := h.one_level (θ := θ + min η₁ η₂) (by linarith) hτ
  simp only [boundary, add_right_comm θ _ τ, gap₂ _ pos (min_le_right _ _), ← not_le (a := θ + _),
    gap₁ _ pos (min_le_left _ _), not_lt] at level
  exact (mul_le_mul_of_nonneg_right (by linarith) (Law.pr_nonneg _ _)).trans level

end AaronsonAmbainis
