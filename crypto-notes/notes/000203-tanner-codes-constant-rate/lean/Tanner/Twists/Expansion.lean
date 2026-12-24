import Tanner.Twists.Covering

/-!
# The group expands (Corollary B.5)

The group is a connected covering of itself. So a set that nearly fills every left `U`-coset that it meets nearly fills
the group, and unions of left `H`-cosets of two different kinds are nearly independent.
-/

noncomputable section

namespace Tanner.Twists
open Finset

variable {F : Type} [Field F] {m : ℕ} {θ : ℝ} {O X X' : Set (group F m)}

variable (F m) in
/-- The group as a covering of itself. -/
def Covering.self : Covering (Set.univ : Set (group F m)) (group F m) where
  base g := g
  Adj := SameCoset
  base_mem _ := trivial
  equivalence := equivalence_sameCoset
  project h := h
  lift _ h := ⟨_, h, rfl⟩
  closed _ h := h

theorem Covering.connected_self : (Covering.self F m).Connected := fun g g' => by
  obtain ⟨h, rfl⟩ : ∃ h, g * h = g' := ⟨g⁻¹ * g', mul_inv_cancel_left g g'⟩
  induction h using group_induction with
  | one => rw [mul_one]
  | step h i x ih => exact ih.tail ⟨i, x, mul_assoc g h _⟩

variable [Fintype F]

theorem saturated_univ : Saturated 0 (Set.univ : Set (group F m)) := fun _ _ _ => by simp

/-- **Corollary B.5 (a).** A nonempty `θ`-saturated set has density at least `1 - 4 θ`. -/
theorem Saturated.large (hO : Saturated θ O) (hm : 2 ≤ m) (hq : 256 ≤ Fintype.card F) (nonempty : O.Nonempty) :
    (1 - 4 * θ) * Fintype.card (group F m) ≤ O.ncard :=
  (Covering.self F m).large_of_nearlyFills saturated_univ hm hq (by norm_num) Covering.connected_self nonempty fun i =>
    nearlyFills_along (fun _ _ _ h => u_injective (by omega) (mul_left_cancel h)) fun g hg => hO g hg i

/-- **Corollary B.5 (a).** A saturated set is connected, because each component contains more than half of the group. -/
theorem Saturated.connected (hO : Saturated θ O) (hm : 2 ≤ m) (hq : 256 ≤ Fintype.card F) (hθ : θ ≤ 1 / 100)
    {g g' : group F m} (hg : g ∈ O) (hg' : g' ∈ O) : JoinedIn O .univ g g' := by
  have part : ∀ p : Prop, Saturated θ {h | h ∈ O ∧ (JoinedIn O .univ g h ↔ p)} := fun p h ⟨mem, joined⟩ i => by
    refine (hO h mem i).trans (Nat.cast_le.2 (Set.ncard_le_ncard fun x hx => ⟨hx, Iff.trans ?_ joined⟩))
    exact ⟨(·.tail ⟨mem, i, trivial, (equivalence_sameCoset i).symm ⟨x, rfl⟩⟩), (·.tail ⟨hx, i, trivial, x, rfl⟩)⟩
  by_contra apart
  have inside := (part True).large hm hq ⟨g, hg, iff_true_intro .refl⟩
  have outside := (part False).large hm hq ⟨g', hg', iff_false_intro apart⟩
  have both := add_le_add inside outside
  rw [← Nat.cast_add, ← Set.ncard_union_eq (Set.disjoint_left.2 fun _ h h' => h'.2.1 (h.2.2 trivial))] at both
  replace both := both.trans (Nat.cast_le.2 ((Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card))
  have total : (0 : ℝ) < Fintype.card (group F m) := Nat.cast_pos.2 Fintype.card_pos
  linarith [mul_le_mul_of_nonneg_right hθ total.le]

omit [Fintype F] in
/-- A union of left cosets of `Hₖ` is a union of left cosets of the two `Uᵢ` in `Hₖ`. -/
theorem ind_mem_constantOn {i k : ZMod 3} (hi : i ≠ k) (hX : ∀ g ∈ X, ∀ x, g * heis m k x ∈ X) :
    ind X ∈ constantOn (SameCoset i) := by
  have step : ∀ g g', SameCoset i g g' → g ∈ X → g' ∈ X := by
    rintro g _ ⟨t, rfl⟩ hg
    obtain rfl | rfl := ne_iff_succ_or_succ_succ.1 hi
    · simpa only [u_add_one] using hX g hg _
    · simpa only [u_add_two] using hX g hg _
  exact fun g g' h =>
    Set.indicator_const_eq_indicator_const ⟨step g g' h, step g' g ((equivalence_sameCoset i).symm h)⟩

/-- **Corollary B.5 (b): mixing.** Here `σ = (4 / q) ^ (1 / 4)`, and both sides are multiplied by `|G|`. -/
theorem mixing (hm : 2 ≤ m) (hq : 256 ≤ Fintype.card F) {k k' : ZMod 3} (ne : k ≠ k')
    (hX : ∀ g ∈ X, ∀ x, g * heis m k x ∈ X) (hX' : ∀ g ∈ X', ∀ x, g * heis m k' x ∈ X') :
    ((X ∩ X').ncard : ℝ) ≤ X.ncard * X'.ncard / Fintype.card (group F m) +
      √(2 / √(Fintype.card F)) * √(X.ncard * X'.ncard) := by
  have total : (0 : ℝ) < Fintype.card (group F m) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, X.ncard / Fintype.card (group F m) = μ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : group F m → ℝ, ∀ g, f g = ind X g - μ := ⟨_, fun _ => rfl⟩
  have norm : ∑ g, f g ^ 2 = X.ncard * (1 - μ) := by
    simp only [hf, sum_sq_ind_sub, (div_eq_iff total.ne').1 hμ]
    ring
  have inner : ∑ g, f g * ind X' g = (X ∩ X').ncard - μ * X'.ncard := by
    simp only [hf, sub_mul, sum_sub_distrib, ← Set.inter_indicator_mul, mul_one, ← mul_sum, sum_ind]
  have bound : 2 / √(Fintype.card F) = 2 * linkBound F 0 := by simp [linkBound, div_eq_mul_inv]
  have nonneg : 0 ≤ linkBound F 0 := linkBound_nonneg le_rfl one_pos
  have small : linkBound F 0 ≤ 1 / 8 := linkBound_le hq (by norm_num)
  -- f is constant along two of the Uᵢ. By the gap it is far from the multiples of 1_X', which are constant along
  -- the third.
  have far : ∀ t : ℝ,
      0 ≤ X'.ncard * (t * t) + -2 * (∑ g, f g * ind X' g) * t + 2 * linkBound F 0 * X.ncard := fun t => by
    obtain ⟨c, gap⟩ := (Covering.self F m).spectral_gap saturated_univ hm hq (by norm_num) Covering.connected_self
      (ind X) (a := fun i g => if i = k then μ + t * ind X' g else ind X g) fun i g g' h => by
        by_cases hi : i = k
        · simp only [ite_eq_left hi, ind_mem_constantOn (hi ▸ ne) hX' g g' h]
        · simp only [ite_eq_right hi, ind_mem_constantOn hi hX g g' h]
    have expand : ∀ g, (ind X g - (μ + t * ind X' g)) ^ 2 =
        f g ^ 2 - 2 * t * (f g * ind X' g) + t * t * (ind X' g * ind X' g) := fun g => by rw [hf]; ring
    rw [Fintype.sum_eq_single k fun i hi => by simp [hi]] at gap
    simp only [ite_true, expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Set.inter_indicator_mul, mul_one,
      Set.inter_self, sum_ind, norm] at gap
    have variance := mul_le_mul_of_nonneg_left (hμ ▸ variance_le X c) (show 0 ≤ 1 - 2 * linkBound F 0 by linarith)
    have : 0 ≤ linkBound F 0 * (X.ncard * μ) := by rw [← hμ]; positivity
    linarith
  have discriminant := discrim_le_zero far
  rw [discrim] at discriminant
  rw [mul_div_right_comm, hμ, ← sub_le_iff_le_add', ← inner, bound, ← Real.sqrt_mul (by linarith)]
  exact Real.le_sqrt_of_sq_le (by linarith)

end Tanner.Twists
