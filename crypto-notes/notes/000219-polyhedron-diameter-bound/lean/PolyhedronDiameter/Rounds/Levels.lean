import PolyhedronDiameter.Containers

/-!
# Levels (Definition 8.1)

A partition into levels is a function `level : V → ℕ`. At the top scale every complex of rank `d` is small, and at the
bottom scale a small complex has few elements in its support. A set inside which the complex is small at the next lower
scale may move down.
-/

noncomputable section
namespace PolyhedronDiameter
open Finset Real

variable {V : Type*} [Fintype V] {K L : Family V} {level : V → ℕ} {ρ ε q : ℝ} {r d : ℕ}

local notation "n" => (Fintype.card V : ℝ)

/-- The scale h_j of level `j`. -/
def scale (V : Type*) [Fintype V] (q : ℝ) (j : ℕ) : ℝ := q ^ j / Fintype.card V

theorem scale_pos [Nonempty V] (hq : 1 ≤ q) (j : ℕ) : 0 < scale V q j :=
  div_pos (pow_pos (one_pos.trans_le hq) j) (Nat.cast_pos.2 Fintype.card_pos)

theorem scale_succ (q : ℝ) (j : ℕ) : scale V q (j + 1) = q * scale V q j := by rw [scale, scale, pow_succ', mul_div_assoc]

theorem scale_mul_card [Nonempty V] (q : ℝ) (j : ℕ) : scale V q j * n = q ^ j :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The set W_j of the elements of level `j`. -/
def atLevel (level : V → ℕ) (j : ℕ) : Finset V := {x | level x = j}

@[simp] theorem mem_atLevel {x : V} {j : ℕ} : x ∈ atLevel level j ↔ level x = j := by simp [atLevel]

/-- The potential of one element of level `j`. Moving down at least halves it. -/
def height (j : ℕ) : ℝ := if j = 0 then 0 else 2 ^ j

/-- The *potential* Π. -/
def potential (level : V → ℕ) : ℝ := ∑ x, height (level x)

variable [DecidableEq V]

/-- `K` is *ε-small* for a partition into the levels 0, …, `r`. -/
structure Small (ε q : ℝ) (r : ℕ) (K : Family V) (level : V → ℕ) : Prop where
  le_top : ∀ x, level x ≤ r
  inside : ∀ j, SmallInside ε (scale V q j) K (atLevel level j)

theorem IsComplex.smallInside_empty (hK : IsComplex K) {h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 ≤ h) : SmallInside ρ h K ∅ :=
  (hK.Φ_le_card ∅ hh).trans (by simpa using mul_nonneg (mul_nonneg hρ hh) (Nat.cast_nonneg (Fintype.card V)))

/-- The partition after each set `A j` has moved from level `j + 1` to level `j`. -/
def moveDown (level : V → ℕ) (A : ℕ → Finset V) (x : V) : ℕ := if x ∈ A (level x - 1) then level x - 1 else level x

variable [Nonempty V]

theorem Small.mono (small : Small ε q r K level) (hL : IsComplex L) (le : L ⊆ K) (hq : 1 ≤ q) : Small ε q r L level :=
  ⟨small.le_top, fun j => (hL.Φ_mono le (weightOn_nonneg _ (scale_pos hq j).le)).trans (small.inside j)⟩

/-- **The start.** A complex of rank at most `d` is small when all elements are at the top level. -/
theorem IsComplex.small_at_top (hK : IsComplex K) (rank : RankAtMost K d) (pos : 0 < ρ) (le : ρ ≤ 1) (hq : 1 ≤ q)
    (top : 2 * d * ℓ ρ / ρ ≤ q ^ r) : Small ρ q r K fun _ => r := by
  refine ⟨fun _ => le_rfl, fun j => ?_⟩
  have hh := (scale_pos (V := V) hq j).le
  obtain rfl | ne := eq_or_ne r j
  · have count := Z_le_of_rank (K := K) (k := d) (θ := ρ / 4) (fun T hT => Nat.cast_le.2 (rank T hT)) hh
      (by linarith) (by linarith)
    rw [← log_le_iff_le_exp (hK.Z_pos fun _ => hh), one_div_div, ← ℓ, mul_assoc, scale_mul_card] at count
    rw [div_le_iff₀ pos] at top
    rw [SmallInside, Φ, show weightOn (atLevel (fun _ : V => r) r) (scale V q r) = fun _ => scale V q r by
      ext; simp [weightOn_apply], mul_assoc, scale_mul_card]
    linarith [mul_pos pos (pow_pos (one_pos.trans_le hq) r)]
  · rw [show atLevel (fun _ : V => r) j = ∅ by ext; simp [ne]]
    exact hK.smallInside_empty pos.le hh

/-- **Moving down.** The bound for the elements that arrive at a level is added to the bound for those already there. -/
theorem Small.moveDown (small : Small ε q r K level) (hK : IsComplex K) (hρ : 0 ≤ ρ) (hq : 1 ≤ q) {A : ℕ → Finset V}
    (scarce : ∀ j < r, SmallInside ρ (scale V q j) K (A j)) : Small (ε + ρ) q r K (moveDown level A) := by
  refine ⟨fun x => ?_, fun j => ?_⟩
  · have := small.le_top x
    unfold PolyhedronDiameter.moveDown
    split_ifs <;> omega
  have hh := (scale_pos (V := V) hq j).le
  have arriving : SmallInside ρ (scale V q j) K (if j < r then A j else ∅) := by
    split_ifs with hj
    exacts [scarce j hj, hK.smallInside_empty hρ hh]
  rw [SmallInside, add_mul, add_mul]
  refine (hK.Φ_le_add (fun x hx => ?_) hh).trans (add_le_add (small.inside j) arriving)
  have := small.le_top x
  simp only [mem_union, mem_atLevel, PolyhedronDiameter.moveDown] at hx ⊢
  grind

/-- At the bottom scale even the faces with one element count, so a small complex has few of them. -/
theorem SmallInside.card_support_le {W : Finset V} (small : SmallInside ε (scale V q 0) K W) (hK : IsComplex K) :
    #(support K ∩ W) ≤ 2 * ε * n := by
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have nonneg : 0 ≤ #(support K ∩ W) / n := div_nonneg (Nat.cast_nonneg _) hn.le
  have le_one : #(support K ∩ W) / n ≤ 1 := (div_le_one hn).2 (Nat.cast_le.2 (card_le_univ _))
  rw [SmallInside, mul_assoc, scale_mul_card, scale, pow_zero, mul_one] at small
  have count : 1 + #(support K ∩ W) / n ≤ Z K (weightOn W (1 / n)) := by
    refine le_trans (le_of_eq ?_) (Z_mono (K := insert ∅ ((support K).image singleton))
      (insert_subset hK.empty_mem (image_subset_iff.2 fun _ => mem_support.1)) (weightOn_nonneg W (one_div_pos.2 hn).le))
    rw [Z, sum_insert (by simp), sum_image fun _ _ _ _ e => singleton_injective e]
    simp only [prod_empty, prod_singleton, weightOn_apply, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one_div]
  suffices #(support K ∩ W) / n ≤ 2 * ε by rwa [div_le_iff₀ hn] at this
  generalize #(support K ∩ W) / n = a at *
  have half := (le_log_one_add_of_nonneg nonneg).trans ((log_le_log (by linarith) count).trans small)
  have hε : 0 ≤ ε := le_trans (by positivity) half
  linarith [(div_le_iff₀ (by linarith)).1 half, mul_le_mul_of_nonneg_left le_one hε]

/-- **The support.** Few of its elements have level 0, and each of the others contributes at least 2 to the potential. -/
theorem Small.card_support_le (small : Small ε q r K level) (hK : IsComplex K) :
    #(support K) ≤ 2 * ε * n + potential level / 2 := by
  have above : 2 * #(support K \ atLevel level 0) ≤ potential level := by
    rw [← sum_weightOn]
    refine sum_le_sum fun x _ => ?_
    by_cases bottom : level x = 0
    · simp [weightOn_apply, height, bottom]
    · have := le_self_pow₀ (one_le_two (α := ℝ)) bottom
      rw [weightOn_apply, height, ite_eq_right bottom]
      split_ifs <;> linarith
  rw [← card_inter_add_card_sdiff (support K) (atLevel level 0), Nat.cast_add]
  linarith [(small.inside 0).card_support_le hK]

end PolyhedronDiameter
