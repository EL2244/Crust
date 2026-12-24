import LovaszSchrijver.Cells.Arrays
import LovaszSchrijver.Cells.Tame

/-!
# Arrays and their marks are a tame pair

This is Lemma 4.4, and a bound on the tail that we use in place of its moment. The idea is to look at something halfway
between the arrays and the marks: a part of each array that contains the marked entry, without saying which entry that is.
Given such a part, the arrays and the marks are independent.

The positions of an array form a plane, and our parts are the lines through the mark in one of three directions. Given the
marks, the three parts are independent, because the lines meet only in the mark. Given the arrays, any two parts are
independent, because two lines in different directions always meet in exactly one point.

Let `u` be a function of the arrays and `v` one of the marks, and let `uₐ` and `vₐ` be their averages given the part in
direction `a`. If `u * v` increases neither marginal, these facts show that each of the seven quantities

    u v / (uₐ vₐ),        v³ u₀ u₁ u₂,        u² vₐ v_b

has mean at most 1. But `(u v)¹²` is a product of just eleven of them, with repetition. So `u v` is rarely large,
however many arrays there are and however large they are.
-/

noncomputable section

namespace LSLowerBound.Arrays
variable {J Z S : Type} [AddCommGroup Z]

/-! ## Lines -/

/-- A horizontal, vertical or diagonal step in each array. -/
def step : Fin 3 → (J → Z) → J → Z × Z
  | 0, t, j => (t j, 0)
  | 1, t, j => (0, t j)
  | 2, t, j => (t j, t j)

theorem step_add (d : Fin 3) (s t : J → Z) : step d (s + t) = step d s + step d t := by
  funext j; fin_cases d <;> simp [step]

@[simp] theorem step_zero (d : Fin 3) : step d (0 : J → Z) = 0 := by
  funext j; fin_cases d <;> rfl

/-- Different directions have only the zero step in common. -/
theorem eq_zero_of_step_eq {d e : Fin 3} (hde : d ≠ e) {s t : J → Z} {j : J} (h : step d s j = step e t j) :
    s j = 0 ∧ t j = 0 ∧ step d s j = 0 := by
  fin_cases d <;> fin_cases e <;> simp_all [step, Prod.ext_iff] <;> grind

/-- The positions on the lines through the marks in direction `d`. -/
def line (d : Fin 3) (i : J → Z × Z) : Set (J × (Z × Z)) := {p | ∃ t, p ∈ point (i + step d t)}

theorem point_subset_line (d : Fin 3) (i : J → Z × Z) : point i ⊆ line d i := fun _ h => ⟨0, by simpa using h⟩

theorem mem_point_of_mem_lines {d e : Fin 3} (hde : d ≠ e) {i : J → Z × Z} {p : J × (Z × Z)} :
    p ∈ line d i → p ∈ line e i → p ∈ point i := by
  rintro ⟨s, (hs : i p.1 + step d s p.1 = p.2)⟩ ⟨t, (ht : i p.1 + step e t p.1 = p.2)⟩
  rwa [(eq_zero_of_step_eq hde (add_left_cancel (hs.trans ht.symm))).2.2, add_zero] at hs

variable [Finite J] [Finite Z]

/-- Two directions give coordinates on the plane. -/
theorem bijective_step_add_step {d e : Fin 3} (hde : d ≠ e) :
    Function.Bijective fun t : (J → Z) × (J → Z) => step d t.1 + step e t.2 := by
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, (Nat.card_congr (Equiv.arrowProdEquivProdArrow J _ _)).symm⟩
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  obtain ⟨x, rfl⟩ : ∃ x, s = s' + x := ⟨s - s', by simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, t' = y + t := ⟨t' - t, by simp⟩
  have same : step d x = step e y := by simpa [step_add, add_assoc] using h
  have zero (j) := eq_zero_of_step_eq hde (congrFun same j)
  ext j <;> simp [zero]

/-! ## Sliding the marks along a line -/

/-- The average of `w` as the marks slide in direction `d`. -/
def slide (d : Fin 3) (w : (J → Z × Z) → ℝ) (i : J → Z × Z) : ℝ := (unif (J → Z)).ex fun t => w (i + step d t)

theorem slide_add_step (d : Fin 3) (w : (J → Z × Z) → ℝ) (i : J → Z × Z) (s : J → Z) :
    slide d w (i + step d s) = slide d w i := by
  simpa only [slide, step_add, add_assoc] using ex_unif_comp (law_add_left s) fun t => w (i + step d t)

theorem slide_pos (d : Fin 3) {w : (J → Z × Z) → ℝ} (hw : ∀ i, 0 ≤ w i) {i : J → Z × Z} (h : 0 < w i) :
    0 < slide d w i :=
  lt_of_lt_of_le (mul_pos (Law.mass_pos (mem_support_unif 0)) (by simpa using h)) (Law.mass_mul_le_ex _ (fun _ => hw _) 0)

theorem ex_slide (d : Fin 3) (w : (J → Z × Z) → ℝ) : (unif (J → Z × Z)).ex (slide d w) = (unif (J → Z × Z)).ex w :=
  (Law.ex_comm ..).trans <| (Law.ex_congr _ fun t => ex_unif_comp (law_add_right (step d t)) w).trans (Law.ex_const ..)

/-- The lines in two directions are independent. -/
theorem ex_slide_mul_slide {d e : Fin 3} (hde : d ≠ e) (w : (J → Z × Z) → ℝ) :
    ((unif (J → Z × Z)).ex fun i => slide d w i * slide e w i) = (unif (J → Z × Z)).ex w ^ 2 := by
  have coordinates {d e : Fin 3} (hde : d ≠ e) (w : (J → Z × Z) → ℝ) : (unif (J → Z × Z)).ex w =
      (unif (J → Z)).ex fun s => (unif (J → Z)).ex fun t => w (step d s + step e t) := by
    rw [← ex_unif_comp (law_bijective (bijective_step_add_step hde)), ex_unif_pair]
  have split (s t) : slide d w (step d s + step e t) * slide e w (step d s + step e t) =
      slide d w (step e t) * slide e w (step d s) := by rw [slide_add_step, add_comm, slide_add_step]
  rw [coordinates hde, sq]
  simp only [split, Law.ex_mul_const, Law.ex_const_mul]
  exact congrArg₂ _ (coordinates hde.symm w).symm (coordinates hde w).symm

/-! ## The seven means -/

variable [Finite S] [Nonempty S]

/-- The mean over uniform indices and uniform arrays. -/
def mean (F : (J → Z × Z) → (J × (Z × Z) → S) → ℝ) : ℝ :=
  (unif (J → Z × Z)).ex fun i => (unif (J × (Z × Z) → S)).ex fun a => F i a

variable (u : (J × (Z × Z) → S) → ℝ) (v : (J → (Z × Z) × S) → ℝ)

/-- Given the entries on a line, the arrays and the marks are independent. -/
theorem mean_one_line (d : Fin 3) (hv : ∀ m, 0 ≤ v m) :
    (mean fun i a => v (marked i a) / slide d (fun i => v (marked i a)) i / keep (line d i) u a * u a) ≤ 1 := calc
  _ ≤ mean fun i a => v (marked i a) / slide d (fun i => v (marked i a)) i := Law.ex_mono _ fun i => by
    have on_line : DependsOn (fun a => v (marked i a) / slide d (fun i => v (marked i a)) i / keep (line d i) u a)
        (line d i) := fun a b h => by
      dsimp only
      congrm ?_ / ?_ / ?_
      · exact (dependsOn_marked i v).mono (point_subset_line d i) h
      · exact Law.ex_congr _ fun t => dependsOn_marked _ v fun p hp => h p ⟨t, hp⟩
      · exact dependsOn_keep _ u h
    rw [← ex_mul_keep on_line]
    refine Law.ex_mono _ fun a => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_of_le_one_right (div_nonneg (hv _) (Law.ex_nonneg _ _ fun _ => hv _)) (div_self_le_one _)
  _ ≤ 1 := by
    refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun a => ?_)
    refine (ex_slide d _).symm.trans_le (Law.ex_le_const _ fun i => ?_)
    rw [slide]
    simp only [slide_add_step, Law.ex_div_const]
    exact div_self_le_one _

/-- Given the arrays, two lines are independent. -/
theorem mean_two_lines {d e : Fin 3} (hde : d ≠ e) (hu : ∀ a, 0 ≤ u a) (hv : ∀ m, 0 ≤ v m)
    (shrinks : ∀ g : (J × (Z × Z) → S) → ℝ, (∀ a, 0 ≤ g a) →
      (mean fun i a => g a * (u a * v (marked i a))) ≤ mean fun _ a => g a) :
    (mean fun i a => u a ^ 2 * (slide d (fun i => v (marked i a)) i * slide e (fun i => v (marked i a)) i)) ≤ 1 := by
  -- The moments of the density of the arrays decrease.
  have moment (n : ℕ) := shrinks (fun a => (u a * (unif (J → Z × Z)).ex fun i => v (marked i a)) ^ n) fun a =>
    pow_nonneg (mul_nonneg (hu a) (Law.ex_nonneg _ _ fun _ => hv _)) n
  have comm (F : (J → Z × Z) → (J × (Z × Z) → S) → ℝ) : mean F = _ := Law.ex_comm ..
  simp only [comm, Law.ex_const_mul, Law.ex_const, ← pow_succ] at moment
  simp only [comm, Law.ex_const_mul, ex_slide_mul_slide hde, ← mul_pow]
  exact (moment 1).trans ((moment 0).trans (by simp))

/-- Given the marks, the three lines are independent. -/
theorem mean_three_lines (hu : ∀ a, 0 ≤ u a) (hv : ∀ m, 0 ≤ v m)
    (shrinks : ∀ g : (J → (Z × Z) × S) → ℝ, (∀ m, 0 ≤ g m) →
      (mean fun i a => g (marked i a) * (u a * v (marked i a))) ≤ mean fun i a => g (marked i a)) :
    (mean fun i a => v (marked i a) ^ 3 * (keep (line 0 i) u a * keep (line 1 i) u a * keep (line 2 i) u a)) ≤ 1 := by
  have independent (i a) : keep (point i) (fun a => keep (line 0 i) u a * keep (line 1 i) u a * keep (line 2 i) u a) a =
      (planted (marked i a)).ex u ^ 3 := by
    have two : DependsOn (fun a => keep (line 0 i) u a * keep (line 1 i) u a) (line 0 i ∪ line 1 i) := fun _ _ h =>
      congrArg₂ _ ((dependsOn_keep _ u).mono Set.subset_union_left h) ((dependsOn_keep _ u).mono Set.subset_union_right h)
    rw [keep_mul two (dependsOn_keep _ u) fun p hp =>
        hp.elim (mem_point_of_mem_lines (by decide)) (mem_point_of_mem_lines (by decide)),
      keep_mul (dependsOn_keep _ u) (dependsOn_keep _ u) fun p => mem_point_of_mem_lines (by decide)]
    simp only [keep_keep (point_subset_line _ i), ex_planted_marked]
    ring
  -- The moments of the density of the marks decrease.
  let density (m) := v m * (planted m).ex u
  have moment (n : ℕ) : (mean fun i a => density (marked i a) ^ (n + 1)) ≤ mean fun i a => density (marked i a) ^ n := by
    refine le_of_eq_of_le (Law.ex_congr _ fun i => ?_)
      (shrinks (density · ^ n) fun m => pow_nonneg (mul_nonneg (hv m) (Law.ex_nonneg _ _ hu)) n)
    refine Eq.trans (Law.ex_congr _ fun a => ?_)
      ((ex_mul_keep (dependsOn_marked i fun m => density m ^ n * v m) u).trans (Law.ex_congr _ fun a => by ring))
    rw [← ex_planted_marked, mul_assoc]
    exact pow_succ ..
  refine le_of_eq_of_le (Law.ex_congr _ fun i => ?_) ((moment 2).trans ((moment 1).trans ((moment 0).trans (by simp [mean]))))
  rw [← ex_mul_keep (dependsOn_marked i (v · ^ 3))]
  simp only [independent, ← mul_pow, density]

/-- Since `(u v)¹²` is a product of eleven of the seven quantities, their sum is much larger than `u v` where that is large. -/
theorem le_sum_of_seven {u v T : ℝ} {U V : Fin 3 → ℝ} (hu : 0 < u) (hv : 0 < v) (hU : ∀ d, 0 < U d) (hV : ∀ d, 0 < V d)
    (large : T ^ 11 < u * v) :
    u * v * T ≤ v / V 0 / U 0 * u + v / V 1 / U 1 * u + v / V 2 / U 2 * u +
      u ^ 2 * (V 0 * V 1) + u ^ 2 * (V 0 * V 2) + u ^ 2 * (V 1 * V 2) + v ^ 3 * (U 0 * U 1 * U 2) := by
  have := hU 0; have := hU 1; have := hU 2; have := hV 0; have := hV 1; have := hV 2
  have product_le {a b c d e f g : ℝ} (_ : 0 < a) (_ : 0 < b) (_ : 0 < c) (_ : 0 < d) (_ : 0 < e) (_ : 0 < f) (_ : 0 < g) :
      (a * b * c * g) ^ 2 * (d * e * f) ≤ (a + b + c + d + e + f + g) ^ 11 := by
    generalize hs : a + b + c + d + e + f + g = s
    have : 0 < s := by linarith
    rw [show s ^ 11 = (s * s * s * s) ^ 2 * (s * s * s) by ring]
    gcongr <;> linarith
  refine le_of_pow_le_pow_left₀ (n := 11) (by decide) (by positivity) ?_
  refine le_trans ?_ (product_le (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity))
  calc (u * v * T) ^ 11 ≤ (u * v) ^ 11 * (u * v) := by rw [mul_pow (u * v)]; gcongr
    _ = _ := by field_simp

/-- The geometric mean of eleven numbers, four of them repeated, is at most their arithmetic mean. -/
theorem rpow_le_mean_of_eleven {a b c g d e f : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : 0 ≤ c) (_ : 0 ≤ g) (_ : 0 ≤ d) (_ : 0 ≤ e)
    (_ : 0 ≤ f) : ((a * b * c * g) ^ 2 * (d * e * f)) ^ (1 / 11 : ℝ) ≤ (2 * (a + b + c + g) + (d + e + f)) / 11 := by
  have nonneg (i) (_ : i ∈ Finset.univ) : 0 ≤ ![a, a, b, b, c, c, g, g, d, e, f] i := by fin_cases i <;> assumption
  have := Real.geom_mean_le_arith_mean_weighted _ (fun _ => 1 / 11) _ (fun _ _ => by norm_num) (by simp) nonneg
  rw [Real.finset_prod_rpow _ _ nonneg] at this
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero,
    Fin.sum_univ_zero] at this
  convert this using 1
  · congr 1; ring
  · ring

/-- **Lemma 4.4**, in the common form of its first step. The later files use the bound on the tail below. -/
theorem moment_marked (hu : ∀ a, 0 ≤ u a) (hv : ∀ m, 0 ≤ v m)
    (arrays : ∀ a, u a * ((unif (J → Z × Z)).ex fun i => v (marked i a)) ≤ 1) (marks : ∀ m, v m * (planted m).ex u ≤ 1) :
    (mean fun i a => (u a * v (marked i a)) ^ (12 / 11 : ℝ)) ≤ 1 := by
  have one (d) := mean_one_line u v d hv
  have two {d e} (hde : d ≠ e) := mean_two_lines u v hde hu hv fun g hg => by
    simp only [mean]
    rw [Law.ex_comm]
    simp only [Law.ex_const_mul, Law.ex_const]
    exact Law.ex_mono _ fun a => mul_le_of_le_one_right (hg a) (arrays a)
  have three := mean_three_lines u v hu hv fun g hg => by
    simp only [mean]
    rw [← ex_planted fun m a => g m * (u a * v m), ← ex_planted fun m _ => g m]
    simp only [Law.ex_const_mul, Law.ex_mul_const, Law.ex_const]
    exact Law.ex_mono _ fun m => mul_le_of_le_one_right (hg m) ((mul_comm ..).trans_le (marks m))
  have eleven := div_le_div_of_nonneg_right (c := 11) (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (one 0) (one 1)) (one 2)) three) zero_le_two)
    (add_le_add (add_le_add (@two 0 1 (by decide)) (@two 0 2 (by decide))) (@two 1 2 (by decide)))) (by norm_num)
  simp only [mean, ← Law.ex_add, ← Law.ex_const_mul, ← Law.ex_div_const] at eleven
  refine le_trans (Law.ex_mono _ fun i => Law.ex_mono _ fun a => ?_) (eleven.trans (by norm_num))
  have U (d) : 0 ≤ keep (line d i) u a := Law.ex_nonneg _ _ fun _ => hu _
  have V (d) : 0 ≤ slide d (fun i => v (marked i a)) i := Law.ex_nonneg _ _ fun _ => hv _
  have := U 0; have := U 1; have := U 2; have := V 0; have := V 1; have := V 2; have := hu a; have := hv (marked i a)
  dsimp only
  rcases (mul_nonneg (hu a) (hv (marked i a))).eq_or_lt with zero | pos
  · rw [← zero, Real.zero_rpow (by norm_num)]
    positivity
  have u_pos := pos_of_mul_pos_left pos (hv _)
  have v_pos := pos_of_mul_pos_right pos (hu _)
  have U (d) : keep (line d i) u a ≠ 0 := (keep_pos _ hu u_pos).ne'
  have V (d) : slide d (fun i => v (marked i a)) i ≠ 0 := (slide_pos (w := fun i => v (marked i a)) d (fun _ => hv _) v_pos).ne'
  refine le_of_eq_of_le ?_ (rpow_le_mean_of_eleven (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity))
  rw [show (12 / 11 : ℝ) = (12 : ℕ) * (1 / 11) by norm_num, Real.rpow_natCast_mul pos.le]
  congr 1
  have := U 0; have := U 1; have := U 2; have := V 0; have := V 1; have := V 2
  field_simp

variable (J Z S) in
/-- **Arrays and their marks are a tame pair.** -/
theorem tame_marked :
    Tame ((unif (J → Z × Z)).bind fun i => (unif (J × (Z × Z) → S)).map fun a => (a, marked i a)) := by
  intro u v hu hv arrays marks T hT
  have one (d) := mean_one_line u v d hv
  have two {d e} (hde : d ≠ e) := mean_two_lines u v hde hu hv arrays
  have seven := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (one 0) (one 1)) (one 2))
    (@two 0 1 (by decide))) (@two 0 2 (by decide))) (@two 1 2 (by decide))) (mean_three_lines u v hu hv marks)
  simp only [mean, ← Law.ex_add] at seven
  rw [le_div_iff₀ hT, ← Law.ex_mul_const, Law.ex_bind]
  refine le_trans (Law.ex_mono _ fun i => ?_) (seven.trans (by norm_num))
  rw [Law.ex_map]
  refine Law.ex_mono _ fun a => ?_
  have := hu a; have := hv (marked i a)
  dsimp only
  split_ifs with large
  · have pos : 0 < u a * v (marked i a) := (pow_pos hT 11).trans large
    have u_pos := pos_of_mul_pos_left pos (hv _)
    have v_pos := pos_of_mul_pos_right pos (hu _)
    exact le_sum_of_seven (U := fun d => keep (line d i) u a) (V := fun d => slide d (fun i => v (marked i a)) i)
      u_pos v_pos (fun _ => keep_pos _ hu u_pos) (fun d => slide_pos d (fun _ => hv _) v_pos) large
  · have U (d) : 0 ≤ keep (line d i) u a := Law.ex_nonneg _ _ fun _ => hu _
    have V (d) : 0 ≤ slide d (fun i => v (marked i a)) i := Law.ex_nonneg _ _ fun _ => hv _
    have := U 0; have := U 1; have := U 2; have := V 0; have := V 1; have := V 2
    rw [zero_mul]
    positivity

end LSLowerBound.Arrays
