import DepthThree.Correlation
import Shared.LinearAlgebra.Estimates

/-!
# Splitting a narrow CNF at rare patterns (Section 8)

The solution set of a CNF of width `j` is split until no piece shows a rare pattern. Each piece is labelled by the
variables that were fixed on the way to it, and distinct pieces have distinct labels. The pieces with long labels are
negligible, those with short labels are few, and each of them is the closure of a small sample of its points.

All three counts of the paper come here from one generating function, `sum_pow_fixed_le`. So the number of pieces is
bounded by `(2ed/u)^u`, the usual estimate of the paper's sum of binomial coefficients.
-/

noncomputable section

namespace DepthThree

open Complexity Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j u N : ℕ} {Λ : ℝ}

/-! ## Patterns -/

/-- The point `x` shows the pattern `σ`. -/
def Shows (σ : Restriction ι) (x : ι → Bool) : Prop := ∀ i b, σ i = some b → x i = b

instance (σ : Restriction ι) : DecidablePred (Shows σ) := fun _ => inferInstanceAs (Decidable (∀ _ _, _))

/-- The variables that a pattern fixes. -/
def fixed (σ : Restriction ι) : Finset ι := {i | (σ i).isSome}

omit [DecidableEq ι] in
theorem dependsOn_shows (σ : Restriction ι) : DependsOn (Shows σ) (fixed σ) :=
  fun x y same => propext (forall₃_congr fun i b hi => by rw [same i (by simp [fixed, hi])])

omit [Fintype ι] [DecidableEq ι] in
theorem shows_andThen {σ τ : Restriction ι} {x : ι → Bool} (hσ : Shows σ x) (hτ : Shows τ x) (y : ι → Bool) :
    Shows (σ.andThen τ) y ↔ Shows σ y ∧ Shows τ y := by
  rw [Shows, Shows, Shows, ← forall_and]
  refine forall_congr' fun i => ?_
  have := hσ i
  have := hτ i
  unfold Restriction.andThen
  cases _ : σ i <;> cases _ : τ i <;> grind

theorem fixed_andThen (σ τ : Restriction ι) : fixed (σ.andThen τ) = fixed σ ∪ fixed τ := by
  ext i
  simp [fixed, Restriction.andThen]

theorem sum_pow_fixed_le (hd : Fintype.card ι = d) (pos : 0 < d) (u : ℕ) :
    ∑ σ : Restriction ι, (u / (2 * d) : ℝ) ^ #(fixed σ) ≤ exp 1 ^ u := by
  have : (0 : ℝ) < d := Nat.cast_pos.2 pos
  calc _ = ∏ _i : ι, ∑ o : Option Bool, if o.isSome then (u / (2 * d) : ℝ) else 1 := by
        rw [Fintype.prod_sum]
        exact sum_congr rfl fun σ _ => by rw [← prod_filter, prod_const, fixed]
    _ = (1 + u / d : ℝ) ^ d := by
        rw [prod_const, card_univ, hd, Fintype.sum_option, Fintype.sum_bool]
        refine congrArg (· ^ d) ?_
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_true, ite_false]
        field_simp
        ring
    _ ≤ exp (d * (u / d)) := one_add_pow_le_exp_mul (by linarith [show (0 : ℝ) ≤ u / d by positivity]) d
    _ = _ := by rw [mul_div_cancel₀ _ this.ne', ← exp_nat_mul, mul_one]

/-- There are few short patterns. -/
theorem card_short_le (hd : Fintype.card ι = d) (hu : 0 < u) (hud : u ≤ d) :
    #({σ | #(fixed σ) ≤ u} : Finset (Restriction ι)) ≤ (2 * exp 1 * d / u) ^ u := by
  have u0 : (0 : ℝ) < u := Nat.cast_pos.2 hu
  have le : (u : ℝ) ≤ d := Nat.cast_le.2 hud
  have d0 := u0.trans_le le
  have t0 : (0 : ℝ) < u / (2 * d) := by positivity
  rw [show 2 * exp 1 * d / u = exp 1 / (u / (2 * d)) by field_simp, div_pow, le_div_iff₀ (pow_pos t0 u), ← nsmul_eq_mul,
    ← sum_const]
  refine le_trans (sum_le_sum fun σ hσ => ?_)
    ((sum_le_univ_sum_of_nonneg fun _ => by positivity).trans (sum_pow_fixed_le hd (hu.trans_le hud) u))
  exact pow_le_pow_of_le_one t0.le ((div_le_one (by positivity)).2 (by linarith)) (mem_filter.1 hσ).2

/-- A loss of `4ed/u` for each fixed variable outweighs the number of long patterns. -/
theorem sum_long_le (hd : Fintype.card ι = d) (pos : 0 < d) (u : ℕ) :
    ∑ σ : Restriction ι with u < #(fixed σ), (4 * exp 1 * d / u)⁻¹ ^ #(fixed σ) ≤ (1 / 2) ^ u := by
  have : (0 : ℝ) < d := Nat.cast_pos.2 pos
  have one : 1 / (2 * exp 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [add_one_le_exp 1])
  calc _ ≤ ∑ σ : Restriction ι with u < #(fixed σ), (1 / (2 * exp 1)) ^ u * (u / (2 * d) : ℝ) ^ #(fixed σ) :=
        sum_le_sum fun σ hσ => by
          rw [inv_div, show u / (4 * exp 1 * d) = 1 / (2 * exp 1) * (u / (2 * d)) by field_simp; ring, mul_pow]
          grw [pow_le_pow_of_le_one (by positivity) one (mem_filter.1 hσ).2.le]
    _ ≤ (1 / (2 * exp 1)) ^ u * exp 1 ^ u := by
        grw [← mul_sum, ← sum_pow_fixed_le hd pos u]
        gcongr
        exact subset_univ _
    _ = _ := by
        rw [← mul_pow]
        exact congrArg (· ^ u) (by field_simp)

/-! ## A set without rare patterns is the closure of a sample -/

open Classical in
/-- **Definition 8.1.** The points that show no pattern of `j` bits that is missing from the sample `Y`. -/
def closure (j : ℕ) (Y : Fin N → ι → Bool) : Finset (ι → Bool) :=
  {z | ∀ I : Finset ι, #I ≤ j → ∃ t, ∀ i ∈ I, Y t i = z i}

/-- A pattern of at most `j` bits that occurs in `Z` occurs in a `Λ^(-j)` fraction of it. -/
def NoRarePattern (j : ℕ) (Λ : ℝ) (Z : Finset (ι → Bool)) : Prop :=
  ∀ τ, #(fixed τ) ≤ j → (∃ x ∈ Z, Shows τ x) → #Z ≤ Λ ^ j * #{x ∈ Z | Shows τ x}

theorem NoRarePattern.exists_sample {Z : Finset (ι → Bool)} (common : NoRarePattern j Λ Z) (narrow : Narrow j (· ∈ Z))
    (nonempty : Z.Nonempty) (hd : Fintype.card ι = d) (hj : 0 < j) (hjd : j ≤ d) (hΛ : 0 < Λ)
    (hN : Λ ^ j * (j * log (2 * exp 1 * d / j)) < N) : ∃ Y : Fin N → ι → Bool, Z = closure j Y := by
  let seen : Finset (Restriction ι) := {τ ∈ {τ | #(fixed τ) ≤ j} | ∃ x ∈ Z, Shows τ x}
  have miss (τ) (hτ : τ ∈ seen) :
      (((unifOn Z nonempty).iid (Fin N)).pr fun Y => ∀ t, ¬Shows τ (Y t)) ≤ exp (-(N / Λ ^ j)) := by
    have often : 1 / Λ ^ j ≤ (unifOn Z nonempty).pr (Shows τ) := by
      rw [pr_unifOn, div_le_div_iff₀ (pow_pos hΛ j) (Nat.cast_pos.2 nonempty.card_pos), one_mul, mul_comm]
      exact common τ (mem_filter.1 (mem_filter.1 hτ).1).2 (mem_filter.1 hτ).2
    rw [Law.pr_iid_forall _ fun x => ¬Shows τ x, Law.pr_not, Fintype.card_fin, div_eq_mul_one_div]
    exact (one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) N).trans
      (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left often N.cast_nonneg)))
  have few : #seen < exp (N / Λ ^ j) := by
    have : (0 : ℝ) < j := Nat.cast_pos.2 hj
    have : (0 : ℝ) < d := Nat.cast_pos.2 (hj.trans_le hjd)
    refine ((Nat.cast_le.2 (card_filter_le _ _)).trans (card_short_le hd hj hjd)).trans_lt ?_
    rwa [← log_lt_iff_lt_exp (by positivity), log_pow, lt_div_iff₀' (pow_pos hΛ j)]
  obtain ⟨Y, inside, hits⟩ := Law.exists_not_of_pr_lt_one _ ((Law.pr_exists_mem_le_card_mul _ seen miss).trans_lt
    (by rwa [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]))
  simp only [Law.mem_support_pi, support_unifOn] at inside
  refine ⟨Y, Finset.ext fun z => ?_⟩
  simp only [closure, mem_filter, mem_univ, true_and]
  refine ⟨fun hz I small => by_contra fun missing => ?_, fun hz => by_contra fun out => ?_⟩
  · refine hits ⟨fun i => if i ∈ I then some (z i) else none, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, z, hz, ?_⟩,
      fun t h => missing ⟨t, fun i hi => h i _ (ite_eq_left hi)⟩⟩
    · exact (card_le_card fun i hi => by simpa [fixed] using hi).trans small
    · intro i b h
      grind
  · obtain ⟨I, small, hI⟩ := narrow z out
    obtain ⟨t, same⟩ := hz I small
    exact hI _ same (inside t)

/-! ## The splitting -/

/-- What is known about a piece `Z` with the label `σ` when the splitting ends. -/
structure IsPiece (j : ℕ) (Λ : ℝ) (σ : Restriction ι) (Z : Finset (ι → Bool)) : Prop where
  narrow : Narrow j (· ∈ Z)
  common : NoRarePattern j Λ Z
  small : Λ ^ #(fixed σ) * #Z ≤ Fintype.card (ι → Bool)

/-- Split `Z` at rare patterns, and give each point the label of its piece. The points with a given label are exactly
one piece: where two pieces parted, one fixed a pattern that the other forbids. -/
theorem exists_labels (hΛ : 1 ≤ Λ) (Z : Finset (ι → Bool)) (σ : Restriction ι) (narrow : Narrow j (· ∈ Z))
    (shows : ∀ x ∈ Z, Shows σ x) (small : Λ ^ #(fixed σ) * #Z ≤ Fintype.card (ι → Bool)) :
    ∃ label : (ι → Bool) → Restriction ι, ∀ x ∈ Z, Shows (label x) x ∧ (∀ y, Shows (label x) y → Shows σ y) ∧
      IsPiece j Λ (label x) {y ∈ Z | label y = label x} := by
  induction Z using Finset.strongInduction generalizing σ with | H Z ih =>
  by_cases common : NoRarePattern j Λ Z
  · exact ⟨fun _ => σ, fun x hx => ⟨shows x hx, fun _ => id, by simpa using IsPiece.mk narrow common small⟩⟩
  obtain ⟨τ, short, ⟨x₀, hx₀, occurs⟩, rare⟩ :
      ∃ τ, #(fixed τ) ≤ j ∧ (∃ x ∈ Z, Shows τ x) ∧ Λ ^ j * #{x ∈ Z | Shows τ x} < #Z := by
    simpa only [NoRarePattern, not_forall, not_le, exists_prop] using common
  have both := shows_andThen (shows x₀ hx₀) occurs
  have Λ0 : 0 ≤ Λ := by linarith
  -- The points with the pattern: fix it.
  obtain ⟨withIt, h₁⟩ := ih {x ∈ Z | Shows τ x}
    (lt_of_le_of_ne (filter_subset _ Z) fun eq => by
      rw [eq] at rare
      exact rare.not_ge (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hΛ)))
    (σ.andThen τ) ((narrow.and (.of_dependsOn short (dependsOn_shows τ))).congr fun _ => mem_filter)
    (fun x hx => (both x).2 ((mem_filter.1 hx).imp_left (shows x)))
    (by grw [fixed_andThen, card_union_le, short, pow_add, mul_assoc, rare.le, small])
  -- The points without it: add a clause.
  obtain ⟨without, h₂⟩ := ih {x ∈ Z | ¬Shows τ x} (filter_ssubset.2 ⟨x₀, hx₀, not_not.2 occurs⟩) σ
    ((narrow.and (.of_dependsOn (S := fun x => ¬Shows τ x) short fun _ _ same =>
      congrArg Not (dependsOn_shows τ same))).congr fun _ => mem_filter)
    (fun x hx => shows x (mem_filter.1 hx).1)
    (by grw [card_filter_le, small])
  simp only [mem_filter] at h₁ h₂
  have distinct {x y} (hx : x ∈ Z ∧ Shows τ x) (hy : y ∈ Z ∧ ¬Shows τ y) : withIt x ≠ without y :=
    fun eq => hy.2 ((both y).1 ((h₁ x hx).2.1 y (eq ▸ (h₂ y hy).1))).2
  refine ⟨fun x => if Shows τ x then withIt x else without x, fun x hx => ?_⟩
  by_cases h : Shows τ x <;> simp only [h, ite_true, ite_false]
  · obtain ⟨own, above, piece⟩ := h₁ x ⟨hx, h⟩
    refine ⟨own, fun y hy => ((both y).1 (above y hy)).1, cast (congrArg _ (Finset.ext fun y => ?_)) piece⟩
    by_cases hy : Shows τ y
    · simp [hy]
    · simpa [hy] using fun mem => (distinct ⟨hx, h⟩ ⟨mem, hy⟩).symm
  · obtain ⟨own, above, piece⟩ := h₂ x ⟨hx, h⟩
    refine ⟨own, above, cast (congrArg _ (Finset.ext fun y => ?_)) piece⟩
    by_cases hy : Shows τ y
    · simpa [hy] using fun mem => distinct ⟨mem, hy⟩ ⟨hx, h⟩
    · simp [hy]

/-- **Lemma 8.2 (decomposition).** Apart from a `2^(-u)` fraction of the cube, the solution set of a CNF of width `j` is
a disjoint union of few pieces, each the closure of `N` points. -/
theorem decomposition (hd : Fintype.card ι = d) (hj : 0 < j) (hjd : j ≤ d) (hu : 0 < u) (hud : u ≤ d)
    (hN : (4 * exp 1 * d / u) ^ j * (j * log (2 * exp 1 * d / j)) < N) {S : Finset (ι → Bool)}
    (narrow : Narrow j (· ∈ S)) :
    ∃ pieces : Finset (Finset (ι → Bool)),
      (∀ Z ∈ pieces, Z ⊆ S ∧ ∃ Y : Fin N → ι → Bool, Z = closure j Y) ∧
      (pieces : Set (Finset (ι → Bool))).PairwiseDisjoint id ∧
      #pieces ≤ (2 * exp 1 * d / u) ^ u ∧
      #(S \ pieces.biUnion id) ≤ (1 / 2 : ℝ) ^ u * Fintype.card (ι → Bool) := by
  have hΛ : 1 ≤ 4 * exp 1 * d / u := (one_le_div (Nat.cast_pos.2 hu)).2
    ((Nat.cast_le.2 hud).trans (le_mul_of_one_le_left d.cast_nonneg (by linarith [add_one_le_exp 1])))
  have Λ0 := one_pos.trans_le hΛ
  obtain ⟨label, h⟩ := exists_labels hΛ S (fun _ => none) narrow (fun _ _ _ _ => nofun)
    (by rw [show fixed (fun _ : ι => none) = ∅ by simp [fixed], card_empty, pow_zero, one_mul]
        exact Nat.cast_le.2 (card_le_univ S))
  let piece (σ : Restriction ι) : Finset (ι → Bool) := {y ∈ S | label y = σ}
  refine ⟨image piece {σ ∈ S.image label | #(fixed σ) ≤ u}, fun Z hZ => ?_, fun Z hZ Z' hZ' ne => ?_, ?_, ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hZ
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_filter.1 hσ).1
    have ⟨_, _, hZ⟩ := h x hx
    exact ⟨filter_subset _ _, hZ.common.exists_sample hZ.narrow ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩ hd hj hjd Λ0 hN⟩
  · obtain ⟨σ, -, rfl⟩ := mem_image.1 hZ
    obtain ⟨σ', -, rfl⟩ := mem_image.1 hZ'
    exact disjoint_filter.2 fun y _ eq eq' => ne (congrArg piece (eq.symm.trans eq'))
  · exact (Nat.cast_le.2 (card_image_le.trans (card_le_card (filter_subset_filter _ (subset_univ _))))).trans
      (card_short_le hd hu hud)
  · have tiny (σ) : #(piece σ) ≤ (4 * exp 1 * d / u)⁻¹ ^ #(fixed σ) * Fintype.card (ι → Bool) := by
      rw [inv_pow, le_inv_mul_iff₀ (pow_pos Λ0 _)]
      rcases (piece σ).eq_empty_or_nonempty with empty | ⟨x, hx⟩
      · rw [empty, card_empty, Nat.cast_zero, mul_zero]
        exact Nat.cast_nonneg _
      · obtain ⟨mem, rfl⟩ := mem_filter.1 hx
        exact (h x mem).2.2.small
    calc _ ≤ (#(({σ | u < #(fixed σ)} : Finset (Restriction ι)).biUnion piece) : ℝ) :=
          Nat.cast_le.2 <| card_le_card fun x hx => by
            obtain ⟨hx, out⟩ := mem_sdiff.1 hx
            have own : x ∈ piece (label x) := mem_filter.2 ⟨hx, rfl⟩
            exact mem_biUnion.2 ⟨label x, mem_filter.2 ⟨mem_univ _, not_le.1 fun short => out (mem_biUnion.2
              ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_image_of_mem _ hx, short⟩), own⟩)⟩, own⟩
      _ ≤ ∑ σ ∈ {σ | u < #(fixed σ)}, (#(piece σ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ _ := (sum_le_sum fun σ _ => tiny σ).trans (by grw [← sum_mul, sum_long_le hd (hu.trans_le hud) u])

end DepthThree
