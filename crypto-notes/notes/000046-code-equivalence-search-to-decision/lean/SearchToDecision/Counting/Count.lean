import SearchToDecision.Counting.Lists
import SearchToDecision.Counting.Moments
import SearchToDecision.Counting.LongerCodes

/-!
# A count of nearly independent terms is common

The *count* is the mean of a family of terms over all valid indices. The monomial maps only permute the terms, so no chosen
column has to be guessed. If the joint moments of the terms resemble those of independent variables, then the count has a fourth
moment comparable to its squared variance, like a Gaussian, and Step 2 turns it into a weak solver. Both Step 3 and Lemma 11.12
end in this way.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix MonomialMap
open Fintype (card)

section
variable {F E G ρ ι : Type} [Field F] [Fintype F] [Fintype E] [Fintype ι] [DecidableEq ι] [Nonempty ι] {B : Finset ι} {n d a : ℕ}
  {C v : ℝ}

/-- The mean joint moments `m` resemble those of independent variables with mean zero and variance `v`, one for each index. -/
structure NearlyIndependent (m : ∀ n, (Fin n → Index F E ι) → ℝ) (B : Finset ι) (d : ℕ) (C v ε : ℝ) : Prop where
  first : ∀ π, m 1 π = 0
  second_nonneg : ∀ π, 0 ≤ m 2 π
  equal : ∀ ν : Index F E ι, ν.Valid B → v ≤ m 2 fun _ => ν
  unrepeated : ∀ π : Fin 4 → Index F E ι, (∀ j, (π j).Valid B) → HasUnrepeated π → m 4 π ≤ ε
  far : ∀ π : Fin 4 → Index F E ι, (∀ j, (π j).Valid B) → Index.Far d (π 0) (π 1) → Index.Far d (π 2) (π 3) → m 4 π ≤ C * v ^ 2

open Classical in
/-- The mean of `f` over all lists, where a list counts as 0 unless its indices are valid. -/
def validMean (B : Finset ι) (f : (Fin n → Index F E ι) → ℝ) : ℝ :=
  𝔼 π : Fin n → Index F E ι, (if ∀ j, (π j).Valid B then 1 else 0) * f π

variable {m : ∀ n, (Fin n → Index F E ι) → ℝ}

/-- The second moment is at least the contribution of the pairs of equal indices. -/
theorem NearlyIndependent.le_second {ε : ℝ} (hm : NearlyIndependent m B d C v ε) :
    ℙ[ν : Index F E ι, ν.Valid B] * v / Nat.card (Index F E ι) ≤ validMean B (m 2) := by
  classical
  rw [Law.pr_eq, ← Law.ex_mul_const, validMean, ex_unif, ex_unif, Nat.card_eq_fintype_card, div_div,
    Fintype.card_fun (α := Fin 2), Fintype.card_fin, sq, ← Nat.cast_mul]
  gcongr ?_ / _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image fun ν (_ : Fin 2) => ν))
    fun π _ _ => mul_nonneg (by split <;> simp) (hm.second_nonneg π))
  rw [Finset.sum_image fun _ _ _ _ same => congrFun same 0]
  refine Finset.sum_le_sum fun (ν : Index F E ι) _ => ?_
  by_cases valid : ν.Valid B
  · simpa [valid] using hm.equal ν valid
  · simp [valid]

/-- The fourth moment comes from the lists with an unrepeated column, those that split into far pairs, and those on very few
columns. -/
theorem NearlyIndependent.fourth_le {ε : ℝ} (hm : NearlyIndependent m B d C v ε) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (bound : ∀ π, m 4 π ≤ 1) (symmetric : ∀ π, m 4 (π ∘ Equiv.swap 1 2) = m 4 π) :
    validMean B (m 4) ≤ ε + ℙ[π : Fin 4 → Index F E ι, (listColumns π).card ≤ 2 * card E] * (C * v ^ 2) +
      ℙ[π : Fin 4 → Index F E ι, (listColumns π).card ≤ card E + 2 * d] := by
  rw [Law.pr_eq, Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_const (unif (Fin 4 → Index F E ι)) ε, ← Law.ex_add, ← Law.ex_add]
  refine Law.ex_mono _ fun π => ?_
  have paired : 0 ≤ (if (listColumns π).card ≤ 2 * card E then 1 else 0) * (C * v ^ 2) := by positivity
  have few : (0 : ℝ) ≤ if (listColumns π).card ≤ card E + 2 * d then 1 else 0 := by positivity
  by_cases valid : ∀ j, (π j).Valid B
  swap
  · rw [ite_eq_right valid, zero_mul]
    linarith
  rw [ite_eq_left valid, one_mul]
  by_cases unrepeated : HasUnrepeated π
  · linarith [hm.unrepeated π valid unrepeated]
  rw [ite_eq_left (by have := two_mul_card_listColumns_le unrepeated; omega), one_mul] at paired ⊢
  rcases far_pairs_or_few_columns d valid unrepeated with ⟨far, far'⟩ | ⟨far, far'⟩ | small
  · linarith [hm.far π valid far far']
  · linarith [hm.far (π ∘ Equiv.swap 1 2) (fun _ => valid _) far far', symmetric π]
  · rw [ite_eq_left small]
    linarith [bound π]

/-- With enough components in an index, the fourth moment is of the order of the square of `v / N^e`. -/
theorem NearlyIndependent.fourth_le_sq (hm : NearlyIndependent m B d C v (1 / (card ι : ℝ) ^ (2 * card E + 2 * a))) (hC : 0 ≤ C)
    (many : 2 * d + 2 * a ≤ card E) (noticeable : 1 / (card ι : ℝ) ^ a ≤ v) (bound : ∀ π, m 4 π ≤ 1)
    (symmetric : ∀ π, m 4 (π ∘ Equiv.swap 1 2) = m 4 π) :
    validMean B (m 4) ≤ (1 + (C + 1) * (2 * card E : ℕ) ^ (card E * 4)) * (v / (card ι : ℝ) ^ card E) ^ 2 := by
  set K : ℝ := (2 * card E : ℕ) ^ (card E * 4)
  have tiny : 1 / (card ι : ℝ) ^ (2 * card E + 2 * a) ≤ (v / (card ι : ℝ) ^ card E) ^ 2 :=
    calc 1 / (card ι : ℝ) ^ (2 * card E + 2 * a) = (1 / (card ι : ℝ) ^ a / (card ι : ℝ) ^ card E) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have paired : ℙ[π : Fin 4 → Index F E ι, (listColumns π).card ≤ 2 * card E] ≤ K / (card ι : ℝ) ^ (2 * card E) :=
    pr_few_columns_le (by omega)
  have few : ℙ[π : Fin 4 → Index F E ι, (listColumns π).card ≤ card E + 2 * d] ≤ K * (v / (card ι : ℝ) ^ card E) ^ 2 := by
    have fewer : card E + 2 * d ≤ 2 * card E := by omega
    grw [pr_few_columns_le (x := 2 * card E + 2 * a) (by omega), fewer, ← tiny, mul_one_div]
  grw [hm.fourth_le (by positivity) hC bound symmetric, tiny, paired, few]
  exact le_of_eq (by ring)

/-! ## The count -/

variable [Fintype G] [Fintype ρ] {Θ : Index F E ι → AuxFn F G ρ ι}

open Classical in
/-- The mean of the terms over all indices, where an index that is not valid counts as 0. -/
def count (B : Finset ι) (Θ : Index F E ι → AuxFn F G ρ ι) : AuxFn F G ρ ι := fun Y D V =>
  𝔼 ν : Index F E ι, (if ν.Valid B then 1 else 0) * Θ ν Y D V

omit [DecidableEq ι] in
theorem auxMoment_count (n : ℕ) : auxMoment (count B Θ) n = validMean B fun π : Fin n → _ => 𝔼 Y, jointMoment Θ π Y := by
  classical
  have expand (φ : Index F E ι → ℝ) : (𝔼 ν, φ ν) ^ n = 𝔼 π : Fin n → Index F E ι, ∏ j, φ (π j) := by
    rw [ex_unif_prod fun _ : Fin n => φ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [auxMoment, count, expand, Law.ex_comm _ (unif (Fin n → Index F E ι)), Finset.prod_mul_distrib, Law.ex_const_mul]
  simp only [Fintype.prod_boole, validMean, jointMoment]
  congr!

theorem Machine.Family.count_monomial [Bits F] [DecidableEq ρ] {M : Machine F} {s : ℝ} (hΘ : M.Family Θ B s) {g : MonomialMap F ι}
    (hg : g ∈ fixing F B) (Y D V) : count B Θ (Y * g.matrix) D (V * g.matrix) = count B Θ Y D V := by
  refine Eq.trans (Law.ex_congr _ fun ν => ?_) (mean_bijective (MulAction.bijective g) _)
  rw [hΘ.permuted g hg, Index.valid_smul_iff hg]

end

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- For large `N`, nearly all indices are valid. -/
theorem large_valid (E : Type) [Fintype E] (h : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X in large F A, ∀ B : Finset X.Col, B.card ≤ h → 1 - δ ≤ ℙ[ν : Index F E X.Col, ν.Valid B] := by
  filter_upwards [large_le_length F A (card E * (card E + h) / δ)] with X long B few
  have rare : ℙ[ν : Index F E X.Col, ¬ν.Valid B] ≤ δ :=
    calc _ ≤ (card E * (card E + h) / X.N : ℝ) := (Index.pr_not_valid_le B).trans (by gcongr)
      _ ≤ δ := (div_le_comm₀ hδ (Nat.cast_pos.2 Fintype.card_pos)).1 long
  rw [Law.pr_not] at rare
  linarith

/-- **Counting gives a weak solver.** Unless there is a weak solver, no family of terms is nearly independent. -/
theorem no_nearly_independent_family (E : Type) [Fintype E] {d a : ℕ} (many : 2 * d + 2 * a ≤ card E) (e h b : ℕ)
    {C : ℝ} (hC : 0 ≤ C) : ∀ᶠ X in hard F A, ∀ (m : ∀ n, (Fin n → Index F E X.Col) → X.Mat → ℝ) (B : Finset X.Col) (v : ℝ),
      X.HasMoments m B e (X.N ^ b * X.s) → B.card ≤ h → 1 / X.N ^ a ≤ v →
        ¬NearlyIndependent (fun n π => 𝔼 Y, m n π Y) B d C v (1 / X.N ^ (2 * card E + 2 * a)) := by
  classical
  obtain ⟨Q, Q_pos, hQ⟩ : ∃ Q : ℝ, 0 < Q ∧ Q = 2 * (card Fˣ : ℝ) ^ card E := ⟨_, by positivity, rfl⟩
  filter_upwards [no_common_admissible F A e h (a + card E + 1) b
    (κ := (1 + (C + 1) * (2 * card E : ℕ) ^ (card E * 4)) * Q ^ 2) (by positivity),
    of_large (large_valid F A E h one_half_pos), of_large (large_le_length F A Q)]
    with X step2 valid long m B v family few noticeable hm
  obtain ⟨G, _, Θ, size, hΘ, moments⟩ := family
  simp only [moments] at hm
  have v_pos : 0 < v := lt_of_lt_of_le (by positivity) noticeable
  refine step2 G (count B Θ) B (v / X.N ^ card E / Q) size few ⟨fun S Y D V hS => ?_, fun Ξ Y D V kills => ?_⟩ (.ex _ fun ν => ?_)
    (fun g hg => hΘ.count_monomial hg) ?_ ?_ ?_ ?_
  · simp only [count, (hΘ.admissible _).rows S _ _ _ hS]
  · simp only [count, (hΘ.admissible _).shift Ξ _ _ _ kills]
  · by_cases valid : ν.Valid B
    · exact (hΘ.estimates ν).congr (by simp [valid])
    · exact ((Machine.Estimates.const (c := 0) (by simp)).mono (hΘ.estimates ν).nonneg).congr (by simp [valid])
  · calc 1 / (X.N : ℝ) ^ (a + card E + 1) = 1 / X.N ^ a / X.N ^ card E / X.N := by ring
      _ ≤ v / X.N ^ card E / Q := by gcongr
  -- The first, second and fourth moments of the count.
  · simp only [auxMoment_count, validMean, hm.first, mul_zero, Law.ex_const]
  · rw [auxMoment_count]
    refine le_trans ?_ hm.le_second
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod]
    calc v / X.N ^ card E / Q = (1 - 1 / 2) * v / ((X.N * card Fˣ) ^ card E : ℕ) := by rw [hQ]; push_cast; ring
      _ ≤ _ := by gcongr; exact valid B few
  · rw [auxMoment_count]
    refine (hm.fourth_le_sq hC many noticeable (fun π => Law.ex_le_const _ fun Y => le_of_abs_le ((hΘ.invariant π).abs_le Y))
      fun π => ?_).trans_eq (by field_simp)
    exact Law.ex_congr _ fun Y => Law.ex_congr _ fun D => Law.ex_congr _ fun V =>
      Equiv.prod_comp (Equiv.swap 1 2) fun j => Θ (π j) Y D V

end SearchToDecision
