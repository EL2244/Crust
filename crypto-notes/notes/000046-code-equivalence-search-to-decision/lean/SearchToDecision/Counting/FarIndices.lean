import SearchToDecision.Counting.AsSubtraction
import SearchToDecision.Counting.Count

/-!
# Terms with far indices are almost independent

This is part (b) of the proof of Lemma 11.12. The columns of `ν'` that are not used by `ν` can be moved anywhere without
changing the correlation of the two terms. So by Cauchy–Schwarz it is enough to bound the correlation of two random copies of
`ν'`, and these are far from each other except with probability `O(N^(-d))`.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix MonomialMap
open Fintype (card)

section
variable {F E ρ ι : Type} [Field F] [Fintype F] [Fintype E] [Fintype ρ] [Fintype ι] [DecidableEq ι] {B : Finset ι}
  {ν ν' : Index F E ι} {d d' : ℕ} {u f : Matrix ρ ι F → ℝ}

omit [Fintype E] [DecidableEq ι] in
/-- A product of four terms is bounded by the products of the squares of its two halves. -/
theorem abs_jointMoment_le {G : Type} [Fintype G] (Θ : Index F E ι → AuxFn F G ρ ι) (π : Fin 4 → Index F E ι) (Y : Matrix ρ ι F) :
    |jointMoment Θ π Y| ≤ (jointMoment Θ ![π 0, π 0, π 1, π 1] Y + jointMoment Θ ![π 2, π 2, π 3, π 3] Y) / 2 := by
  have product (a b c d : ℝ) : |a * b * c * d| ≤ (a * a * b * b + c * c * d * d) / 2 :=
    abs_le.2 ⟨by linarith [sq_nonneg (a * b + c * d)], by linarith [sq_nonneg (a * b - c * d)]⟩
  simp only [jointMoment, ← Law.ex_add, ← Law.ex_div_const, Fin.prod_univ_four]
  grw [Law.abs_ex_le, Law.abs_ex_le, product]
  rfl

variable [Nonempty ι]

/-- A random image of `ν'`, under monomial maps that keep `ν`, which is unlikely to be near any given index. -/
theorem Index.exists_spread (valid : ν'.Valid B) (far : Far (d + d') ν ν')
    (room : 1 / 2 ≤ ℙ[ν₁ : Index F E ι, ν₁.Valid (B ∪ ν.columns)]) : ∃ μ : Law (Index F E ι),
      (∀ ν₁ ∈ μ.support, ∃ g ∈ fixing F B, g • ν = ν ∧ g • ν' = ν₁) ∧
        ∀ ν₁, (μ.pr fun ν₂ => ¬Far d ν₁ ν₂) ≤ 2 * (2 ^ card E * (card E / card ι : ℝ) ^ d') := by
  classical
  let mix (new : Index F E ι) : Index F E ι := fun i => if (ν' i).1 ∈ ν.columns then ν' i else new i
  have pos := one_half_pos.trans_le room
  have moves {new : Index F E ι} (fresh : new.Valid (B ∪ ν.columns)) : ∃ g ∈ fixing F B, g • ν = ν ∧ g • ν' = mix new := by
    obtain ⟨g, hg, moved⟩ := exists_smul_eq (B := B ∪ ν.columns) (ν := fun i : {i // (ν' i).1 ∉ ν.columns} => ν' i)
      (ν' := fun i => new i)
      ⟨valid.distinct.comp Subtype.val_injective, fun i mem => (Finset.mem_union.1 mem).elim (valid.unmarked i) i.2⟩
      ⟨fresh.distinct.comp Subtype.val_injective, fun i => fresh.unmarked i⟩
    refine ⟨g, fixing_anti Finset.subset_union_left hg, smul_eq_self hg fun i => Finset.mem_union_right _ (ν.mem_columns i),
      funext fun i => ?_⟩
    by_cases used : (ν' i).1 ∈ ν.columns
    · simp [mix, used, hg _ (Finset.mem_union_right _ used)]
    · exact (congrFun moved ⟨i, used⟩).trans (ite_eq_right used).symm
  refine ⟨((unif (Index F E ι)).cond (Valid · (B ∪ ν.columns))).map mix, fun ν₁ mem => ?_, fun ν₁ => ?_⟩
  · obtain ⟨new, drawn, rfl⟩ := Law.mem_support_map.1 mem
    exact moves ((Law.mem_support_cond pos).1 drawn).2
  have collisions (new : Index F E ι) (bad : new.Valid (B ∪ ν.columns) ∧ ¬Far d ν₁ (mix new)) :
      d' ≤ (Finset.univ.filter fun i => (new i).1 ∈ ν₁.columns).card := by
    obtain ⟨g, hg, -, moved⟩ := moves bad.1
    have near := mt (moved ▸ valid.smul hg).far_iff.2 bad.2
    have many := valid.far_iff.1 far
    have split : (Finset.univ.filter fun i => (ν' i).1 ∉ ν.columns) ⊆
        (Finset.univ.filter fun i => (mix new i).1 ∉ ν₁.columns) ∪ Finset.univ.filter fun i => (new i).1 ∈ ν₁.columns :=
      fun i hi => by simp [mix, (Finset.mem_filter.1 hi).2, em']
    grw [split, Finset.card_union_le] at many
    omega
  grw [Law.pr_map, Law.pr_cond pos, Law.pr_mono _ collisions, pr_many_columns_le, card_columns_le, ← room]
  exact le_of_eq (by ring)

/-- If `u` is fragile, its term at `ν'` is almost uncorrelated with any term at a far index `ν`. -/
theorem sq_correlation_indexTerm_le [DecidableEq ρ] (hf : Marked f B) (f_le : ∀ Y, |f Y| ≤ 1) (rows : RowInvariant u)
    (hu : Marked u B) (u_le : ∀ Y, |u Y| ≤ 1) (valid : ν'.Valid B) (far : Index.Far (d + d') ν ν')
    (room : 1 / 2 ≤ ℙ[ν₁ : Index F E ι, ν₁.Valid (B ∪ ν.columns)]) {ε : ℝ} (hε : 0 ≤ ε)
    (fragile : 𝔼 Y, u Y * T d u Y + (card F : ℝ) ^ d / (card F : ℝ) ^ card ρ ≤ ε ^ 2) :
    (𝔼 Y, 𝔼 D, 𝔼 V, indexTerm f ν Y D V * indexTerm u ν' Y D V) ^ 2 ≤
      ε + 2 * (2 ^ card E * (card E / card ι : ℝ) ^ d') + (4 * (card F : ℝ) ^ card E + 1) / (card F : ℝ) ^ card ρ := by
  classical
  -- Replace `ν'` by a random image of it, which does not change the correlation.
  obtain ⟨μ, images, spread⟩ := Index.exists_spread valid far room
  have averaged : 𝔼 Y, 𝔼 D, 𝔼 V, indexTerm f ν Y D V * (μ.ex fun ν₁ => indexTerm u ν₁ Y D V) =
      𝔼 Y, 𝔼 D, 𝔼 V, indexTerm f ν Y D V * indexTerm u ν' Y D V := by
    simp only [← Law.ex_const_mul μ, Law.ex_comm (unif _) μ]
    refine (μ.ex_congr_support fun ν₁ drawn => ?_).trans (μ.ex_const _)
    obtain ⟨g, hg, keeps, rfl⟩ := images ν₁ drawn
    refine Eq.trans (Law.ex_congr _ fun Y => Law.ex_congr _ fun D => ?_)
      (mean_mul_unit g.isUnit_matrix fun Y => 𝔼 D, 𝔼 V, indexTerm f ν Y D V * indexTerm u ν' Y D V)
    refine Eq.trans (Law.ex_congr _ fun V => ?_) (mean_mul_unit g.isUnit_matrix _)
    rw [indexTerm_monomial Y D V ν hf hg, indexTerm_monomial Y D V ν' hu hg, keeps]
  -- Two such images are nearly always far apart, and then their subtracted codes are almost uncorrelated.
  have pairs : 𝔼 δ, 𝔼 a, 𝔼 Z, (μ.ex fun ν₁ => subtractedTerm u ν₁ δ a Z) ^ 2 ≤
      ε + 2 * (2 ^ card E * (card E / card ι : ℝ) ^ d') := by
    have square (φ : Index F E ι → ℝ) : μ.ex φ ^ 2 = μ.ex fun ν₁ => μ.ex fun ν₂ => φ ν₁ * φ ν₂ := by
      simp only [Law.ex_const_mul, Law.ex_mul_const, sq]
    simp only [square, Law.ex_comm (unif _) μ]
    refine μ.ex_le_const fun ν₁ => ?_
    grw [← spread ν₁, Law.pr_eq, ← μ.ex_const ε, ← Law.ex_add]
    refine μ.ex_mono_support fun ν₂ drawn => ?_
    obtain ⟨g, hg, -, rfl⟩ := images ν₂ drawn
    by_cases apart : Index.Far d ν₁ (g • ν')
    · rw [ite_eq_right (not_not.2 apart), add_zero]
      exact le_of_sq_le_sq ((sq_correlation_subtractedTerm_le rows u_le (valid.smul hg) apart).trans fragile) hε
    · rw [ite_eq_left apart]
      exact le_add_of_nonneg_of_le hε (Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ =>
        le_of_abs_le (abs_mul_le_one (abs_shortened_le u_le _ _) (abs_shortened_le u_le _ _)))
  have bounded (Y D V) : indexTerm f ν Y D V ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_neighborMean_le _ _ _ f_le)
  calc (𝔼 Y, 𝔼 D, 𝔼 V, indexTerm f ν Y D V * indexTerm u ν' Y D V) ^ 2
      ≤ 𝔼 Y, 𝔼 D, 𝔼 V, (indexTerm f ν Y D V * μ.ex fun ν₁ => indexTerm u ν₁ Y D V) ^ 2 := by
        grw [← averaged, Law.ex_sq_le, Law.ex_sq_le, Law.ex_sq_le]
    _ ≤ 𝔼 Y, 𝔼 D, 𝔼 V, (μ.ex fun ν₁ => indexTerm u ν₁ Y D V) ^ 2 := by
        simp only [mul_pow]
        grw [bounded]
        simp
    _ ≤ _ := by grw [mean_sq_indexTerm_le rows u_le μ, pairs]

end

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- **Far indices.** If the square of an invariant `u` has mean `μ` and is nearly constant after `d` steps, then the squares of
two terms with far indices are nearly uncorrelated. -/
theorem far_moment_le (E : Type) [Fintype E] (h : ℕ) {d : ℕ} (d_pos : 0 < d) (α : Fˣ) : ∀ᶠ X in large F A,
    ∀ (u : X.Mat → ℝ) (B : Finset X.Col) (s μ : ℝ), X.Invariant u B s → B.card ≤ h → 𝔼 Y, u Y ^ 2 = μ → 1 / X.N ^ d ≤ μ ^ 8 →
      Var (T d fun Y => u Y ^ 2) ≤ μ ^ 8 → ∀ ν ν' : Index F E X.Col, ν'.Valid B → Index.Far (3 * d) ν ν' →
        𝔼 Y, jointMoment (signedTerm α u) ![ν, ν, ν', ν'] Y ≤ 3 * μ ^ 2 := by
  filter_upwards [large_valid F A E (h + card E) one_half_pos, large_negligible F A ((card F : ℝ) ^ (d + d)) d,
    large_negligible F A (4 * (card F : ℝ) ^ card E + 1) d, large_le_length F A ((2 * 2 ^ card E * card E ^ d) ^ 2)]
    with X room negligible negligible' long u B s μ hu few mean noticeable fragile ν ν' valid far
  have one_le : (1 : ℝ) ≤ X.N := Nat.one_le_cast.2 Fintype.card_pos
  have sq_le (Y) : u Y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hu.abs_le Y)
  have μ_nonneg : 0 ≤ μ := mean ▸ Law.ex_nonneg _ _ fun _ => sq_nonneg _
  have μ_le : μ ≤ 1 := mean ▸ Law.ex_le_const _ sq_le
  -- Two random copies of `ν'` are seldom near each other.
  have collide : 2 * (2 ^ card E * (card E / X.N : ℝ) ^ d) ≤ μ ^ 4 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (2 * (2 ^ card E * (card E / X.N : ℝ) ^ d)) ^ 2 = (2 * 2 ^ card E * card E ^ d) ^ 2 / X.N ^ d * (1 / X.N ^ d) := by
          rw [div_pow]; ring
      _ ≤ X.N / X.N * μ ^ 8 := by grw [long, noticeable, ← le_self_pow₀ one_le d_pos.ne']
      _ = (μ ^ 4) ^ 2 := by field
  have centered : 𝔼 Y, (u Y ^ 2 - μ) * T (d + d) (fun Y => u Y ^ 2 - μ) Y = Var (T d fun Y => u Y ^ 2) := by
    rw [T_add, mean_mul_T d fun Y => u Y ^ 2 - μ, Law.variance, mean_T, mean]
    exact Law.ex_congr _ fun Y => by rw [T_sub_fun, T_const, ← sq]
  -- Without the signs, the terms of `u²` have mean `μ` and a covariance of at most `2 μ²`.
  have each (S S' : E → Bool) : 𝔼 Y, 𝔼 D, 𝔼 V, indexTerm (fun Z => u Z ^ 2) (ν.rescale α S) Y D V *
      indexTerm (fun Z => u Z ^ 2) (ν'.rescale α S') Y D V ≤ 3 * μ ^ 2 := by
    have small := sq_correlation_indexTerm_le (f := fun Z => u Z ^ 2) (u := fun Z => u Z ^ 2 - μ) (ν := ν.rescale α S)
      (fun g hg Y => congrArg (· ^ 2) (hu.marked g hg Y)) (fun Y => (abs_sq _).trans_le (sq_le Y))
      (fun S Y hS => congrArg (· ^ 2 - μ) (hu.rows S Y hS)) (fun g hg Y => congrArg (· ^ 2 - μ) (hu.marked g hg Y))
      (fun Y => abs_sub_le_of_nonneg_of_le (sq_nonneg _) (sq_le Y) μ_nonneg μ_le) (valid.rescale α S')
      (le_trans (by omega : d + d + d ≤ 3 * d) far)
      (le_trans (by norm_num) (room _ (by grw [Finset.card_union_le, few, Index.card_columns_le])))
      (ε := 2 * μ ^ 4) (by positivity) (by linarith [negligible.1, pow_nonneg μ_nonneg 8])
    have higher : μ ^ 8 ≤ μ ^ 4 := pow_le_pow_of_le_one μ_nonneg μ_le (by norm_num)
    have root := le_of_sq_le_sq (b := 2 * μ ^ 2) (small.trans (by linarith [negligible'.1])) (by positivity)
    have shifted (ν : Index F E X.Col) (Y D V) :
        indexTerm (fun Z => u Z ^ 2 - μ) ν Y D V = indexTerm (fun Z => u Z ^ 2) ν Y D V - μ := by
      simp only [indexTerm, neighborMean, Law.ex_sub, Law.ex_const]
    simp only [shifted, mul_sub, Law.ex_sub, Law.ex_mul_const, mean_indexTerm, mean_T, mean] at root
    linarith
  calc 𝔼 Y, jointMoment (signedTerm α u) ![ν, ν, ν', ν'] Y
      = 𝔼 Y, 𝔼 D, 𝔼 V, signedTerm α u ν Y D V ^ 2 * signedTerm α u ν' Y D V ^ 2 := by
        simp [jointMoment, Fin.prod_univ_four, sq, mul_assoc]
    _ ≤ 𝔼 Y, 𝔼 D, 𝔼 V, (𝔼 S, indexTerm (fun Z => u Z ^ 2) (ν.rescale α S) Y D V) *
          𝔼 S, indexTerm (fun Z => u Z ^ 2) (ν'.rescale α S) Y D V := by
        gcongr
        exacts [(sq_nonneg _).trans (sq_signedTerm_le ..), sq_signedTerm_le .., sq_signedTerm_le ..]
    _ ≤ 3 * μ ^ 2 := by
        simp only [← Law.ex_mul_const, ← Law.ex_const_mul, Law.ex_comm (unif (Matrix _ _ F)) (unif (E → Bool))]
        exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => each _ _

end SearchToDecision
