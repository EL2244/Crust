import LatticeGap.Gaussian.Mass
/-!
# There are few dense sublattices (Lemma 10.3)

The sublattices are counted by trying to hit them. Draw `j` vectors from a mixture of Gaussians of all widths. The
denser a sublattice of rank `j` is, the more likely they are to span it, and they cannot span two different subspaces.

The paper fixes a list of widths for each shape of sublattice. The mixture sums over all the shapes at once.
-/
noncomputable section
namespace LatticeGap.Smoothing
open Matrix Module Real

variable {n i j κ : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {V W : Submodule ℝ (Fin n → ℝ)} {g : (Fin n → ℤ) → ℝ} {r δ : ℝ}

/-- The weight of the `i`-tuples of independent lattice vectors in the subspace `V`. -/
def frameWeight (g : (Fin n → ℤ) → ℝ) (V : Submodule ℝ (Fin n → ℝ)) (i : ℕ) : ℝ :=
  sumOn (fun Y : Fin i → Fin n → ℤ => ∏ a, g (Y a)) {Y | spanOf ℝ Y ≤ V ∧ finrank ℝ (spanOf ℝ Y) = i}

theorem frameWeight_zero : frameWeight g V 0 = 1 := by
  have zero (Y : Fin 0 → Fin n → ℤ) : spanOf ℝ Y = ⊥ := by simp [spanOf]
  simp [frameWeight, zero]

/-- One more vector is independent of the others if it leaves their span. -/
theorem le_frameWeight_succ (hg : IsWeight g) {c : ℝ}
    (outside : ∀ W ≤ V, finrank ℝ W = i → c ≤ sumOn g ((pointsOf V : Set (Fin n → ℤ)) \ pointsOf W)) :
    frameWeight g V i * c ≤ frameWeight g V (i + 1) := by
  have all := ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => Fin n → ℤ)).hasSum_iff.2
    ((hg.tuples (Fin (i + 1))).hasSum_sumOn {Y | spanOf ℝ Y ≤ V ∧ finrank ℝ (spanOf ℝ Y) = i + 1})
  rw [Function.comp_def] at all
  refine hasSum_le (fun Y => ?_) (((hg.tuples (Fin i)).hasSum_sumOn _).mul_right c)
    (all.summable.hasSum_rows.congr_value all.tsum_eq)
  split_ifs with hY
  · refine (mul_le_mul_of_nonneg_left (outside _ hY.1 hY.2) ((hg.tuples _).nonneg Y)).trans
      (hasSum_le (fun y => ?_) ((hg.hasSum_sumOn _).mul_left _) (all.summable.prod_factor Y).hasSum)
    split_ifs with hy frame
    · exact (mul_comm ..).trans_le (Fin.prod_univ_succ fun a => g ((Fin.cons y Y : Fin (i + 1) → Fin n → ℤ) a)).ge
    · exact (frame ⟨spanOf_le.2 (Fin.cases hy.1 (spanOf_le.1 hY.1)),
        (finrank_spanOf_cons hy.2).trans (congrArg (· + 1) hY.2)⟩).elim
    · exact (mul_zero _).trans_le ((hg.tuples _).nonneg _)
    · exact (mul_zero _).le
  · exact (zero_mul c).trans_le (tsum_nonneg fun y => by split_ifs; exacts [(hg.tuples _).nonneg _, le_rfl])

/-- The mass at the width `s` of the lattice vectors in `V`. -/
def massIn (S : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ (Fin n → ℝ)) (s : ℝ) : ℝ :=
  sumOn (pointWeight (atWidth S s)) (pointsOf V)

theorem one_le_massIn (hS : S.PosDef) {s : ℝ} (hs : 0 < s) : 1 ≤ massIn S V s :=
  one_le_sumOn (posDef_atWidth hS hs) (pointsOf V).zero_mem

/-- In `i` dimensions the mass grows no faster than the `i`th power of the width. -/
theorem massIn_div_le (hS : S.PosDef) (hW : finrank ℝ W ≤ i) {s s' : ℝ} (pos : 0 < s) (le : s ≤ s') :
    massIn S W s' / s' ^ i ≤ massIn S W s / s ^ i := by
  have pos' := pos.trans_le le
  have h := subspace_mass_le (posDef_atWidth hS pos) ((one_le_div pos).2 le) hW
  rw [atWidth, atWidth, smul_smul, ← mul_inv, ← mul_pow, div_mul_cancel₀ _ pos.ne', div_pow] at h
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by unfold massIn atWidth; ring)

/-- At the width `s`, the Gaussian on `V` occupies at most `i` dimensions, up to a fraction `1 / κ` of its mass. -/
def IsFlat (S : Matrix (Fin n) (Fin n) ℝ) (κ : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (i : ℕ) (s : ℝ) : Prop :=
  ∃ W ≤ V, finrank ℝ W ≤ i ∧ massIn S V s ≤ (1 + 1 / κ) * massIn S W s

/-- Step 1: as the width grows, there comes a step at which the Gaussian spreads to more than `i` dimensions. -/
theorem exists_spreading (hS : S.PosDef) (hr : 1 < r) (hδ : 0 < δ) (dense : ∀ s > 0, δ ≤ massIn S V s / s ^ j)
    (hi : i < j) {a : ℕ} (flat : IsFlat S κ V i (r ^ a)) :
    ∃ b ≥ a, IsFlat S κ V i (r ^ b) ∧ ¬IsFlat S κ V i (r ^ (b + 1)) := by
  by_contra never
  have always (b : ℕ) : IsFlat S κ V i (r ^ (a + b)) :=
    b.rec flat fun b ih => by_contra fun h => never ⟨a + b, Nat.le_add_right .., ih, h⟩
  obtain ⟨b, huge⟩ := pow_unbounded_of_one_lt ((1 + 1 / κ) * theta S / δ) hr
  obtain ⟨W, -, rank, most⟩ := always b
  replace huge := huge.trans_le (pow_le_pow_right₀ hr.le (Nat.le_add_left b a))
  have one : 1 ≤ r ^ (a + b) := one_le_pow₀ hr.le
  generalize r ^ (a + b) = s at one most huge
  have pos := one_pos.trans_le one
  have upper := massIn_div_le hS rank one_pos one
  rw [one_pow, div_one, div_le_iff₀ (by positivity)] at upper
  have start : massIn S W 1 ≤ theta S := by rw [massIn, atWidth_one]; exact (isWeight_pointWeight hS).le_tsum _
  refine huge.not_ge ((le_div_iff₀ hδ).2 (le_of_mul_le_mul_right ?_ (pow_pos pos i)))
  calc s * δ * s ^ i = δ * s ^ (i + 1) := by ring
    _ ≤ δ * s ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one hi) hδ.le
    _ ≤ (1 + 1 / κ) * massIn S W s := ((le_div_iff₀ (by positivity)).1 (dense s pos)).trans most
    _ ≤ (1 + 1 / κ) * (theta S * s ^ i) :=
      mul_le_mul_of_nonneg_left (upper.trans (mul_le_mul_of_nonneg_right start (by positivity))) (by positivity)
    _ = _ := (mul_assoc ..).symm

/-- The mixture of the Gaussians of the widths `r ^ a`, with the coefficients `4 ^ (-a)`. -/
theorem exists_mixture (hS : S.PosDef) (light : theta S ≤ 2) (hr : 1 < r) (slow : r ^ n ≤ 2) :
    ∃ g, IsWeight g ∧ ∑' y, g y ≤ 4 ∧ ∀ a y, pointWeight (atWidth S (r ^ a)) y ≤ 4 ^ a * g y := by
  have pos : 0 < r := one_pos.trans hr
  have layer (a : ℕ) := isWeight_pointWeight (posDef_atWidth hS (pow_pos pos a))
  let f (p : ℕ × (Fin n → ℤ)) := pointWeight (atWidth S (r ^ p.1)) p.2 / 4 ^ p.1
  have nonneg (p) : 0 ≤ f p := div_nonneg ((layer _).nonneg _) (by positivity)
  have row (a : ℕ) : ∑' y, f (a, y) ≤ 2 * (1 / 2) ^ a := by
    simp only [f]
    rw [tsum_div_const, div_le_iff₀ (by positivity)]
    refine (theta_atWidth_le hS (one_le_pow₀ hr.le)).trans ?_
    rw [Fintype.card_fin, pow_right_comm, mul_assoc, ← mul_pow, mul_comm]
    exact mul_le_mul light (pow_le_pow_left₀ (by positivity) (by linarith only [slow]) _) (by positivity) two_pos.le
  have geometric := hasSum_geometric_two.mul_left 2
  have sum : Summable f := summable_prod_of_rows nonneg (fun a => ((layer a).summable.div_const _).hasSum)
    (.of_nonneg_of_le (fun a => tsum_nonneg fun y => nonneg (a, y)) row geometric.summable)
  have swapped := (Equiv.prodComm _ _).hasSum_iff.2 sum.hasSum
  have columns := swapped.summable.hasSum_rows.congr_value swapped.tsum_eq
  refine ⟨_, ⟨fun y => tsum_nonneg fun a => nonneg _, columns.summable⟩, ?_, fun a y => ?_⟩
  · exact columns.tsum_eq.trans_le ((hasSum_le row sum.hasSum_rows geometric).trans_eq (by norm_num))
  · exact (div_le_iff₀' (by positivity)).1 ((swapped.summable.prod_factor y).le_tsum a fun _ _ => nonneg _)

/-- Where the Gaussian has spread, one more vector from the mixture has a fair chance to be independent. -/
theorem frameWeight_le_of_not_flat (hS : S.PosDef) (hκ : 0 < κ) (hg : IsWeight g) {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (part : ∀ y, pointWeight (atWidth S s) y ≤ c * g y) (spread : ¬IsFlat S κ V i s) :
    frameWeight g V i ≤ frameWeight g V (i + 1) * (c * κ) := by
  rw [← div_le_iff₀ (by positivity), div_eq_mul_inv]
  refine le_frameWeight_succ hg fun W le rank => ?_
  have layer := isWeight_pointWeight (posDef_atWidth hS hs)
  have split := layer.inter_add_diff (pointsOf V) (pointsOf W)
  rw [Set.inter_eq_right.2 (show (pointsOf W : Set (Fin n → ℤ)) ⊆ pointsOf V from fun y hy => le hy)] at split
  have more := (not_le.1 fun h => spread ⟨W, le, rank.le, h⟩).trans_eq split.symm
  have outside := layer.sumOn_le_mul hg hc.le (X := (pointsOf V : Set (Fin n → ℤ)) \ pointsOf W)
    fun y hy => ⟨hy, part y⟩
  have inside := mul_le_mul_of_nonneg_left (one_le_massIn (V := W) hS hs) (by positivity : (0 : ℝ) ≤ 1 / κ)
  rw [mul_inv, inv_mul_le_iff₀ hc, ← one_div]
  unfold massIn at more inside
  linarith only [more, outside, inside]

/-- Steps 2 and 3: a sublattice of density `δ` is spanned with weight at least about `δ ^ κ`. If the Gaussian spreads
to a new dimension only at a large width, then the mixture seldom uses that width, but the sublattice is also less
dense. -/
theorem density_le_frameWeight (hS : S.PosDef) (hκ : 0 < κ) (light : theta S ≤ 1 + 1 / κ) (hr : 1 < r)
    (fast : 4 ≤ r ^ κ) (hg : IsWeight g) (part : ∀ a y, pointWeight (atWidth S (r ^ a)) y ≤ 4 ^ a * g y) (hδ : 0 < δ)
    (dense : ∀ s > 0, δ ≤ massIn S V s / s ^ j) : δ ^ κ ≤ 3 * (12 * κ) ^ j * frameWeight g V j := by
  have pos (a : ℕ) : 0 < r ^ a := pow_pos (one_pos.trans hr) a
  have mass (a : ℕ) : 0 ≤ massIn S V (r ^ a) := zero_le_one.trans (one_le_massIn hS (pos a))
  have euler : (1 + 1 / κ : ℝ) ^ κ ≤ 3 := by simpa using one_add_inv_pow_le_exp.trans exp_one_lt_three.le
  suffices h : ∀ i ≤ j, ∃ a : ℕ, IsFlat S κ V i (r ^ a) ∧
      (massIn S V (r ^ a) / (r ^ a) ^ i) ^ κ ≤ 3 * (12 * κ) ^ i * frameWeight g V i from
    let ⟨a, _, le⟩ := h j le_rfl
    (pow_le_pow_left₀ hδ.le (dense _ (pos a)) κ).trans le
  intro i hi
  induction i with
  | zero =>
    have start : massIn S V (r ^ 0) ≤ 1 + 1 / κ := by
      rw [pow_zero, massIn, atWidth_one]
      exact ((isWeight_pointWeight hS).le_tsum _).trans light
    refine ⟨0, ⟨⊥, bot_le, (finrank_bot ..).le,
      start.trans (le_mul_of_one_le_right (by positivity) (one_le_massIn hS (pos 0)))⟩, ?_⟩
    simpa [frameWeight_zero] using (pow_le_pow_left₀ (mass 0) start κ).trans euler
  | succ i ih =>
    obtain ⟨a, flat, bound⟩ := ih (by omega)
    obtain ⟨b, later, ⟨W, le, rank, most⟩, spread⟩ := exists_spreading hS hr hδ dense hi flat
    refine ⟨b, ⟨W, le, by omega, most⟩, le_of_mul_le_mul_right ?_ (pow_pos four_pos b)⟩
    have growth : massIn S V (r ^ b) / (r ^ b) ^ i ≤ (1 + 1 / κ) * (massIn S V (r ^ a) / (r ^ a) ^ i) := by
      refine (div_le_div_of_nonneg_right most (pow_pos (pos b) i).le).trans ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ((massIn_div_le hS rank (pos a) (pow_le_pow_right₀ hr.le later)).trans
        (div_le_div_of_nonneg_right ?_ (pow_pos (pos a) i).le)) (by positivity)
      exact (isWeight_pointWeight (posDef_atWidth hS (pos a))).mono fun y hy => le hy
    have ratio (a i : ℕ) : 0 ≤ massIn S V (r ^ a) / (r ^ a) ^ i := div_nonneg (mass a) (pow_pos (pos a) i).le
    calc (massIn S V (r ^ b) / (r ^ b) ^ (i + 1)) ^ κ * 4 ^ b
        ≤ (massIn S V (r ^ b) / (r ^ b) ^ (i + 1)) ^ κ * (r ^ b) ^ κ :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ four_pos.le fast b).trans_eq (pow_right_comm ..))
            (pow_nonneg (ratio ..) κ)
      _ = (massIn S V (r ^ b) / (r ^ b) ^ i) ^ κ := by
          rw [← mul_pow, pow_succ, ← div_div, div_mul_cancel₀ _ (pos b).ne']
      _ ≤ 3 * (3 * (12 * κ) ^ i * frameWeight g V i) :=
          ((pow_le_pow_left₀ (ratio ..) growth κ).trans_eq (mul_pow ..)).trans
            (mul_le_mul euler bound (pow_nonneg (ratio ..) κ) three_pos.le)
      _ ≤ 3 * (3 * (12 * κ) ^ i * (frameWeight g V (i + 1) * (4 ^ (b + 1) * κ))) := by
          gcongr
          exact frameWeight_le_of_not_flat hS hκ hg (pos _) (by positivity) (part _) spread
      _ = _ := by ring

/-- **Lemma 10.3,** with a looser bound. The sum is over any finitely many subspaces, and `B V` is a basis of the
lattice vectors in `V`. -/
theorem sum_det_le (hS : S.PosDef) (hn : n ≠ 0) (hκ : 2 * n ≤ κ) (light : theta S ≤ 1 + 1 / κ)
    (t : Finset (Submodule ℝ (Fin n → ℝ))) (B : Submodule ℝ (Fin n → ℝ) → Matrix (Fin j) (Fin n) ℤ)
    (hB : ∀ V ∈ t, finrank ℝ V = j ∧ IsBasisOf (B V) (pointsOf V)) :
    ∑ V ∈ t, (√(subGram S (B V)).det ^ κ)⁻¹ ≤ 3 * (48 * κ) ^ j := by
  obtain ⟨r, hr, root⟩ : ∃ r : ℝ, 1 < r ∧ r ^ n = 2 :=
    ⟨2 ^ (n : ℝ)⁻¹, one_lt_rpow one_lt_two (by positivity), rpow_inv_natCast_pow two_pos.le hn⟩
  have fast : 4 ≤ r ^ κ := le_trans (by rw [pow_mul', root]; norm_num) (pow_le_pow_right₀ hr.le hκ)
  have small : (1 / κ : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 (by omega)) κ.cast_nonneg
  obtain ⟨g, hg, total, part⟩ := exists_mixture hS (by linarith only [light, small]) hr root.le
  have hit (V) (hV : V ∈ t) : (√(subGram S (B V)).det ^ κ)⁻¹ ≤
      3 * (12 * κ) ^ j * sumOn (fun Y : Fin j → Fin n → ℤ => ∏ a, g (Y a)) {Y ∈ Set.univ | spanOf ℝ Y = V} := by
    obtain ⟨rank, basis⟩ := hB V hV
    have pos := posDef_subGram hS basis.independent
    rw [← inv_pow]
    refine (density_le_frameWeight (V := V) (j := j) hS (by omega) light hr fast hg part
      (inv_pos.2 (sqrt_pos.2 pos.det_pos)) fun s hs => ?_).trans (mul_le_mul_of_nonneg_left ((hg.tuples _).mono
        fun Y hY => ⟨trivial, Submodule.eq_of_le_of_finrank_eq hY.1 (hY.2.trans rank.symm)⟩) (by positivity))
    rw [le_div_iff₀ (by positivity), massIn, basis.sumOn_eq, inv_mul_eq_div]
    simpa using le_theta_atWidth pos hs
  refine (Finset.sum_le_sum hit).trans ?_
  rw [← Finset.mul_sum, show 3 * (48 * κ : ℝ) ^ j = 3 * (12 * κ) ^ j * 4 ^ j by
    rw [mul_assoc, ← mul_pow]; congr 2; ring]
  rw [(hg.tuples _).sum_classes_eq (spanOf ℝ)]
  refine mul_le_mul_of_nonneg_left (((hg.tuples _).le_tsum _).trans ?_) (by positivity)
  rw [hg.tsum_tuples, Fintype.card_fin]
  exact pow_le_pow_left₀ (tsum_nonneg hg.nonneg) total j

end LatticeGap.Smoothing
