import EquivalenceEncryption.Rigidity.InvariantCodes.Subquotient
import EquivalenceEncryption.Rigidity.Modules.SpecialVectors

/-! # Summing over the vector `v` (Step 3 of Lemma 10.7)

The space has dimension `2 k`, and the field has `p` elements. The two sums here are the contributions of the ordinary vectors,
for which the rank drops in `⟨v⟩ᗮ / ⟨v⟩` (the paper's `ρ ≥ 1`), and of the exceptional ones, for which it does not. Together they
stay below `p ^ k - 1`, the number of non-zero vectors in a self-dual subspace. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Finset QuadraticSpace
open scoped Classical
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {p k n : ℕ}

theorem card_mem_submodule [Fintype V] (hp : Fintype.card F = p) (W : Submodule F V) : #{v | v ∈ W} = p ^ finrank F W := by
  rw [← Fintype.card_subtype, ← hp, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact natCard_eq_pow_finrank (K := F) (V := W)

theorem pow_div_sqrt_pow_le (pos : 0 < p) {w : ℕ} (le : w ≤ 2 * k) : (p : ℝ) ^ w / √p ^ w ≤ p ^ k :=
  calc (p : ℝ) ^ w / √p ^ w = √p ^ w := by rw [← div_pow, Real.div_sqrt]
    _ ≤ √p ^ (2 * k) := pow_le_pow_right₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 pos)) le
    _ = p ^ k := by rw [pow_mul, Real.sq_sqrt p.cast_nonneg]

/-! ## Ordinary vectors -/

theorem sum_nonempty_subsets_le {ι : Type} (Z : Finset ι) (pos : 0 < n) (card : #Z ≤ n) :
    ∑ u ∈ Z.powerset.erase ∅, (1 / (6 * n) : ℝ) ^ #u ≤ 1 / 5 := by
  have all : ∑ u ∈ Z.powerset, (1 / (6 * n) : ℝ) ^ #u ≤ 6 / 5 := calc
    _ = (1 / (6 * n) + 1 : ℝ) ^ #Z := by simp only [← sum_pow_mul_eq_add_pow, one_pow, mul_one]
    _ ≤ (1 / (6 * n) + 1 : ℝ) ^ n := pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) card
    _ ≤ Real.exp (1 / (6 * n)) ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
    _ = (Real.exp (-(1 / 6)))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1
      field_simp
    _ ≤ 6 / 5 := (inv_anti₀ (by norm_num) (Real.add_one_le_exp _)).trans (by norm_num)
  rw [← add_sum_erase _ _ (empty_mem_powerset Z), card_empty, pow_zero] at all
  linarith

/-- By Lemma 10.3, at most `p ^ w` vectors have a given `u(v)`, where `w = u(v) · μ`. -/
theorem sum_ordinary_le [Fintype V] (hp : Fintype.card F = p) (A : V →ₗ[F] V) (dimension : finrank F V = 2 * k) (pos : 0 < n)
    (le : 2 * k ≤ n) :
    ∑ v with v ≠ 0, (1 / (6 * n) : ℝ) ^ #(weyrDrop A v) / √p ^ ∑ ν ∈ weyrDrop A v, weyr A ν ≤ 1 / 5 * p ^ k := by
  have hp0 : 0 < p := hp ▸ Fintype.card_pos
  have total := (sum_weyr (A := A) subset_rfl).trans dimension
  have few : #(weyr A).support ≤ n := by
    rw [card_eq_sum_ones]
    exact (sum_le_sum fun ν hν => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hν)).trans (total.trans_le le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_nonempty_subsets_le _ pos few) (by positivity))
  rw [sum_mul]
  refine (sum_fiberwise_of_maps_to (g := weyrDrop A) (fun v hv => ?_) _).ge.trans (sum_le_sum fun u hu => ?_)
  · simp [(weyrDrop_nonempty A (mem_filter.1 hv).2).ne_empty, weyrDrop_subset]
  have split := (sum_sdiff (show u ⊆ (weyr A).support by simp_all)).trans total
  obtain ⟨W, codimension, contains⟩ := exists_subspace_of_disjoint A ((weyr A).support \ u)
  have count : #{v ∈ {v : V | v ≠ 0} | weyrDrop A v = u} ≤ p ^ ∑ ν ∈ u, weyr A ν := calc
    _ ≤ #{v | v ∈ W} := card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, contains v <| by
      rw [(mem_filter.1 hv).2]
      exact disjoint_sdiff⟩
    _ ≤ _ := (card_mem_submodule hp W).trans_le (Nat.pow_le_pow_right hp0 (by omega))
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul, mul_div_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_div_sqrt_pow_le hp0 (w := ∑ ν ∈ u, weyr A ν) (by omega))) (by positivity)
  exact div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)

/-! ## Exceptional vectors -/

variable [QuadraticSpace F V] {Y : Submodule F V}

/-- An isotropic vector of the eigenspace `Y` that is not orthogonal to all of `Y`. -/
structure Exceptional (Y : Submodule F V) (v : V) : Prop where
  isotropic : form v v = 0
  mem : v ∈ Y
  notMem : v ∉ Y.ortho

/-- Endomorphisms of rank one take an exceptional vector to every vector of its eigenspace. So `dim Y ≤ u(v) · μ`. -/
theorem Exceptional.nullity_le {A : V →ₗ[F] V} {ε c : F} {v : V} (h : Exceptional (LinearMap.ker (aeval A (X - C c))) v)
    (adjoint : AreAdjoint A (ε • A)) : nullity A (X - C c) ≤ ∑ ν ∈ weyrDrop A v, weyr A ν := by
  have eigen {x : V} (hx : x ∈ LinearMap.ker (aeval A (X - C c))) : A x = c • x := by
    rwa [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, aeval_X, aeval_C_apply, sub_eq_zero] at hx
  obtain ⟨y, hy, nonzero⟩ : ∃ y ∈ LinearMap.ker (aeval A (X - C c)), form v y ≠ 0 := by
    by_contra! zero
    exact h.notMem (Submodule.mem_ortho'.2 zero)
  have functional (x : V) : form (A x) y = ε * c * form x y := by simp [adjoint x y, eigen hy, mul_assoc]
  have sign : c = ε * c := mul_right_cancel₀ nonzero (by rw [← functional, eigen h.mem]; simp)
  rw [sum_weyrDrop]
  refine Submodule.finrank_mono fun z hz => ⟨((form : V →ₗ[F] V →ₗ[F] F).flip y).smulRight ((form v y)⁻¹ • z), fun x => ?_, ?_⟩
  · simp [functional, ← sign, eigen hz, smul_smul, mul_comm, mul_left_comm, mul_assoc]
  · exact smul_inv_smul₀ nonzero z

variable [Fintype V]

/-- A line in a direction that is not isotropic has at most two isotropic points. -/
theorem card_isotropic_le (hp : Fintype.card F = p) {y : V} (hy : y ∈ Y) (nonzero : form y y ≠ 0) :
    #{x | x ∈ Y ∧ form x x = 0} * p ≤ 2 * p ^ finrank F Y := by
  rw [← card_mem_submodule hp, ← hp, ← card_univ, ← card_product]
  refine card_le_mul_card_image_of_maps_to (f := fun z : V × F => z.1 + z.2 • y)
    (fun z hz => mem_filter.2 ⟨mem_univ _, Y.add_mem (mem_filter.1 (mem_product.1 hz).1).2.1 (Y.smul_mem _ hy)⟩) 2 fun b _ => ?_
  refine not_lt.1 fun many => many.not_ge ?_
  obtain ⟨⟨x, t⟩, hx⟩ := card_pos.1 (two_pos.trans many)
  let d := 2 * form x y / form y y
  refine (card_le_card (t := {(x, t), (x - d • y, t + d)}) fun ⟨x', t'⟩ hx' => ?_).trans card_le_two
  simp only [mem_filter, mem_product, mem_univ, true_and, and_true] at hx hx'
  obtain ⟨s, rfl⟩ : ∃ s, t' = t + s := ⟨t' - t, by ring⟩
  obtain rfl : x' = x - s • y := by rw [eq_sub_of_add_eq (hx'.2.trans hx.2.symm), add_smul]; abel
  have root : s * (s * form y y - 2 * form x y) = 0 := by
    have isotropic := hx'.1.2
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, form_comm y x] at isotropic
    linear_combination isotropic - hx.1.2
  rcases mul_eq_zero.1 root with rfl | second
  · simp
  · simp [show s = d from eq_div_of_mul_eq nonzero (sub_eq_zero.1 second)]

/-- If there is an exceptional vector, then `Y` is not totally isotropic, so at most a fraction `2 / p` of it is isotropic. -/
theorem sum_exceptional_le [NeZero (2 : F)] (hp : Fintype.card F = p) (Y : Submodule F V) (dimension : finrank F V = 2 * k)
    (T : Finset V) : ∑ v ∈ T, (if Exceptional Y v then p / 3 / √p ^ finrank F Y else 0 : ℝ) ≤ 2 / 3 * p ^ k := by
  have count : #{v ∈ T | Exceptional Y v} * p ≤ 2 * p ^ finrank F Y := by
    by_cases! isotropic : ∀ y ∈ Y, form y y = 0
    · have never (v : V) : ¬Exceptional Y v := fun h => h.notMem fun y hy => by
        simpa [h.isotropic, isotropic y hy, form_comm v y, ← two_mul, two_ne_zero] using isotropic _ (Y.add_mem h.mem hy)
      simp [never]
    obtain ⟨y, hy, nonzero⟩ := isotropic
    refine (Nat.mul_le_mul_right p (card_le_card fun v hv => ?_)).trans (card_isotropic_le hp hy nonzero)
    exact mem_filter.2 ⟨mem_univ v, (mem_filter.1 hv).2.mem, (mem_filter.1 hv).2.isotropic⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  generalize #{v ∈ T | Exceptional Y v} = number at count
  calc number * (p / 3 / √p ^ finrank F Y) = 1 / 3 * ((number * p : ℕ) / √p ^ finrank F Y) := by push_cast; ring
    _ ≤ 1 / 3 * ((2 * p ^ finrank F Y : ℕ) / √p ^ finrank F Y) := by gcongr
    _ = 2 / 3 * (p ^ finrank F Y / √p ^ finrank F Y) := by push_cast; ring
    _ ≤ 2 / 3 * p ^ k := mul_le_mul_of_nonneg_left
      (pow_div_sqrt_pow_le (hp ▸ Fintype.card_pos) (Y.finrank_le.trans dimension.le)) (by norm_num)

end EquivalenceEncryption.Rigidity
