import RealLDC.Codes.Length

/-!
# The bound on matching vector families (Section 4.3)

A family gives a complex code whose positions are the points of `ℤ_m^d`, and in which every line in the direction `u j`
decodes the symbol `j`. The Hadamard code is decoded along lines too.
-/

noncomputable section

namespace RealLDC

open Finset Filter Real

variable {𝔽 V : Type} [RCLike 𝔽] {k m d n q : ℕ}

/-- Vectors with matchings are the rows of a locally decodable code. -/
theorem HasMatchings.exists_code [Fintype V] [Nonempty V] {γ : ℝ} {a : V → Fin k → 𝔽} (h : HasMatchings q γ a)
    (card : Fintype.card V = n) : ∃ (e : V ≃ Fin n) (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽),
      (∀ x v, C x (e v) = ∑ j, a v j * x j) ∧ ∀ ρ, 0 ≤ ρ → ρ < γ → IsLocallyDecodable q ρ C := by
  let e := Fintype.equivFinOfCardEq card
  let C := (Matrix.of fun v => a (e.symm v)).mulVecLin
  have row (v) : C.toMatrix'.row (e v) = a v := by ext j; simp [C]
  refine ⟨e, C, fun x v => by rw [← row_dotProduct, row, dotProduct], fun ρ nonneg lt =>
    matchings_give_decoder 𝔽 k n q ρ γ C (card ▸ Fintype.card_pos) nonneg lt fun j => ?_⟩
  obtain ⟨M, large, disjoint, good⟩ := h j
  refine ⟨M.image (Finset.map e.toEmbedding), ?_, ?_, ?_⟩
  · rwa [card_image_of_injective _ (Finset.map_injective _), Fintype.card_fin, ← card]
  · simpa [Set.Pairwise] using disjoint
  · simpa [Decodes, Set.image_image, row] using good

/-- A set decodes `j` if some combination of its vectors points along `e_j`. -/
theorem decodes_of_combination [DecidableEq V] {ι : Type} [Fintype ι] {a : V → Fin k → 𝔽} {j : Fin k} (p : ι → V)
    (c : ι → 𝔽) (h : ∀ i, ∑ s, c s * a (p s) i ≠ 0 ↔ j = i) : Decodes a (univ.image p) j := by
  have : Pi.single j 1 = (∑ s, c s * a (p s) j)⁻¹ • ∑ s, c s • a (p s) := by
    ext i
    by_cases e : j = i
    · simp [← e, Finset.sum_apply, (h j).2 rfl]
    · simp [Ne.symm e, Finset.sum_apply, not_not.1 (mt (h i).1 e)]
  rw [Decodes, this]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, mem_image_of_mem p (mem_univ s), rfl⟩))

/-! ## Codes that are decoded along lines -/

section
variable [NeZero m]

/-- The line through `v` in the direction `u`. -/
def line (u v : Fin d → ZMod m) : Finset (Fin d → ZMod m) := univ.image fun s : ZMod m => v + s • u

theorem add_smul_mem_line (u v : Fin d → ZMod m) (s : ZMod m) : v + s • u ∈ line u v := mem_image_of_mem _ (mem_univ s)

theorem line_eq_of_mem {u v w : Fin d → ZMod m} (h : w ∈ line u v) : line u w = line u v := by
  obtain ⟨s, -, rfl⟩ := mem_image.1 h
  ext x
  simp only [line, mem_image, mem_univ, true_and, add_assoc, ← add_smul]
  exact ⟨fun ⟨t, e⟩ => ⟨_, e⟩, fun ⟨t, e⟩ => ⟨t - s, by rwa [add_sub_cancel]⟩⟩

/-- The lines in one direction partition the space. So it is enough that each line in the direction `u j` contains a small
set that decodes `j`. -/
theorem hasMatchings_of_lines {a : (Fin d → ZMod m) → Fin k → 𝔽} (u : Fin k → Fin d → ZMod m)
    (h : ∀ j v, ∃ σ ⊆ line (u j) v, #σ ≤ q ∧ Decodes a σ j) : HasMatchings q (1 / m) a := by
  intro j
  have short (v) : #(line (u j) v) ≤ m := card_image_le.trans (by simp)
  have pick : ∀ L ∈ univ.image (line (u j)), ∃ σ ⊆ L, #σ ≤ q ∧ Decodes a σ j := forall_mem_image.2 fun v _ => h j v
  choose! σ sub small decodes using pick
  have lines : ∀ L ∈ univ.image (line (u j)), ∀ L' ∈ univ.image (line (u j)), L ≠ L' → Disjoint L L' := by
    refine forall_mem_image.2 fun v _ => forall_mem_image.2 fun w _ ne => disjoint_left.2 fun x hv hw => ?_
    exact ne ((line_eq_of_mem hv).symm.trans (line_eq_of_mem hw))
  have apart (L hL L' hL' ne) : Disjoint (σ L) (σ L') := (lines L hL L' hL' ne).mono (sub L hL) (sub L' hL')
  refine ⟨(univ.image (line (u j))).image σ, ?_, ?_, forall_mem_image.2 fun L hL => ⟨small L hL, decodes L hL⟩⟩
  · have cover : univ ⊆ (univ.image (line (u j))).biUnion id := fun v _ =>
      mem_biUnion.2 ⟨_, mem_image_of_mem _ (mem_univ v), by simpa using add_smul_mem_line (u j) v 0⟩
    have distinct : Set.InjOn σ (univ.image (line (u j)) :) := fun L hL L' hL' e => by_contra fun ne =>
      (decodes L hL).nonempty.ne_empty (disjoint_self.1 ((apart L hL L' hL' ne).mono_right e.le))
    rw [card_image_of_injOn distinct, one_div, inv_mul_le_iff₀' (Nat.cast_pos.2 (NeZero.pos m))]
    exact_mod_cast (card_le_card cover).trans (card_biUnion_le_card_mul _ id m (forall_mem_image.2 fun v _ => short v))
  · exact forall_mem_image.2 fun L hL => forall_mem_image.2 fun L' hL' ne => apart L hL L' hL' (mt (congrArg σ) ne)

open Polynomial in
/-- The code of Efremenko and of Dvir, Gopalan and Yekhanin, over `ℂ`. The `j`th entry of the vector at `v` is
`ω^(v ⬝ᵥ u' j)`, for a primitive `m`th root of unity `ω`. The decoder combines `q` points of a line, with the coefficients of
the polynomial that vanishes at `ω^y` for each nonzero value `y` of the inner products. If all values are allowed, it adds up
the whole line. -/
theorem IsMatchingVectorFamily.hasMatchings {u u' : Fin k → Fin d → ZMod m} (h : IsMatchingVectorFamily u u')
    {Y : Finset (ZMod m)} (few : #Y ≤ q) (values : ∀ i j, u i ⬝ᵥ u' j ∈ Y) :
    HasMatchings q (1 / m) fun (v : Fin d → ZMod m) j => (ZMod.stdAddChar (v ⬝ᵥ u' j) : ℂ) := by
  refine hasMatchings_of_lines u fun j v => ?_
  let P : ℂ[X] := ∏ y ∈ Y.erase 0, (X - C (ZMod.stdAddChar y))
  have degree : P.natDegree < q := by
    refine (natDegree_prod_le _ _).trans_lt (lt_of_lt_of_le ?_ few)
    simpa using card_erase_lt_of_mem ((h j j).2 rfl ▸ values j j)
  refine ⟨_, image_subset_iff.2 fun s _ => add_smul_mem_line _ v _, card_image_le.trans (by simp),
    decodes_of_combination (fun s : Fin q => v + ((s : ℕ) : ZMod m) • u j) (fun s => P.coeff s) fun i => ?_⟩
  have unit : ZMod.stdAddChar (v ⬝ᵥ u' i) ≠ 0 := norm_ne_zero_iff.1 (by rw [AddChar.norm_apply]; exact one_ne_zero)
  have eval : ∑ s : Fin q, P.coeff s * ZMod.stdAddChar ((v + ((s : ℕ) : ZMod m) • u j) ⬝ᵥ u' i) =
      ZMod.stdAddChar (v ⬝ᵥ u' i) * P.eval (ZMod.stdAddChar (u j ⬝ᵥ u' i)) := by
    rw [eval_eq_sum_range' degree, sum_range, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [add_dotProduct, smul_dotProduct, Nat.cast_smul_eq_nsmul, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow,
      mul_left_comm]
  rw [eval, mul_ne_zero_iff_left unit, ← h j i, eval_prod, prod_ne_zero_iff]
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero, ZMod.injective_stdAddChar.ne_iff, mem_erase]
  exact ⟨fun all => by_contra fun ne => all _ ⟨ne, values j i⟩ rfl, fun zero y hy => zero ▸ hy.1.symm⟩

end

/-- The definition can be met: there is a family of size `d` in dimension `d`. -/
theorem isMatchingVectorFamily_basis [Fact (1 < m)] :
    IsMatchingVectorFamily (fun i => (Pi.single i 1 : Fin d → ZMod m)) fun j => 1 - Pi.single j 1 := fun i j => by
  by_cases e : i = j <;> simp [e]

theorem matching_vector_code : MatchingVectorCode := by
  intro m d k u u' hm h
  have : NeZero m := ⟨by omega⟩
  simpa only [ZMod.stdAddChar_apply, ZMod.toCircle_apply] using
    (h.hasMatchings (Y := univ) (by simp) fun _ _ => mem_univ _).exists_code (by simp)

/-- The Hadamard code stores all the sums `± x₁ ± … ± x_k`. The decoder subtracts two that differ in one sign. -/
theorem hadamard_hasMatchings :
    HasMatchings 2 (1 / (2 : ℕ)) fun (v : Fin k → ZMod 2) j => (if v j = 0 then 1 else -1 : 𝔽) := by
  refine hasMatchings_of_lines (fun j => Pi.single j 1) fun j v => ⟨_, Subset.rfl, card_image_le.trans (by simp),
    decodes_of_combination _ (fun s => if s = 0 then 1 else -1) fun i => ?_⟩
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]
  by_cases e : j = i
  · rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v i) with hv | hv <;>
      simp [e, hv, show (1 + 1 : ZMod 2) = 0 by decide, ← two_mul (-1 : 𝔽), ← two_mul (1 : 𝔽)]
  · by_cases hv : v i = 0 <;> simp [e, Ne.symm e, hv]

theorem hadamard_code : HadamardCode := fun 𝔽 _ k => by
  simpa only [Nat.cast_two, ite_mul, one_mul, neg_mul] using
    (hadamard_hasMatchings (𝔽 := 𝔽) (k := k)).exists_code (n := 2 ^ k) (by simp)

/-! ## The size of a family -/

/-- **The remark that ends Section 4.3.** -/
theorem few_values_bound : FewValuesBound := by
  intro m r hm hr
  have : NeZero m := ⟨by omega⟩
  obtain ⟨c, c0, bound⟩ := matchings_bound r hr
  have r2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have logm := one_le_logb one_lt_two m2
  obtain ⟨m0, logm0⟩ : (0 : ℝ) < m ∧ 0 < logb 2 m := ⟨by linarith, by linarith⟩
  have p0 : (0 : ℝ) ≤ 1 - 1 / r := sub_nonneg.2 ((div_le_one r0).2 (by linarith))
  refine ⟨(c * logb 2 m * (1 + logb 2 m)) ^ (1 - 1 / r : ℝ) + (2 + logb 2 m), fun d k u u' Y hd h few values => ?_⟩
  rcases k.eq_zero_or_pos with rfl | k0
  · simpa using (exp_pos _).le
  have k1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 k0
  have d2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have logd := one_le_logb one_lt_two d2
  obtain ⟨d0, logd0⟩ : (0 : ℝ) < d ∧ 0 < logb 2 d := ⟨by linarith, by linarith⟩
  have one : 1 ≤ (d * logb 2 d) ^ (1 - 1 / r : ℝ) := one_le_rpow (one_le_mul_of_one_le_of_one_le (by linarith) logd) p0
  have main : logb 2 (1 / m * k) ≤ (c * logb 2 m * (1 + logb 2 m) * (d * logb 2 d)) ^ (1 - 1 / r : ℝ) + 2 := by
    rcases le_total (1 / m * k : ℝ) 4 with small | large
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      simpa using (logb_le_iff_le_pow (k := 2) (x := 1 / m * k) one_lt_two (by positivity)).2 (by linarith)
    -- Apply Proposition 4.4 to the code, which has `log n = d log m`.
    have key := bound ℂ _ k _ _ (h.hasMatchings few values) large
    have loglog : logb 2 (d * logb 2 m) ≤ (1 + logb 2 m) * logb 2 d := by
      rw [logb_mul d0.ne' logm0.ne']
      linarith [logb_two_le_self logm0.le, le_mul_of_one_le_right logm0.le logd]
    rw [show (Fintype.card (Fin d → ZMod m) : ℝ) = m ^ d by simp, logb_pow] at key
    have L0 : 0 ≤ logb 2 (1 / m * k) := by linarith [two_le_logb large]
    have inverse : (r / (r - 1) * (1 - 1 / r) : ℝ) = 1 := by have := (cast_sub_one_pos hr).ne'; field_simp
    refine le_add_of_le_of_nonneg ?_ zero_le_two
    calc _ = (logb 2 (1 / m * k) ^ (r / (r - 1) : ℝ)) ^ (1 - 1 / r : ℝ) := by rw [← rpow_mul L0, inverse, rpow_one]
      _ ≤ _ := rpow_le_rpow (rpow_nonneg L0 _)
        (by linarith [mul_le_mul_of_nonneg_left loglog (show 0 ≤ c * d * logb 2 m by positivity)]) p0
  rw [logb_mul (by positivity) (by linarith), logb_one_div, mul_rpow (by positivity) (by positivity)] at main
  rw [← log_le_iff_le_exp (by linarith)]
  linarith [log_le_logb_two k1, le_mul_of_one_le_right logm0.le one]

/-- **Corollary 1.3.** The inner products take at most `m` values. -/
theorem matching_vector_bound : MatchingVectorBound := by
  intro m hm
  have : NeZero m := ⟨by omega⟩
  exact (few_values_bound m m hm hm).imp fun c bound d k u u' hd h =>
    bound d k u u' univ hd h (by simp) fun _ _ => mem_univ _

theorem IsMatchingVectorFamily.le_pow [NeZero m] {u u' : Fin k → Fin d → ZMod m} (h : IsMatchingVectorFamily u u') :
    k ≤ m ^ d := by
  simpa using Fintype.card_le_of_injective u fun i j e => (h i j).1 (e ▸ (h j j).2 rfl)

theorem no_nearly_exponential_families : NoNearlyExponentialFamilies := by
  intro m c hm c0
  have : NeZero m := ⟨by omega⟩
  obtain ⟨C, bound⟩ := matching_vector_bound m hm
  obtain ⟨C', C0, le⟩ : ∃ C' : ℝ, 0 < C' ∧ C ≤ C' := ⟨max 1 C, by simp, le_max_right _ _⟩
  have m1 : (1 : ℝ) < m := Nat.one_lt_cast.2 hm
  have p0 : (0 : ℝ) < 1 - 1 / m := sub_pos.2 ((div_lt_one (by linarith)).2 m1)
  have p1 : (1 - 1 / m : ℝ) < 1 := sub_lt_self _ (one_div_pos.2 (by linarith))
  generalize (1 - 1 / m : ℝ) = p at p0 p1 bound
  have beats : ∀ᶠ s : ℕ in atTop, C' * (c * s * logb 2 s * logb 2 (c * s * logb 2 s)) ^ p < s / 2 := by growth
  filter_upwards [beats, eventually_ge_atTop m] with s beats large d u u' hd h
  have d2 : 2 ≤ d := (Nat.pow_lt_pow_iff_right hm).1
    (by simpa using (large.trans_lt Nat.lt_two_pow_self).trans_le h.le_pow)
  have d1 : (1 : ℝ) < d := Nat.one_lt_cast.2 d2
  obtain ⟨d0, logd⟩ : (0 : ℝ) < d ∧ 0 < logb 2 d := ⟨by linarith, logb_pos one_lt_two d1⟩
  have size := bound d _ u u' d2 h
  rw [Nat.cast_pow, Nat.cast_two, ← log_le_iff_le_exp (by positivity), log_pow] at size
  have mono := mul_le_mul le (rpow_le_rpow (by positivity)
    (mul_le_mul hd (logb_two_le_logb_two d0 hd) logd.le (by linarith)) p0.le) (by positivity) C0.le
  linarith [mul_le_mul_of_nonneg_left half_lt_log_two.le s.cast_nonneg]

end RealLDC
