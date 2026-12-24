import AffineExtractors.Ladder
import AffineExtractors.OwnSeed
import AffineExtractors.Recursion.Sizes

/-!
# Every level of the recursion is an extractor

Section A.2. One recursive call keeps half of the dimension, so its seeds are almost uniform and one of them is good
(`pr_no_good_seed`). For fixed seeds, one good seed makes the whole sum ignore lower degree (`combine_ignores`). And the
seeds do have lower degree (`level_degree`), so the source may choose them.
-/

noncomputable section

namespace AffineExtractors.Recursion

open Finset Module

variable {C : Recursion} {j l l' : ℕ} {U : Submodule 𝔽₂ (BitString l)}

/-- **Lemma A.5.** -/
theorem level_degree (h : C.Fits j) : MapDegreeLE (C.level j) (2 * C.R (j + 1)) := by
  induction j with
  | zero =>
    have := le_of_add_le_right h.seeds_lt_R
    exact (rung_degree (by omega)).mono (by rw [R_succ]; linarith [Nat.mul_le_mul_right (C.R 0) h.six_le])
  | succ j ih =>
    have := h.seeds_lt_R
    show MapDegreeLE (fun y => C.combine (C.R (j + 1)) (fun b => C.level j (window C.χ (C.width j) b y)) y) _
    unfold combine
    refine .sum fun i _ t => ?_
    have seed : MapDegreeLE (n := C.width (j + 1) * C.χ)
        (fun y => C.split (C.level j (window C.χ (C.width j) i.divNat y)) i.modNat) (2 * C.R (j + 1)) :=
      fun _ => (ih (h.mono j.le_succ)).comp_linear _ _
    refine (seed.select fun z => (rung_degree (R := C.R (j + 1) + i) (by omega)).comp_linear (folded C.e z) t).mono ?_
    rw [Fintype.card_fin, R_succ C (j + 1)]
    linarith [Nat.mul_le_mul_right (C.R (j + 1)) h.six_le, i.2, Nat.zero_le (C.R (j + 1))]

/-- **Lemma A.4.** The rungs in use need only a `1/K'` part of the dimension `e`. -/
theorem base_ignores (h : C.Fits j) {i : ℕ} (hi : i ≤ C.K * C.r) (long : C.e ≤ l') (short : l' ≤ 4 * C.e * C.χ)
    (A : BitString l →ₗ[𝔽₂] BitString l') (rank : C.e ≤ C.K * C.r * finrank 𝔽₂ (U.map A)) (x₀ : BitString l) :
    Ignores (affineSource x₀ U) (2 * (C.R j + i) + 2) (2⁻¹ ^ ((C.K + 2) * C.m)) fun y =>
      rung C.m C.T (C.R j + i) (A y) := by
  have := h.seeds_lt_R
  have := h.R_le
  refine rung_ignores (le_trans (by norm_num) h.seven_le_T) (le_add_right h.le_R) (h.m_le_e.trans long)
    ((h.room (by omega) (by omega)).trans long) A ?_ x₀
  rw [T, m]
  linarith [Nat.mul_le_mul_right C.χ rank]

/-- If one of `K` linear maps has rank `e`, then one of them has rank `e / K` even after all the later maps are frozen.
Otherwise we could freeze them all, from the last down, and lose fewer than `e` dimensions. -/
theorem exists_private_rank {K e : ℕ} (A : Fin K → BitString l →ₗ[𝔽₂] BitString l') (good : Fin K)
    (rank : e ≤ finrank 𝔽₂ (U.map (A good))) :
    ∃ i, ∃ W ≤ U, (∀ i' > i, W ≤ LinearMap.ker (A i')) ∧ e ≤ K * finrank 𝔽₂ (W.map (A i)) := by
  by_contra! cheap
  have freeze (t) (ht : t ≤ K) : ∃ W ≤ U, (∀ i : Fin K, K ≤ i + t → W ≤ LinearMap.ker (A i)) ∧
      K * finrank 𝔽₂ U + t ≤ K * finrank 𝔽₂ W + t * e := by
    induction t with
    | zero => exact ⟨U, le_rfl, by omega, by omega⟩
    | succ t ih =>
      obtain ⟨W, le, frozen, dim⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i : Fin K, i + (t + 1) = K := ⟨⟨K - (t + 1), by omega⟩, Nat.sub_add_cancel ht⟩
      refine ⟨W ⊓ LinearMap.ker (A i), inf_le_left.trans le, fun i' hi' => ?_, ?_⟩
      · obtain rfl | later : i' = i ∨ K ≤ i' + t := by omega
        exacts [inf_le_right, inf_le_left.trans (frozen i' later)]
      · rw [← Submodule.finrank_map_add_finrank_inf_ker (A i) W] at dim
        linarith [cheap i W le fun i' hi' => frozen i' (by omega)]
  obtain ⟨W, le, frozen, dim⟩ := freeze K le_rfl
  have lost : e + finrank 𝔽₂ W ≤ finrank 𝔽₂ U :=
    (Nat.add_le_add rank (Submodule.finrank_mono (le_inf le (frozen good (by omega))))).trans_eq
      (Submodule.finrank_map_add_finrank_inf_ker (A good) U)
  linarith [Nat.mul_le_mul_left K lost, good.pos]

/-- One of the seeds in the output `v` keeps `e` dimensions of `U`. -/
def HasGoodSeed (C : Recursion) (U : Submodule 𝔽₂ (BitString l)) (v : BitString C.m) : Prop :=
  ∃ p, C.e ≤ finrank 𝔽₂ (U.map (folded C.e (C.split v p)))

/-- **Lemma A.6.** For fixed seeds of which one is good, the sum ignores lower degree. Some summand still has enough
rank when those above it are frozen, and it ignores those below it. -/
theorem combine_ignores (h : C.Fits j) (x₀ : BitString l) (ζ : Fin C.K → BitString C.m)
    (good : ∃ b, C.HasGoodSeed U (ζ b)) :
    Ignores (affineSource x₀ U) (2 * C.R j) (2⁻¹ ^ ((C.K + 2) * C.m)) (C.combine (C.R j) ζ) := fun c hc => by
  let A (i : Fin (C.K * C.r)) := folded (l := l) C.e (C.split (ζ i.divNat) i.modNat)
  let term (i : Fin (C.K * C.r)) (y) := c ⬝ᵥ rung C.m C.T (C.R j + i) (A i y)
  obtain ⟨b, p, good⟩ := good
  obtain ⟨index, eq⟩ := finProdFinEquiv.symm.surjective (b, p)
  obtain ⟨i, W, le, frozen, rank⟩ := exists_private_rank (U := U) (e := C.e) A index (by cases eq; exact good)
  have own (x) : Uncorrelated (affineSource x W) _ _ (term i) :=
    base_ignores h i.2.le (Nat.le_mul_of_pos_right _ h.χ_pos) (by gcongr; omega) (A i) rank x c hc
  have below : HasDegreeLE (fun y => ∑ i' with i' < i, term i' y) (2 * (C.R j + i) + 2) := .sum fun i' hi' =>
    (((rung_degree (by have := h.seeds_lt_R; omega)).comp_linear (A i')).dotProduct c).mono
      (by have := (mem_filter.1 hi').2; omega)
  have above (y w) (hw : w ∈ W) : ∑ i' with i < i', term i' (y + w) = ∑ i' with i < i', term i' y :=
    sum_congr rfl fun i' hi' => by
      simp only [term, map_add, LinearMap.mem_ker.1 (frozen i' (mem_filter.1 hi').2 hw), add_zero]
  have whole := Uncorrelated.add_frozen (g := fun y => ∑ i' with i < i', term i' y)
    (fun x => (own x).add_lower below) le above x₀
  refine (whole.mono (by omega) le_rfl).congr fun y => ?_
  rw [combine, dotProduct_sum, ← Fintype.sum_ite_eq i (term · y), sum_filter, sum_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i' _ => ?_
  split_ifs <;> first | omega | simp only [add_zero, zero_add, term, A]

/-- A uniform output has a good seed, except with probability `2 ^ (-m/2)`. -/
theorem pr_no_good_seed (h : C.Fits j) {U : Submodule 𝔽₂ (BitString (C.width j * C.χ))} (large : C.e ≤ finrank 𝔽₂ U) :
    ((unif _).pr fun v => ¬C.HasGoodSeed U v) ≤ 2 ^ (-(C.m / 2 : ℝ)) := by
  let Bad (z : BitString C.χ) := finrank 𝔽₂ (U.map (folded C.e z)) < C.e
  have one : (unif _).pr Bad ^ 2 ≤ 2⁻¹ ^ C.χ := by
    have few := (Nat.pow_le_pow_left (card_lossy_le (χ := C.χ) (by have := h.length_lt; omega) large) 2).trans h.few_bad
    rw [pr_unif, card_bitString, div_pow, sq ((2 ^ C.χ : ℕ) : ℝ), ← div_div, inv_pow, ← one_div]
    exact div_le_div₀ zero_le_one (div_le_one_of_le₀ (by exact_mod_cast few) (Nat.cast_nonneg _))
      (by positivity) (by simp)
  have all : ((unif _).pr fun v => ¬C.HasGoodSeed U v) = (unif _).pr Bad ^ C.r := by
    simp only [HasGoodSeed, not_exists, not_le]
    refine (pr_unif_equiv ((finProdFinEquiv.symm.arrowCongr (.refl 𝔽₂)).trans (.curry (Fin C.r) (Fin C.χ) 𝔽₂))
      fun z => ∀ p, Bad (z p)).trans ?_
    rw [pr_unif_forall, Fintype.card_fin]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc _ ≤ (2⁻¹ ^ C.χ : ℝ) ^ C.r := by rw [all, pow_right_comm]; gcongr
    _ = _ := by
        rw [← pow_mul', ← Real.rpow_mul_natCast zero_le_two, ← m]
        simp [Real.rpow_neg]

/-- **Proposition A.7.** -/
theorem level_extracts (h : C.Fits j) :
    IsAffineExtractor (2 ^ j * C.e) ((j + 1) * (2 * 2 ^ (-(C.m / 2 : ℝ)))) (C.level j) := by
  -- The price of letting the source choose the seeds.
  have price : (2 ^ (C.K * C.m) : ℕ) * (2 ^ C.m * 2⁻¹ ^ ((C.K + 2) * C.m)) ≤ (2 : ℝ) ^ (-(C.m / 2 : ℝ)) :=
    calc _ = (2 : ℝ) ^ (-C.m : ℝ) := by simp [Real.rpow_neg, add_mul, two_mul, pow_add, field]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (half_le_self C.m.cast_nonneg))
  induction j with
  | zero =>
    intro x₀ U large
    have ignores := base_ignores (U := U) h (Nat.zero_le _)
      (le_mul_of_le_of_one_le (by rw [width, pow_zero]; omega) h.χ_pos) (by simp [width]) .id (by
        rw [Submodule.map_id]
        exact le_mul_of_one_le_of_le (Nat.mul_pos h.K_pos (Nat.pos_of_mul_pos_right h.m_pos)) (by simpa using large)) x₀
    refine (ignores.close_unif (by positivity)).mono ?_
    have := (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 Nat.one_le_two_pow)).trans price
    linarith [Real.rpow_nonneg zero_le_two (-(C.m / 2 : ℝ)), Nat.cast_zero (R := ℝ)]
  | succ j ih =>
    refine .of_finrank_eq fun x₀ U dim => ?_
    have below := h.mono j.le_succ
    let calls (y : BitString (C.width (j + 1) * C.χ)) (q : Fin C.K × Fin C.m) :=
      C.level j (window C.χ (C.width j) q.1 y) q.2
    -- Step 1: one call keeps half of the dimension, and so almost always returns a good seed.
    obtain ⟨b, hb, half⟩ := exists_window (K := C.K) (e := C.width j) h.length_lt (by unfold K width; ring) dim
      (Nat.mul_pos (by positivity) (h.m_pos.trans_le h.m_le_e)) <|
        calc 2 * (2 ^ (j + 1) * C.e) = 4 * C.e * 2 ^ j := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans (by norm_num) h.le_m) j)
    have likely := ((ih below).close_comp (window C.χ (C.width j) b) x₀ (U := U)
      (Nat.le_of_mul_le_mul_left (by rwa [← mul_assoc, ← pow_succ']) two_pos)).pr_le fun v => ¬C.HasGoodSeed U v
    have uniform := pr_no_good_seed h (dim.ge.trans' (Nat.le_mul_of_pos_left _ (by positivity)))
    -- Steps 2 and 3: the calls have lower degree than the sum, so the source may choose them.
    have low : MapDegreeLE calls (2 * C.R (j + 1)) := fun q => (level_degree below).comp_linear _ q.2
    refine (low.lowDegreeChoice.close_unif (by positivity) fun ζ => combine_ignores h x₀ (Function.curry ζ)).mono ?_
    have one_call := (affineSource x₀ U).pr_mono
      fun y (none : ¬∃ b, C.HasGoodSeed U (Function.curry (calls y) b)) good => none ⟨⟨b, hb⟩, good⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_succ j]
    linarith [one_call.trans likely]

end AffineExtractors.Recursion
