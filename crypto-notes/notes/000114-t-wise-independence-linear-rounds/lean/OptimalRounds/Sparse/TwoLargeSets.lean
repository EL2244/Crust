import OptimalRounds.Sparse.FewWords

/-!
# Two large sets of words (Lemma 12.5)

A slow bias is a function of a few words, plus a correction on the tuples in which two states agree on all the other
words. Between two slow biases, a cipher has a tiny norm as soon as it resists differential and linear cryptanalysis.
The differential probabilities make the corrections negligible, and the linear potentials deal with the few words.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence
open scoped RealInnerProductSpace

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {b t r d : ℕ} {K K' : Finset Pos} {R : Perm (State Pos b)}
  {E : Law (State Pos b → State Pos b)} {f g u u' : TupleSpace (State Pos b) t} {ζ y η : ℝ}

/-! ## Differences: the cipher rarely creates a collision -/

theorem MEDPAtMost.one_le [Nontrivial (State Pos b)] (h : MEDPAtMost E ζ) : 1 ≤ (2 ^ b) ^ Fintype.card Pos * ζ := by
  obtain ⟨x, x', ne⟩ := exists_pair_ne (State Pos b)
  simpa using E.pr_exists_le_card_mul_const fun Δ => h x x' Δ ne

theorem MEDPAtMost.pr_agree_le (h : MEDPAtMost E ζ) (K : Finset Pos) {x x' : State Pos b} (ne : x ≠ x') :
    (E.pr fun e => ∀ i ∈ K, e x i = e x' i) ≤ (2 ^ b) ^ #Kᶜ * ζ :=
  calc (E.pr fun e => ∀ i ∈ K, e x i = e x' i)
    _ ≤ E.pr fun e => ∃ Δ ∈ statesOn b Kᶜ, e x + e x' = Δ := E.pr_mono fun e agree =>
      ⟨_, mem_statesOn.2 fun i hi => by rw [Pi.add_apply, agree i (by simpa using hi), ZModModule.add_self], rfl⟩
    _ ≤ #(statesOn b Kᶜ) * ζ := E.pr_exists_mem_le_card_mul _ fun Δ _ => h x x' Δ ne
    _ = (2 ^ b) ^ #Kᶜ * ζ := by rw [card_statesOn]; push_cast; rfl

/-- If the cipher rarely takes a tuple in the support of `f` into the set `P`, then little of `𝓔 f` lies in `P`. -/
theorem sq_norm_restrict_cipherOp_le (P : (Fin t → State Pos b) → Prop) {p : ℝ}
    (rare : ∀ x, f x ≠ 0 → ((iterated R r).pr fun e => P fun j => e (x j)) ≤ p) :
    ‖restrict P (cipherOp t R r f)‖ ^ 2 ≤ p * ‖f‖ ^ 2 := by
  classical
  calc ‖restrict P (cipherOp t R r f)‖ ^ 2
    _ ≤ ∑ z, (unif (Fin (r + 1) → State Pos b)).ex fun keys =>
          (if P z then 1 else 0) * tuples _ t (keyAlternating (fun _ => R) r keys) f z ^ 2 := by
      rw [sq_norm_restrict]
      refine sum_le_sum fun z _ => ?_
      split_ifs
      · simpa only [cipherOp_apply, one_mul] using Law.ex_sq_le _ _
      · simp only [zero_mul, Law.ex_const, le_rfl]
    _ = ∑ x, ((iterated R r).pr fun e => P fun j => e (x j)) * f x ^ 2 := by
      simp only [withRandomKeys, Law.pr_eq, ex_law, ← Law.ex_mul_const]
      rw [← Law.ex_sum, ← Law.ex_sum]
      refine Law.ex_congr _ fun keys => ?_
      generalize keyAlternating (fun _ => R) r keys = e
      refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun x => ?_).symm
      exact congrArg (fun x' => (if P fun j => e (x j) then 1 else 0) * f x' ^ 2)
        (funext fun j => (e.symm_apply_apply (x j)).symm)
    _ ≤ p * ‖f‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
      refine sum_le_sum fun x _ => ?_
      by_cases zero : f x = 0
      · simp [zero]
      · exact mul_le_mul_of_nonneg_right (rare x zero) (sq_nonneg _)

theorem MEDPAtMost.norm_onCollisions_le (h : MEDPAtMost (iterated R r) ζ) (hζ : 0 ≤ ζ) (hη : 0 ≤ η)
    (small : t ^ 2 * ((2 ^ b) ^ #Kᶜ * ζ) ≤ η ^ 2) (distinct : ∀ x, ¬Injective x → f x = 0) :
    ‖onCollisions K (cipherOp t R r f)‖ ≤ η * ‖f‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc ‖onCollisions K (cipherOp t R r f)‖ ^ 2
    _ ≤ t ^ 2 * ((2 ^ b) ^ #Kᶜ * ζ * ‖f‖ ^ 2) := sq_norm_onCollisions_le (by positivity) fun j j' ne =>
      sq_norm_restrict_cipherOp_le _ fun x nonzero => h.pr_agree_le K ((not_not.1 (mt (distinct x) nonzero)).ne ne)
    _ ≤ (η * ‖f‖) ^ 2 := by rw [← mul_assoc, mul_pow]; gcongr

/-! ## Masks: the few words at the two ends are nearly independent -/

theorem MELPAtMost.inner_le (h : MELPAtMost (iterated R r) (y ^ 2)) (hy : 0 ≤ y) (hu : Ignores K u)
    (hu' : Ignores K' u') (hK : #Kᶜ ≤ d) (hK' : #K'ᶜ ≤ d) :
    ⟪u', cipherOp t R r u⟫ ≤ (∑ x, u x) * (∑ x, u' x) / Fintype.card (Fin t → State Pos b) +
      ((2 ^ b) ^ d) ^ 2 * y * ((‖u‖ ^ 2 + ‖u'‖ ^ 2) / 2) := by
  have mean : ⟪u', cipherOp t R r u⟫ =
      (unif (Fin (r + 1) → State Pos b)).ex fun keys => ⟪u', tuples _ t (keyAlternating (fun _ => R) r keys) u⟫ := by
    simp only [inner_eq_sum, cipherOp_apply, Law.ex_sum, Law.ex_const_mul]
  refine (mean.trans_le (Law.ex_mono _ fun keys => inner_tuples_le hu hu' _)).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_mul_const]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (ex_totalCorrelation_le (fun α β hβ => h α β (ne_of_mem_erase hβ)) hy hK hK') (by positivity))

/-! ## The two parts together -/

/-- The bias `f` is the function `u` of the words outside `K`, except on the collisions, where `u` is small. -/
structure NearlyIgnores (K : Finset Pos) (η : ℝ) (f u : TupleSpace (State Pos b) t) : Prop where
  ignores : Ignores K u
  norm_le : ‖u‖ ≤ 2
  collisions : ‖onCollisions K u‖ ≤ 2 * η
  mean : (∑ x, u x) ^ 2 ≤ 9 * η ^ 2 * Fintype.card (Fin t → State Pos b)
  correction : ∀ v, |⟪f - u, v⟫| ≤ 3 * ‖onCollisions K v‖

theorem Forgets.nearlyIgnores (forgets : Forgets K f) (hf : f ∈ biases _ t) (unit : ‖f‖ ≤ 1) (hη : 0 ≤ η)
    (half : η ≤ 1 / 2) (birthday : (t : ℝ) ^ 2 / (2 ^ b) ^ #K ≤ η ^ 2) : ∃ u, NearlyIgnores K η f u := by
  obtain ⟨u, ignores, agrees, short⟩ := forgets.exists_ignores (birthday.trans (by nlinarith))
  have rare {v : TupleSpace (State Pos b) t} (hv : Ignores K v) : ‖onCollisions K v‖ ≤ η * ‖v‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hv.sq_norm_onCollisions_le.trans (by rw [mul_pow]; gcongr))
  have correction (v) : |⟪f - u, v⟫| ≤ 3 * ‖onCollisions K v‖ := by
    have supported : onCollisions K (f - u) = f - u :=
      restrict_eq_self fun x hx => sub_eq_zero.2 (agrees x (not_not.1 hx))
    rw [← supported, (isProjection_restrict _).isSymmetric]
    exact (abs_real_inner_le_norm _ _).trans (by gcongr; linarith [norm_sub_le f u])
  refine ⟨u, ignores, by linarith, (rare ignores).trans (by nlinarith), ?_, correction⟩
  -- The mean of `f` is zero, so that of `u` comes from the collisions alone.
  let one : TupleSpace (State Pos b) t := .toLp 2 fun _ => 1
  have total : ⟪f - u, one⟫ = -∑ x, u x := by simp [one, inner_eq_sum, sum_sub_distrib, hf.2]
  have size : ‖one‖ ^ 2 = Fintype.card (Fin t → State Pos b) := by simp [EuclideanSpace.real_norm_sq_eq, one]
  calc (∑ x, u x) ^ 2 = |⟪f - u, one⟫| ^ 2 := by rw [total, sq_abs, neg_sq]
    _ ≤ (3 * (η * ‖one‖)) ^ 2 := by
      gcongr
      exact (correction one).trans (by linarith [rare (v := one) fun _ _ _ => rfl])
    _ = _ := by rw [← size]; ring

theorem two_large_sets_unit [Nontrivial (State Pos b)] (ht : 0 < t) (hy : 0 ≤ y)
    (medp : BothWays R fun R => MEDPAtMost (iterated R r) (y ^ 2)) (melp : MELPAtMost (iterated R r) (y ^ 2))
    (hf : f ∈ biases _ t ∧ Slow d f) (hg : g ∈ biases _ t ∧ Slow d g) (f_unit : ‖f‖ ≤ 1) (g_unit : ‖g‖ ≤ 1) :
    ⟪g, cipherOp t R r f⟫ ≤ 24 * (t * (((2 ^ b) ^ d) ^ 2 * y)) := by
  classical
  have masks : ((2 ^ b) ^ d) ^ 2 * y ≤ t * (((2 ^ b) ^ d) ^ 2 * y) :=
    le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 ht)
  have small {K : Finset Pos} (hK : #Kᶜ ≤ d) :
      t ^ 2 * ((2 ^ b) ^ #Kᶜ * y ^ 2) ≤ (t * (((2 ^ b) ^ d) ^ 2 * y)) ^ 2 := by
    rw [mul_pow, mul_pow, ← pow_mul _ d, ← pow_mul _ (d * 2)]
    have : ((2 : ℝ) ^ b) ^ #Kᶜ ≤ (2 ^ b) ^ (d * 2 * 2) := pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg y)) (sq_nonneg _)
  have hη : 0 ≤ t * (((2 ^ b) ^ d) ^ 2 * y) := by positivity
  generalize t * (((2 ^ b) ^ d) ^ 2 * y) = η at *
  obtain large | half := le_total (1 / 2) η
  · have := mul_le_one₀ g_unit (norm_nonneg _) ((norm_cipherOp_le R r f).trans f_unit)
    linarith [real_inner_le_norm g (cipherOp t R r f)]
  have birthday (K : Finset Pos) : (t : ℝ) ^ 2 / (2 ^ b) ^ #K ≤ t ^ 2 * ((2 ^ b) ^ #Kᶜ * y ^ 2) := by
    rw [div_le_iff₀ (by positivity), mul_assoc, mul_right_comm, ← pow_add, card_compl_add_card]
    exact le_mul_of_one_le_right (sq_nonneg _) medp.forward.one_le
  obtain ⟨hf, K, hK, f_forgets⟩ := hf
  obtain ⟨hg, K', hK', g_forgets⟩ := hg
  obtain ⟨u, hu⟩ := f_forgets.nearlyIgnores hf f_unit hη half ((birthday K).trans (small hK))
  obtain ⟨u', hu'⟩ := g_forgets.nearlyIgnores hg g_unit hη half ((birthday K').trans (small hK'))
  -- The correction to `f` meets only the collisions that the inverse cipher creates from `g`.
  have first : ⟪f - u, cipherOp t R⁻¹ r g⟫ ≤ 3 * η := by
    have := medp.backward.norm_onCollisions_le (sq_nonneg y) hη (small hK) hg.1
    nlinarith [(abs_le.1 (hu.correction (cipherOp t R⁻¹ r g))).2]
  -- The correction to `g` meets the collisions that the cipher creates from `u`, and those that `u` had already.
  have second : ⟪g - u', cipherOp t R r u⟫ ≤ 12 * η := by
    have created := medp.forward.norm_onCollisions_le (f := u - onCollisions K u) (sq_nonneg y) hη (small hK')
      fun x hx => by
        have collides : ¬DistinctOn K x := fun distinct => hx fun j j' same => distinct j j' fun i _ => congrFun same i
        rw [PiLp.sub_apply, restrict_apply, ite_eq_left collides, sub_self]
    have rest : ‖u - onCollisions K u‖ ≤ 2 := ((isProjection_restrict _).compl.norm_le u).trans hu.norm_le
    have old : ‖onCollisions K' (cipherOp t R r (onCollisions K u))‖ ≤ 2 * η :=
      ((isProjection_restrict _).norm_le _).trans ((norm_cipherOp_le _ _ _).trans hu.collisions)
    rw [map_sub, map_sub] at created
    have := (norm_sub_norm_le _ _).trans (created.trans (mul_le_mul_of_nonneg_left rest hη))
    linarith [(abs_le.1 (hu'.correction (cipherOp t R r u))).2]
  -- What is left concerns the few words.
  have third : ⟪u', cipherOp t R r u⟫ ≤ 9 * η ^ 2 + η * 4 := by
    refine (melp.inner_le hy hu.ignores hu'.ignores hK hK').trans (add_le_add ?_ ?_)
    · rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
      nlinarith only [hu.mean, hu'.mean, sq_nonneg (∑ x, u x - ∑ x, u' x)]
    · refine mul_le_mul masks ?_ (by positivity) hη
      nlinarith only [hu.norm_le, hu'.norm_le, norm_nonneg u, norm_nonneg u']
  rw [← inner_cipherOp, real_inner_comm, map_sub, inner_sub_right] at first
  rw [inner_sub_left] at second
  nlinarith only [first, second, third, hη, half]

theorem Slow.smul (h : Slow d f) (c : ℝ) : Slow d (c • f) :=
  h.imp fun _ hK => ⟨hK.1, fun x x' hx hx' same => congrArg (c * ·) (hK.2 x x' hx hx' same)⟩

/-- **Lemma 12.5.** Between two biases that forget all but `d` words, a cipher whose MEDP and MELP are at most `y²` has
norm `O(t q^(2d) y)`. The factor `t` is the reason why Theorem 11.2 needs `t ≤ 2 ^ (c n)`. -/
theorem two_large_sets [Nontrivial (State Pos b)] (ht : 0 < t) (hy : 0 ≤ y)
    (medp : BothWays R fun R => MEDPAtMost (iterated R r) (y ^ 2)) (melp : MELPAtMost (iterated R r) (y ^ 2))
    (hf : f ∈ biases _ t ∧ Slow d f) (hg : g ∈ biases _ t ∧ Slow d g) :
    ⟪g, cipherOp t R r f⟫ ≤ 24 * (t * (((2 ^ b) ^ d) ^ 2 * y)) * ‖g‖ * ‖f‖ := by
  obtain rfl | f_ne := eq_or_ne f 0
  · simp
  obtain rfl | g_ne := eq_or_ne g 0
  · simp
  have unit {v : TupleSpace (State Pos b) t} (ne : v ≠ 0) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by simp [norm_smul, ne]
  have bound := two_large_sets_unit ht hy medp melp ⟨Submodule.smul_mem _ _ hf.1, hf.2.smul _⟩
    ⟨Submodule.smul_mem _ _ hg.1, hg.2.smul _⟩ (unit f_ne) (unit g_ne)
  rwa [map_smul, real_inner_smul_left, real_inner_smul_right, inv_mul_le_iff₀' (norm_pos_iff.2 g_ne),
    inv_mul_le_iff₀' (norm_pos_iff.2 f_ne)] at bound

end OptimalRounds.Sparse
