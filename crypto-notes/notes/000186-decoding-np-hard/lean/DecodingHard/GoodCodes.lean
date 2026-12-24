import DecodingHard.Hardness
import Shared.Algebra.Codes.Random
import Shared.Probability.Concentration.HammingBall

/-!
# Codes near the Gilbert–Varshamov bound (Section 6.3)

Three steps turn the hard code into a good one. We sum several coordinates, to move the heavy words close to relative weight
1/2. We repeat every coordinate, to make room. Then we raise the rate with random generators.
-/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem Finset Matrix LinearCode

/-- A linear map that takes polynomial time can be applied to an instance in polynomial time. -/
theorem exists_image {ι : Instance → Type} [∀ I, Coded (ι I)] [∀ I, Fintype (ι I)] (σ : ∀ I : Instance, Word I.N →ₗ[F2] ι I → F2)
    (hσ : PTime (ext enc fun I : Instance => Word I.N) fun x => σ x.1 x.2) :
    ∃ g : Instance → Instance, PolyTime g ∧ ∀ I, (g I).N = Fintype.card (ι I) ∧ (g I).k ≤ I.k ∧ ∀ {Q light heavy},
      Reflects Q (I.code.map (σ I)) (σ I I.y) light heavy → Reflects Q (g I).code (g I).y light heavy := by
  have hG : PTime enc fun I : Instance => I.G := by polytime
  obtain ⟨g, hg, spec⟩ := exists_instance (e := enc) (A := fun I : Instance => .of fun j => σ I (I.G j)) (y := fun I => σ I I.y)
    (.matrixOf (.lam hG.rows.listed (PTime.substAlong (f := fun I u => σ I u) hσ Sigma.fst ptree_ext hG.rows.unlam)))
    (PTime.subst (f := fun I u => σ I u) hσ (by polytime))
  exact ⟨g, hg.polyTime, fun I => ⟨(spec I).1, (spec I).2.1.trans_eq (Fintype.card_fin _),
    fun h => (spec I).2.2 (map_ofGenerator (σ I) I.G ▸ h)⟩⟩

/-! ## Summing coordinates -/

/-- The sums of all `ℓ`-tuples of coordinates. -/
def sums (N ℓ : ℕ) : Word N →ₗ[F2] (Fin ℓ → Fin N) → F2 where
  toFun u i := ∑ j, u (i j)
  map_add' _ _ := funext fun _ => sum_add_distrib
  map_smul' _ _ := funext fun _ => (mul_sum ..).symm

theorem rwt_sums {N : ℕ} (pos : 0 < N) (ℓ : ℕ) (u : Word N) : rwt (sums N ℓ u) = (1 - (1 - 2 * rwt u) ^ ℓ) / 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
  rw [rwt_eq_pr, rwt_eq_pr, unif_pi]
  exact (piling_up_pr (fun _ : Fin ℓ => unif (Fin N)) univ fun _ => u).trans (by simp)

/-- **Proposition 6.3.** The heavy words can be made as nearly balanced as we like. -/
theorem exists_balanced {θ : ℝ} (hθ : 0 < θ) : ∃ f : QuadraticSystem → Instance, PolyTime f ∧
    ∀ Q, 0 < (f Q).N ∧ Reflects Q (f Q).code (f Q).y θ (Set.Icc (1 / 2 - θ) (1 / 2 + θ)) := by
  obtain ⟨ℓ, small⟩ := exists_pow_lt_of_lt_one hθ (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨f, hf, gap⟩ := exists_gap (θ := θ / (ℓ + 1)) (by positivity)
  have tuples := (show Listed enc fun I : Instance => Fin I.N by polytime).piConst (Fin ℓ)
  obtain ⟨g, hg, image⟩ := exists_image (fun I => sums I.N ℓ)
    (show PTime _ fun (x : Σ I : Instance, Word I.N) (i : Fin ℓ → Fin x.1.N) => ∑ j, x.2 (i j) by polytime)
  refine ⟨fun Q => g (f Q), by polytime, fun Q => ?_⟩
  obtain ⟨⟨pos, reflects⟩, length, -, carry⟩ := And.intro (gap Q) (image (f Q))
  refine ⟨by simpa [length] using Nat.pow_pos pos, carry (reflects.map _ (fun u light => ?_) fun u heavy => ?_)⟩
  · have bernoulli := one_add_mul_le_pow (a := -(2 * rwt u)) (by linarith [rwt_le_one u]) ℓ
    rw [← sub_eq_add_neg] at bernoulli
    rw [rwt_sums pos]
    linarith [(le_div_iff₀ (by positivity)).1 light, rwt_nonneg u]
  · have bias : |(1 - 2 * rwt u) ^ ℓ| ≤ (1 / 2) ^ ℓ :=
      (abs_pow ..).trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [heavy.2], by linarith [heavy.1]⟩) ℓ)
    rw [rwt_sums pos]
    constructor <;> linarith [(abs_le.1 bias).1, (abs_le.1 bias).2]

/-! ## Repeating coordinates -/

/-- Repetition makes the length exceed any given multiple of the dimension, and keeps the relative weights. -/
theorem exists_lengthening (K : ℕ) : ∃ g : Instance → Instance, PolyTime g ∧ ∀ I, 0 < I.N → K * ((g I).k + 1) < (g I).N ∧
    ∀ {Q light heavy}, Reflects Q I.code I.y light heavy → Reflects Q (g I).code (g I).y light heavy := by
  obtain ⟨g, hg, image⟩ := exists_image (fun I => LinearMap.funLeft F2 F2 (Prod.fst : Fin I.N × Fin (K * (I.k + 1) + 1) → _))
    (show PTime _ fun (x : Σ I : Instance, Word I.N) (i : Fin x.1.N × Fin (K * (x.1.k + 1) + 1)) => x.2 i.1 by polytime)
  refine ⟨g, hg, fun I pos => ?_⟩
  obtain ⟨length, dim, carry⟩ := image I
  have : Nonempty (Fin I.N) := ⟨⟨0, pos⟩⟩
  have same (u : Word I.N) : (rwt fun i : Fin I.N × Fin (K * (I.k + 1) + 1) => u i.1) = rwt u := by
    rw [rwt_eq_pr, rwt_eq_pr, pr_unif_fst (u · = 1)]
  refine ⟨?_, fun h => carry (h.map _ (fun u hu => (same u).trans_le hu) fun u hu => (congrArg _ (same u)).mpr hu)⟩
  rw [length, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (Nat.lt_succ_of_le (Nat.mul_le_mul_left K (Nat.succ_le_succ dim))).trans_le (Nat.le_mul_of_pos_left _ pos)

/-! ## Adding random generators -/

/-- Below the Gilbert–Varshamov bound, random generators raise the dimension and keep the distance, with probability at least
1/2. -/
theorem pr_good_extension {N m : ℕ} {δ : ℝ} {C : LinearCode F2 (Fin N)} (h0 : 0 < δ) (half : δ ≤ 1 / 2) (pos : 0 < N)
    (far : C.DistanceAtLeast (δ * N)) (room : (C.dim + m + 1 : ℕ) ≤ (1 - binaryEntropy δ) * N) :
    1 / 2 ≤ (unif (Matrix (Fin m) (Fin N) F2)).pr fun H =>
      dim (C ⊔ ofGenerator H) = C.dim + m ∧ DistanceAtLeast (C ⊔ ofGenerator H) (δ * N) := by
  classical
  -- Few words are near the code, so by the union bound it is unlikely that a sum of new generators is one of them.
  let ball : Finset (Word N) := {u | hammingNorm u < δ * N}
  let near : Finset (Word N) := (({c | c ∈ C} : Finset (Word N)) ×ˢ ball).image fun p => p.2 - p.1
  have few : (#near : ℝ) ≤ 2 ^ C.dim * 2 ^ (N * binaryEntropy δ) := by
    have words : #({c | c ∈ C} : Finset (Word N)) = 2 ^ C.dim := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact natCard_eq C
    have volume := card_hammingBall_le_two_rpow h0.le half 0 ball fun u hu => by simpa [mul_comm] using (mem_filter.1 hu).2.le
    calc (#near : ℝ) ≤ (2 ^ C.dim * #ball : ℕ) := Nat.cast_le.2 (card_image_le.trans (by rw [card_product, words]))
      _ ≤ _ := by push_cast; exact mul_le_mul_of_nonneg_left (by simpa using volume) (by positivity)
  have rare : ((unif (Matrix (Fin m) (Fin N) F2)).pr fun H => ∃ x, x ≠ 0 ∧ x ᵥ* H ∈ near) ≤ 1 / 2 := by
    have count : (2 : ℝ) ^ (C.dim + m + 1) * 2 ^ (N * binaryEntropy δ) ≤ 2 ^ N := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    refine (pr_exists_encoding_mem_le near).trans ?_
    simp only [ZMod.card, Fintype.card_fin, Nat.cast_ofNat]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [pow_succ, pow_add] at count
    linarith [mul_le_mul_of_nonneg_left few (show (0 : ℝ) ≤ 2 ^ m by positivity)]
  have usual : 1 / 2 ≤ (unif (Matrix (Fin m) (Fin N) F2)).pr fun H => ¬∃ x, x ≠ 0 ∧ x ᵥ* H ∈ near := by
    rw [Law.pr_not]
    linarith
  -- If none is near, then the new generators are independent of the code and of each other, and make no light word.
  refine usual.trans (Law.pr_mono _ fun H good => ?_)
  have heavy {x c} (hx : x ≠ 0) (hc : c ∈ C) : δ * N ≤ hammingNorm (c + x ᵥ* H) := not_lt.1 fun light =>
    good ⟨x, hx, mem_image.2 ⟨(c, c + x ᵥ* H), by simpa [ball, hc] using light, add_sub_cancel_left ..⟩⟩
  have outside {x} (inside : x ᵥ* H ∈ C) : x = 0 := not_not.1 fun hx =>
    (mul_pos h0 (Nat.cast_pos.2 pos)).not_ge (by simpa using heavy hx (C.neg_mem inside))
  have disjoint : Disjoint C (ofGenerator H) := Submodule.disjoint_def.2 fun c hc hH => by
    obtain ⟨x, rfl⟩ := mem_ofGenerator.1 hH
    rw [outside hc, zero_vecMul]
  refine ⟨(Submodule.finrank_sup_of_disjoint disjoint).trans
    (congrArg _ ((dim_ofGenerator fun x hx => outside (hx ▸ C.zero_mem)).trans (Fintype.card_fin m))), fun u hu nonzero => ?_⟩
  obtain ⟨c, hc, v, hv, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨x, rfl⟩ := mem_ofGenerator.1 hv
  by_cases hx : x = 0
  · rw [hx, zero_vecMul, add_zero] at nonzero ⊢
    exact far c hc nonzero
  · exact heavy hx hc

/-! ## Theorem 1.4 -/

variable {R : ℚ} {δ η : ℝ} {K : ℕ}

theorem polyTime_ceil_mul (R : ℚ) : PolyTime fun N : ℕ => ⌈R * N⌉₊ := by
  refine (PTime.of_pdec_le (PDec.congr (p := fun x : Σ _ : ℕ, ℕ => R.num * (x.1 : ℕ) ≤ (x.2 * R.den : ℕ)) (by ptime) fun x => ?_)
    (PBound.of_le (n := fun N => ⌈R⌉₊ * N) (by ptime) fun N => Nat.ceil_le.2 ?_)).polyTime
  · rw [Nat.ceil_le, ← Int.cast_le (R := ℚ)]
    push_cast
    rw [← div_le_iff₀ (Nat.cast_pos.2 R.den_pos), mul_div_right_comm, R.num_div_den]
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil R) N.cast_nonneg

/-- An instance, and enough further words to bring the dimension up to `⌈R N⌉`. -/
abbrev Extended (R : ℚ) : Type := Σ I : Instance, Matrix (Fin (⌈R * I.N⌉₊ - I.k)) (Fin I.N) F2

/-- Is the word within relative distance `1 / K` of the code? If so, it is promised that the further words extend the code to a
good one. -/
def InsideGoodCode (R : ℚ) (δ : ℝ) (K : ℕ) : PromiseProblem (Extended R) where
  yes := {x | (∃ c ∈ x.1.code, hammingDist x.1.y c ≤ x.1.N / K) ∧
    dim (x.1.code ⊔ ofGenerator x.2) = ⌈R * x.1.N⌉₊ ∧ DistanceAtLeast (x.1.code ⊔ ofGenerator x.2) (δ * x.1.N)}
  no := {x | ¬∃ c ∈ x.1.code, hammingDist x.1.y c ≤ x.1.N / K}
  disjoint _ yes no := no yes.1

/-- If `N` exceeds a large enough multiple of `k + 1`, then `⌈R N⌉` lies between `k` and `R' N - 1`. -/
theorem exists_room (hR : 0 < R) {R' : ℝ} (below : R < R') :
    ∃ L : ℕ, ∀ k N : ℕ, L * (k + 1) < N → k ≤ ⌈R * N⌉₊ ∧ (⌈R * N⌉₊ + 1 : ℕ) ≤ R' * N := by
  obtain ⟨L, large⟩ := exists_nat_ge (max (1 / (R : ℝ)) (2 / (R' - R)))
  have pos : (0 : ℝ) < R := by exact_mod_cast hR
  rw [max_le_iff, div_le_iff₀ pos, div_le_iff₀ (sub_pos.2 below)] at large
  refine ⟨L, fun k N long => ?_⟩
  replace long : (L * (k + 1) : ℝ) ≤ N := by exact_mod_cast long.le
  have lower : (R * N : ℝ) ≤ ⌈R * N⌉₊ := by exact_mod_cast Nat.le_ceil (R * N)
  have upper : (⌈R * N⌉₊ : ℝ) < R * N + 1 := by exact_mod_cast Nat.ceil_lt_add_one (mul_nonneg hR.le N.cast_nonneg)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [← Nat.cast_le (α := ℝ), Nat.cast_succ]
  constructor
  · linarith [mul_le_mul_of_nonneg_left long pos.le, mul_le_mul_of_nonneg_left large.1 hk, large.1]
  · linarith [mul_le_mul_of_nonneg_left long (sub_pos.2 below).le, mul_le_mul_of_nonneg_left large.2 hk, large.2]

/-- Balance the code, lengthen it, and draw the further words at random. -/
theorem reduces_insideGoodCode (h0 : 0 < δ) (hR : 0 < R) (below : R < 1 - binaryEntropy δ) (hK : 0 < K) (gap : 1 / K < δ)
    (balanced : δ ≤ 1 / 2 - 1 / K) : OneSidedReduces UniqueSolvability (InsideGoodCode R δ K) := by
  have hθ : (0 : ℝ) < 1 / K := by positivity
  obtain ⟨L, room⟩ := exists_room hR below
  obtain ⟨f, hf, long, reflects⟩ : ∃ f : QuadraticSystem → Instance, PolyTime f ∧ (∀ Q, L * ((f Q).k + 1) < (f Q).N) ∧
      ∀ Q, Reflects Q (f Q).code (f Q).y (1 / K) (Set.Icc δ (1 / 2 + 1 / K)) := by
    obtain ⟨f, hf, spec⟩ := exists_balanced hθ
    obtain ⟨g, hg, lengthens⟩ := exists_lengthening L
    exact ⟨fun Q => g (f Q), by polytime, fun Q => (lengthens _ (spec Q).1).1,
      fun Q => (lengthens _ (spec Q).1).2 ((spec Q).2.mono le_rfl (Set.Icc_subset_Icc balanced le_rfl))⟩
  have pos (Q) : 0 < (f Q).N := Nat.zero_lt_of_lt (long Q)
  have answer (Q) := (reflects Q).within_iff (pos Q) hK gap
  have hN : PTime enc fun Q => (f Q).N := by polytime
  have target : PTime enc fun Q => ⌈R * (f Q).N⌉₊ := (polyTime_ceil_mul R).ptime.pull _ hN
  refine .of_uniform (fun Q (H : Matrix (Fin (⌈R * (f Q).N⌉₊ - (f Q).k)) (Fin (f Q).N) F2) => ⟨f Q, H⟩) (fun _ => 2)
    (.matrix (by polytime) (.fin hN)) (PTree.node hf.ptime.weaken PTime.var) (.const 2) (fun _ => Nat.two_pos)
    (fun Q ⟨z, one⟩ => ?_) fun Q none _ near => ((answer Q).1 near).ne_empty none
  obtain ⟨low, fits⟩ := room _ _ (long Q)
  have total : (f Q).code.dim + (⌈R * (f Q).N⌉₊ - (f Q).k) = ⌈R * (f Q).N⌉₊ := by rw [(f Q).dim_code, Nat.add_sub_cancel' low]
  exact le_trans (by norm_num) <| (pr_good_extension h0 (by linarith) (pos Q)
    ((reflects Q).distanceAtLeast (one ▸ Set.subsingleton_singleton)) (total.symm ▸ fits)).trans <|
      Law.pr_mono _ fun H good => ⟨(answer Q).2 (one ▸ Set.singleton_nonempty z), good.1.trans total, good.2⟩

/-- Decode in the good code, and accept if the result is a nearby word of the original code. -/
theorem Correctable.insideGoodCode_inBPP (h : Correctable (InGoodCode R δ η)) (few : 1 / K ≤ η) :
    (InsideGoodCode R δ K).InBPP := by
  have further : PTime enc fun x : Extended R => x.2 := (PTree.self (e := (enc : Extended R → _))).snd
  obtain ⟨k, G, hk, hG, independent, spans⟩ :=
    exists_basis (e := enc) (A := fun x : Extended R => fromRows x.1.G x.2) (.fromRows (by polytime) further)
  let I (x : Extended R) : Instance := ⟨x.1.N, k x, G x, independent x, x.1.y⟩
  have code (x) : (I x).code = x.1.code ⊔ ofGenerator x.2 := (spans x).trans (ofGenerator_fromRows ..)
  have question : PTime enc fun x : Extended R => (x.1, x.1.N / K) := by polytime
  refine h.inBPP I (fun x c => c ∈ x.1.code ∧ hammingDist x.1.y c ≤ x.1.N / K) (by polytime)
    (pdec_near.pull _ (PTree.ext_map (φ := fun x : Extended R => (x.1, x.1.N / K)) question fun x => Word x.1.N))
    (fun x ⟨⟨c, hc, near⟩, dim, far⟩ => ?_) fun _ no c near => no ⟨c, near⟩
  refine ⟨c, (code x).ge (Submodule.mem_sup_left hc), ⟨?_, (code x).symm ▸ far, ?_⟩, hc, near⟩
  · rw [← (I x).dim_code, code]
    exact dim
  · calc (hammingDist x.1.y c : ℝ) ≤ x.1.N / K := (Nat.cast_le.2 near).trans Nat.cast_div_le
      _ = 1 / K * x.1.N := by ring
      _ ≤ η * x.1.N := mul_le_mul_of_nonneg_right few (Nat.cast_nonneg _)

/-- **Theorem 1.4.** -/
theorem good_codes_are_hard : GoodCodesAreHard := by
  intro R δ η h0 half hR below hη few decoder
  obtain ⟨K, hK, small⟩ := exists_one_div_lt (lt_min hη (sub_pos.2 half))
  obtain ⟨errors, balanced⟩ := lt_min_iff.1 small
  have reduction := reduces_insideGoodCode h0 hR below hK (by linarith) (by linarith)
  exact uniqueSolvability_hard.NP_eq_RP (reduction.inBPP (decoder.insideGoodCode_inBPP errors.le))

end DecodingHard
