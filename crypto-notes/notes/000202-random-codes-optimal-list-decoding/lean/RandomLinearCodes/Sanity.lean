import RandomLinearCodes.BitsPerSymbol
import Shared.Algebra.Fields.Defs

/-!
# The definitions mean what they should

* `randomLinearCode` is uniform on the subspaces of dimension `k`, and each of them has rate `k / n` in the sense that the
  lower bounds use. (`randomLinearCode_eq_rowSpace` in `RandomMatrix` describes it by a random generator matrix.)
* `AvgRadiusDecodable` with lists of one word is a bound on the minimum distance, and it can fail: at rate 1/2 with 45% errors,
  a long random linear code never has lists of 8, nor lists of 18 with symbols of 19 bits.
* `CodeExists`, the hypothesis of the lower bounds, is met at every rate by the codes of the upper bounds, over fields that exist.
  (`AvgRadiusDecodable.listDecodable` in `Decodability` is the link between the two notions of list decoding.)
* The event of `CompletelyRandomCodes`, which counts messages, gives a list-decodable set of words of almost the same rate.
-/

open Filter Finset Real

namespace RandomLinearCodes

variable {F : Type} [Field F] [Fintype F] {n k : ℕ}

/-- All the subspaces of dimension `k`, whose number is the Gaussian binomial coefficient, are equally likely. -/
theorem mass_randomLinearCode (hkn : k ≤ n) (C : LinearCode F (Fin n)) :
    (randomLinearCode F n k).mass C = if C.dim = k then 1 / (gaussBinom (Fintype.card F) n k : ℝ) else 0 := by
  rw [randomLinearCode, Law.mass_cond (pr_unif_pos (exists_dim_eq hkn)), mass_unif', pr_unif', card_submodule_finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

/-- The rate `log_q |C| / n` of a linear code is its dimension over its length. -/
theorem rate_eq_dim_div (C : LinearCode F (Fin n)) : Code.rate (C : Set (Fin n → F)) = C.dim / n := by
  rw [Code.rate, show Nat.card (C : Set (Fin n → F)) = _ from C.natCard_eq, Nat.cast_pow, log_pow, Fintype.card_fin,
    mul_div_mul_right _ _ (log_pos (Nat.one_lt_cast.2 Fintype.one_lt_card)).ne']

/-- If a random linear code is list-decodable with positive probability, then such a code exists. -/
theorem codeExists_of_pr_pos [DecidableEq F] {δ : ℝ} {L : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (h : 0 < (randomLinearCode F n k).pr fun C => AvgRadiusDecodable (C : Set (Fin n → F)) δ L) :
    CodeExists n (Fintype.card F) (k / n) δ L := by
  obtain ⟨C, hC, decodable⟩ := Law.pr_pos_iff.1 h
  have dim : C.dim = k := by
    by_contra other
    rw [Law.mem_support, mass_randomLinearCode hkn, ite_eq_right other] at hC
    exact hC rfl
  exact ⟨F, inferInstance, inferInstance, C, rfl, by rw [rate_eq_dim_div, dim], decodable.listDecodable hn⟩

/-- At every even length from 43,200 on, there is a code of rate 1/2 with symbols of 133 bits and lists of 18 at 45% errors. -/
theorem example_exists (hk : 21600 ≤ k) : CodeExists (2 * k) (2 ^ 133) (1 / 2) 0.45 18 := by
  have card := GaloisField.fintype_card 2 133 (by norm_num)
  have k_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  rw [← card, show (1 / 2 : ℝ) = k / (2 * k : ℕ) by push_cast; field_simp]
  refine codeExists_of_pr_pos (by omega) (by omega) (lt_of_lt_of_le ?_ (example_achieved _ _ k rfl card (by omega)))
  exact sub_pos.2 (rpow_lt_one_of_one_lt_of_neg one_lt_two (by push_cast; linarith))

/-- With lists of one word, the minimum distance is more than twice the radius. -/
theorem avgRadiusDecodable_one_iff {A : Type} [DecidableEq A] {C : Set (Fin n → A)} {δ : ℝ} :
    AvgRadiusDecodable C δ 1 ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * δ < relDist x y := by
  constructor
  · intro h x hx y hy hne
    have close := h x {x, y} (by simp [hx, hy]) (card_pair hne)
    rw [sum_pair hne, show relDist x x = 0 by simp [relDist], show relDist y x = relDist x y by
      rw [relDist, hammingDist_comm, relDist]] at close
    push_cast at close
    linarith
  · intro h z S hS size
    obtain ⟨x, y, hne, rfl⟩ := card_eq_two.1 size
    have far := h x (hS x (by simp)) y (hS y (by simp)) hne
    have triangle : relDist x y ≤ relDist x z + relDist y z := by
      simp only [relDist, ← add_div]
      exact div_le_div_of_nonneg_right (mod_cast hammingDist_triangle_right x y z) n.cast_nonneg
    rw [sum_pair hne]
    push_cast
    linarith

/-- From length 1,620 on, no code of rate 1/2 has lists of 8 at 45% errors. -/
theorem example_fails {q : ℕ} (hn : 1620 ≤ n) : ¬CodeExists n q (1 / 2) 0.45 8 := fun code => by
  have long : (1620 : ℝ) ≤ n := mod_cast hn
  have singleton := generalized_singleton n q 8 (1 / 2) 0.45 (by norm_num) (by push_cast; linarith) code
  have small : (9 : ℝ) / n ≤ 9 / 1620 := by gcongr
  push_cast at singleton
  norm_num at singleton small
  linarith

/-- So the event of `ExampleAchieved`, with 8 in place of 18, has probability 0 over every field. -/
theorem example_pr_eq_zero [DecidableEq F] (hk : 810 ≤ k) :
    ((randomLinearCode F (2 * k) k).pr fun C => AvgRadiusDecodable (C : Set (Fin (2 * k) → F)) 0.45 8) = 0 := by
  have k_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  refine ((Law.pr_nonneg _ _).eq_or_lt.resolve_right fun pos => example_fails (q := Fintype.card F) (n := 2 * k) (by omega) ?_).symm
  rw [show (1 / 2 : ℝ) = k / (2 * k : ℕ) by push_cast; field_simp]
  exact codeExists_of_pr_pos (by omega) (by omega) pos

/-- With lists of 18 and symbols of at most 19 bits, the event has probability 0 for long codes. -/
theorem example_pr_eq_zero_of_small_field : ∀ᶠ k : ℕ in atTop, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F ≤ 2 ^ 19 →
      ((randomLinearCode F (2 * k) k).pr fun C => AvgRadiusDecodable (C : Set (Fin (2 * k) → F)) 0.45 18) = 0 := by
  obtain ⟨c, hc, limits⟩ := example_limits
  have double : Tendsto (fun k : ℕ => 2 * k) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  filter_upwards [double.eventually limits, eventually_gt_atTop 0,
    double.eventually ((tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop 5)] with k limits hk long F _ _ _ small
  have k_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine ((Law.pr_nonneg _ _).eq_or_lt.resolve_right fun pos => ?_).symm
  have code := codeExists_of_pr_pos (by omega) (by omega) pos
  rw [show (k / (2 * k : ℕ) : ℝ) = 1 / 2 by push_cast; field_simp] at code
  have short : ((18 : ℕ) : ℝ) ≤ 2 ^ (c * (2 * k : ℕ)) :=
    le_trans (by norm_num) (rpow_le_rpow_of_exponent_le one_le_two long)
  have bits := logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 Fintype.card_pos) ((Nat.cast_le (α := ℝ)).2 small)
  rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow] at bits
  have := (limits _ 18 code).2 short
  norm_num at bits this
  linarith

theorem CodeExists.mono {q L : ℕ} {R R' δ δ' : ℝ} (h : CodeExists n q R δ L) (hR : R' ≤ R) (hδ : δ' ≤ δ) :
    CodeExists n q R' δ' L := by
  obtain ⟨A, fintype, decEq, C, hq, rate, decodable⟩ := h
  refine ⟨A, fintype, decEq, C, hq, hR.trans rate, fun y S hS => decodable y S fun c hc => ⟨(hS c hc).1, ?_⟩⟩
  exact (hS c hc).2.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))

/-- The hypothesis of `AlphabetMustBeExponential` holds at every rate and list size, with `⌈5 / ε⌉` bits. -/
theorem eventually_codeExists {R ε : ℝ} {L : ℕ} (hR : 0 < R) (hε : 0 < ε) (gap : ε < 1 - R) (hL : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, CodeExists n (2 ^ ⌈5 / ε⌉₊) R (L / (L + 1) * (1 - R - ε)) L := by
  have card := GaloisField.fintype_card 2 _ (Nat.ceil_pos.2 (show 0 < 5 / ε by positivity)).ne'
  have enough : 4 * binaryEntropy (R + ε) < ε * (5 / ε) := by
    rw [mul_div_cancel₀ _ hε.ne']
    linarith [binaryEntropy_le_one (p := R + ε) (by linarith) (by linarith)]
  filter_upwards [eventually_decodable hR hε gap hL enough one_half_lt_one, eventually_gt_atTop 0] with n likely hn
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have bits : 5 / ε ≤ logb 2 (Fintype.card (GaloisField 2 ⌈5 / ε⌉₊)) := by
    rw [card, Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow]
    exact Nat.le_ceil _
  have fits : ⌈R * n⌉₊ ≤ n := Nat.ceil_le.2 (mul_le_of_le_one_left n_pos.le (by linarith))
  rw [← card]
  exact (codeExists_of_pr_pos hn fits (one_half_pos.trans_le (likely _ bits))).mono
    ((le_div_iff₀ n_pos).2 (Nat.le_ceil _)) le_rfl

/-- Within `ε` of capacity, it holds at every rate, with lists of `⌈2 / ε⌉` and symbols of `⌈10 / ε⌉` bits. -/
theorem eventually_codeExists_near_capacity {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (gap : ε < 1 - R) :
    ∀ᶠ n : ℕ in atTop, CodeExists n (2 ^ ⌈10 / ε⌉₊) R (1 - R - ε) ⌈2 / ε⌉₊ := by
  have long : 2 ≤ ⌈2 / ε⌉₊ * ε := (div_le_iff₀ hε).1 (Nat.le_ceil _)
  have codes := eventually_codeExists hR (half_pos hε) (by linarith) (Nat.ceil_pos.2 (show 0 < 2 / ε by positivity))
  rw [show 5 / (ε / 2) = 10 / ε by field_simp; norm_num] at codes
  refine codes.mono fun n code => code.mono le_rfl ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The hypothesis of `HighNoiseLimits` holds at every `γ` for the codes of `HighNoise`, with rate `γ / 4`. -/
theorem eventually_codeExists_high_noise {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ∃ q : ℕ, q ≤ 2 * (5 / γ) ^ 9 ∧ ∀ᶠ n : ℕ in atTop, CodeExists n q (γ / 4) (1 - γ) ⌊3 / γ⌋₊ := by
  have big : 1 < (5 / γ) ^ 9 := one_lt_pow₀ ((one_lt_div h0).2 (by linarith)) (by norm_num)
  have log_pos := logb_pos one_lt_two big
  set b := ⌈logb 2 ((5 / γ) ^ 9)⌉₊
  have card := GaloisField.fintype_card 2 b (Nat.ceil_pos.2 log_pos).ne'
  have power : (5 / γ) ^ 9 = 2 ^ logb 2 ((5 / γ) ^ 9) := (rpow_logb two_pos (by norm_num) (by linarith)).symm
  refine ⟨2 ^ b, ?_, ?_⟩
  · rw [power, Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast, mul_comm, ← rpow_add_one two_ne_zero]
    exact rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one log_pos.le).le
  have long (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [long (81 / γ ^ 2), long (12 / γ), eventually_gt_atTop 0] with n h₁ h₂ hn
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [div_le_iff₀' h0] at h₂
  have above := Nat.le_ceil (γ / 4 * n)
  have below := Nat.ceil_lt_add_one (show 0 ≤ γ / 4 * n by positivity)
  have k_pos : 0 < ⌈γ / 4 * n⌉₊ := Nat.ceil_pos.2 (by positivity)
  generalize ⌈γ / 4 * n⌉₊ = k at above below k_pos
  have field : (5 / γ) ^ 9 ≤ Fintype.card (GaloisField 2 b) := by
    rw [card, Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast 2, power]
    exact rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
  have likely := high_noise _ n k (k / n) γ k_pos (by field_simp) h0 h1 ((div_le_iff₀ n_pos).2 (by linarith)) field h₁
  rw [← card]
  refine (codeExists_of_pr_pos hn (Nat.cast_le.1 (by nlinarith : (k : ℝ) ≤ n)) (lt_of_lt_of_le ?_ likely)).mono
    ((le_div_iff₀ n_pos).2 above) le_rfl
  exact sub_pos.2 (rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (by positivity)))

/-- If every ball contains the codewords of at most `L` of the `qᵏ` messages, then the set of codewords is list-decodable, and
it has rate at least `(k - log_q L) / n`. -/
theorem codeExists_of_encode {A : Type} [Fintype A] [Nontrivial A] [DecidableEq A] {δ : ℝ} {L : ℕ} (hn : 0 < n) (hδ : 0 ≤ δ)
    (encode : (Fin k → A) → Fin n → A) (h : ∀ y, {x | relDist (encode x) y ≤ δ}.ncard ≤ L) :
    CodeExists n (Fintype.card A) ((k - logb (Fintype.card A) L) / n) δ L := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have q_gt : (1 : ℝ) < Fintype.card A := Nat.one_lt_cast.2 Fintype.one_lt_card
  refine ⟨A, inferInstance, inferInstance, univ.image encode, rfl, ?_, fun y S hS => ?_⟩
  · have count : #(univ : Finset (Fin k → A)) ≤ L * #(univ.image encode) := card_le_mul_card_image _ L fun c _ => by
      refine le_trans ?_ (h c)
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard fun x hx => ?_
      simp_all [relDist]
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at count
    have pos : 0 < L * #(univ.image encode) := (pow_pos Fintype.card_pos k).trans_le count
    have logs := log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).2 count)
    rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 (left_ne_zero_of_mul pos.ne')) (Nat.cast_ne_zero.2 (right_ne_zero_of_mul pos.ne')),
      Nat.cast_pow, log_pow] at logs
    rw [Code.rate, Fintype.card_fin, Nat.card_coe_set_eq, Set.ncard_coe_finset, mul_comm, ← div_div, logb]
    refine div_le_div_of_nonneg_right ?_ n_pos.le
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (log_pos q_gt)]
    linarith
  · rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard fun c hc => ?_) ((Set.ncard_image_le (f := encode)).trans (h y))
    obtain ⟨codeword, close⟩ := hS c hc
    obtain ⟨x, -, rfl⟩ := mem_image.1 codeword
    exact ⟨x, by simpa only [Set.mem_ofPred_eq, relDist, div_le_iff₀ n_pos, hammingDist_comm, Fintype.card_fin] using close, rfl⟩

end RandomLinearCodes
