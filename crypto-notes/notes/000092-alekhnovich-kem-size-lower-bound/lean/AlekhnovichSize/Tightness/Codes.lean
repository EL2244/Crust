import AlekhnovichSize.Definitions
import AlekhnovichSize.Background.Circuits
import AlekhnovichSize.Background.Sparse
import Shared.Probability.Entropy.BinaryCalculus
import Shared.LinearAlgebra.GrowthTactic

/-!
# Concatenated codes reach capacity

This is Forney's construction. The inner code is Shannon's random code, on blocks of constant length. The outer code is a
random linear code on `m` blocks, and is decoded by trying all `2^m` sets of blocks that may be wrong. We will take `m = lg λ`, so
the decoder has polynomial size, and the degree does not depend on the rate.
-/

noncomputable section
namespace AlekhnovichSize.Tightness
open Complexity Cryptography Cryptography.Noise Filter Finset Matrix Real

/-- Some code, with `S` gates each for encoding and decoding, carries any message in `M` through the noise, except with probability
`δ`. -/
def HasCode (M : Type) [Bits M] {Y : Type} [Bits Y] [Add Y] (noise : Law Y) (S : ℕ) (δ : ℝ) : Prop :=
  ∃ (encode : M → Y) (decode : Y → M), HasCirc encode S ∧ HasCirc decode S ∧
    ∀ x, (noise.pr fun z => decode (encode x + z) ≠ x) ≤ δ

variable {a b m w κ S S' : ℕ} {p q R ε δ δ' : ℝ}

theorem HasCode.mono {M Y : Type} [Bits M] [Bits Y] [Add Y] {noise : Law Y} (h : HasCode M noise S δ) (size : S ≤ S')
    (error : δ ≤ δ') : HasCode M noise S' δ' :=
  let ⟨encode, decode, he, hd, right⟩ := h
  ⟨encode, decode, he.mono size, hd.mono size, fun x => (right x).trans error⟩

/-! ## The inner code -/

/-- A random linear code, decoded to any codeword within the relative distance `p`. -/
theorem random_code (a b : ℕ) (q0 : 0 ≤ q) (ε0 : 0 ≤ ε) (le : q + ε ≤ p) (half : p ≤ 1 / 2) :
    HasCode (Str a) (bernoulliBits (Fin b) q) (2 ^ a * (a + 2 * b) + 2 ^ b * (b + 2 * a))
      (exp (-(2 * b * ε ^ 2)) + 2 ^ a * (2 ^ (b * binaryEntropy p) / 2 ^ b)) := by
  classical
  let Near (y y' : Str b) := (hammingDist y y' : ℝ) ≤ b * p
  have heavy : (bernoulliBits (Fin b) q).pr (¬Near 0 ·) ≤ exp (-(2 * b * ε ^ 2)) := by
    have := hoeffding_binomial_upper q0 (by linarith) (Fintype.card (Fin b)) ε0
    rw [← pr_bernoulli_hammingNorm q0 (by linarith), Fintype.card_fin] at this
    refine le_trans (Law.pr_mono _ fun z hz => ?_) this
    exact (mul_le_mul_of_nonneg_left le b.cast_nonneg).trans (le_of_not_ge (by simpa only [Near, hammingDist_zero_left] using hz))
  have confused (z : Str b) : ((unif (Matrix (Fin b) (Fin a) F2)).pr fun G => ∃ x, x ≠ 0 ∧ Near (G *ᵥ x) z) ≤
      2 ^ a * (2 ^ (b * binaryEntropy p) / 2 ^ b) := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 2 ^ (b * binaryEntropy p) / 2 ^ b) fun x => ?_).trans (by simp)
    by_cases zero : x = 0
    · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
    refine (Law.pr_mono _ fun _ => And.right).trans ?_
    rw [pr_unif_comp (Noise.law_mulVec zero) (Near · z), pr_unif, card_str]
    have ball := card_hammingBall_le_two_rpow (by linarith) half z {y | Near y z} fun y hy => by simpa [Near] using hy
    rw [Fintype.card_fin] at ball
    push_cast
    exact div_le_div_of_nonneg_right ball (by positivity)
  obtain ⟨G, good⟩ := (unif (Matrix (Fin b) (Fin a) F2)).exists_le_ex fun G =>
    (bernoulliBits (Fin b) q).pr fun z => ∃ x, x ≠ 0 ∧ Near (G *ᵥ x) z
  replace good := good.trans ((Law.ex_comm ..).trans_le (Law.ex_le_const _ confused))
  refine ⟨(G *ᵥ ·), fun y => Classical.epsilon fun x => Near (G *ᵥ x) y, (HasCirc.table _).mono (by simp),
    (HasCirc.table _).mono (by simp), fun x => (Law.pr_le_add _ fun z wrong => ?_).trans (add_le_add heavy good)⟩
  have shift (x') : Near (G *ᵥ x') (G *ᵥ x + z) ↔ Near (G *ᵥ (x' - x)) z := by
    simp only [Near, ← hammingDist_add_left (G *ᵥ x) _ z, mulVec_sub, add_sub_cancel]
  refine imp_iff_not_or.1 fun light => ⟨_, sub_ne_zero.2 wrong, (shift _).1 ?_⟩
  exact Classical.epsilon_spec (p := fun x' => Near (G *ᵥ x') (G *ᵥ x + z)) ⟨x, (shift x).2 (by simpa using light)⟩

/-- **Shannon's theorem,** for all noise rates up to `p` at once. -/
theorem shannon (p0 : 0 ≤ p) (half : p ≤ 1 / 2) (R0 : 0 ≤ R) (below : R < capacity p) (δ0 : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℕ, a ≤ R * b → ∃ S, ∀ q, 0 ≤ q → q ≤ p → HasCode (Str a) (bernoulliBits (Fin b) q) S δ := by
  obtain ⟨gap, gap0, hgap⟩ : ∃ gap : ℝ, 0 < gap ∧ R + 2 * gap = 1 - binaryEntropy p :=
    ⟨(capacity p - R) / 2, by linarith, by unfold capacity; ring⟩
  obtain ⟨p', p'0, half', entropy⟩ := exists_binaryEntropy_eq (y := binaryEntropy p + gap)
    (by linarith [binaryEntropy_nonneg p0 (by linarith)]) (by linarith)
  obtain ⟨ε, ε0, rfl⟩ := exists_pos_add_of_lt' (show p < p' from
    lt_of_not_ge fun le => by linarith [binaryEntropy_le_binaryEntropy p'0 le half])
  filter_upwards [show ∀ᶠ b : ℕ in atTop, exp (-(2 * b * ε ^ 2)) ≤ δ / 2 by growth,
    show ∀ᶠ b : ℕ in atTop, (2 : ℝ) ^ (-(gap * b)) ≤ δ / 2 by growth] with b heavy confused a rate
  refine ⟨_, fun q q0 le => (random_code a b q0 ε0.le (by linarith) half').mono le_rfl ?_⟩
  rw [← rpow_natCast 2 a, ← rpow_natCast 2 b, ← rpow_sub two_pos, ← rpow_add two_pos, entropy, ← add_halves δ]
  refine add_le_add heavy ((rpow_le_rpow_of_exponent_le one_le_two ?_).trans confused)
  linarith [congrArg (· * (b : ℝ)) hgap]

/-! ## The outer code -/

/-- Any `s` blocks of a random linear code determine the message. -/
theorem exists_spread_code {s : ℕ} (room : κ + m < s * a) : ∃ G : Matrix (Fin m × Fin a) (Fin κ) F2,
    ∀ x (I : Finset (Fin m)), s ≤ #I → (∀ i ∈ I ×ˢ univ, (G *ᵥ x) i = 0) → x = 0 := by
  have rare (c : Str κ × Finset (Fin m)) : ((unif (Matrix (Fin m × Fin a) (Fin κ) F2)).pr fun G =>
      (c.1 ≠ 0 ∧ s ≤ #c.2) ∧ ∀ i ∈ c.2 ×ˢ univ, (G *ᵥ c.1) i = 0) ≤ (1 / 2) ^ (s * a) := by
    by_cases h : c.1 ≠ 0 ∧ s ≤ #c.2
    · refine (Law.pr_mono _ fun _ => And.right).trans ?_
      rw [pr_unif_comp (Noise.law_mulVec h.1) fun y => ∀ i ∈ c.2 ×ˢ (univ : Finset (Fin a)), y i = 0, unif_fun,
        Law.pr_pi_forall_mem _ _ fun _ (y : F2) => y = 0]
      simp only [pr_unif_eq, ZMod.card, prod_const, card_product, card_univ, Fintype.card_fin, Nat.cast_ofNat]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right a h.2)
    · exact (Law.pr_eq_zero _ fun _ both => h both.1).trans_le (by positivity)
  obtain ⟨G, -, good⟩ := Law.exists_not_of_pr_lt_one _ ((Law.pr_exists_le_card_mul_const _ rare).trans_lt (by
    rw [Fintype.card_prod, card_str, Fintype.card_finset, Fintype.card_fin, ← pow_add, _root_.one_div_pow, mul_one_div,
      div_lt_one (by positivity)]
    exact_mod_cast Nat.pow_lt_pow_right one_lt_two room))
  exact ⟨G, fun x I large zero => by_contra fun ne => good ⟨(x, I), ⟨ne, large⟩, zero⟩⟩

/-- A circuit can try several linear systems in turn, and solve one of those that are solvable. -/
theorem exists_solver {ι J : Type} [Fintype ι] {n : ℕ} (hι : Fintype.card ι ≤ n) (hκ : κ ≤ n) (L : J → Matrix ι (Fin κ) F2)
    (M : J → Matrix ι ι F2) (systems : Finset J) : ∃ solve : (ι → F2) → Str κ, HasCirc solve (#systems * (20 * n ^ 5)) ∧
      ∀ x y, ∀ j ∈ systems, L j *ᵥ x = M j *ᵥ y → ∃ j ∈ systems, L j *ᵥ solve y = M j *ᵥ y := by
  classical
  induction systems using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, (IsProj.const _).hasCirc, by simp⟩
  | insert j rest new ih =>
    obtain ⟨solve, small, solves⟩ := ih
    let attempt (y : ι → F2) (otherwise : Str κ) :=
      if L j *ᵥ generalizedInverse (L j) *ᵥ M j *ᵥ y = M j *ᵥ y then generalizedInverse (L j) *ᵥ M j *ᵥ y else otherwise
    have step : HasCirc (fun p : (ι → F2) × Str κ => attempt p.1 p.2) (20 * (n ^ 5 + 0)) := by unfold attempt; circuit
    refine ⟨fun y => attempt y (solve y), (step.comp₂ (IsProj.id.hasCirc (s := 0)) small).mono ?_, fun x y j' mem eq => ?_⟩
    · simp [card_insert_of_notMem new, add_mul]
    simp only [attempt]
    split_ifs with works
    · exact ⟨j, mem_insert_self .., works⟩
    rcases mem_insert.1 mem with rfl | mem
    · exact absurd (by rw [← eq, mulVec_mulVec, mulVec_mulVec, mul_generalizedInverse_mul]) works
    · exact (solves x y j' mem eq).imp fun _ => And.imp_left mem_insert_of_mem

/-- A code on `m` blocks of `a` bits that corrects any `w` wrong blocks. -/
theorem outer_code (room : κ + m < (m - 2 * w) * a) : ∃ (encode : Str κ → Fin m → Str a) (decode : (Fin m → Str a) → Str κ),
    HasCirc encode (2 ^ m * (20 * (m * a) ^ 5)) ∧ HasCirc decode (2 ^ m * (20 * (m * a) ^ 5)) ∧
      ∀ x y, #{i | y i ≠ encode x i} ≤ w → decode y = x := by
  obtain ⟨G, spread⟩ := exists_spread_code room
  have hι : Fintype.card (Fin m × Fin a) ≤ m * a := by simp
  have hκ : κ ≤ m * a := by have := Nat.mul_le_mul_right a (Nat.sub_le m (2 * w)); omega
  let erase (T : Finset (Fin m)) : Matrix (Fin m × Fin a) (Fin m × Fin a) F2 := diagonal fun i => if i.1 ∈ T then 0 else 1
  have agree (T x y) : (erase T * G) *ᵥ x = erase T *ᵥ y ↔ ∀ i, i.1 ∉ T → (G *ᵥ x) i = y i := by
    rw [← mulVec_mulVec, funext_iff]
    refine forall_congr' fun i => ?_
    simp only [erase, mulVec_diagonal]
    split_ifs with h <;> simp [h]
  obtain ⟨solve, small, solves⟩ := exists_solver hι hκ (erase · * G) erase {T | #T ≤ w}
  have multiply : HasCirc (G *ᵥ ·) (20 * ((m * a) ^ 5 + 0)) := by circuit
  refine ⟨fun x i j => (G *ᵥ x) (i, j), fun y => solve fun i => y i.1 i.2, ?_, ?_, fun x y few => ?_⟩
  · exact (IsProj.comp_circ (g := fun (y : Fin m × Fin a → F2) i j => y (i, j)) (by fun_prop) multiply).mono
      (Nat.le_mul_of_pos_left _ (by positivity))
  · exact (small.comp_proj (by fun_prop)).mono (Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp)))
  let wrong : Finset (Fin m) := {i | y i ≠ fun j => (G *ᵥ x) (i, j)}
  have right (i : Fin m × Fin a) (h : i.1 ∉ wrong) : (G *ᵥ x) i = y i.1 i.2 :=
    (congrFun (not_not.1 fun ne => h (mem_filter.2 ⟨mem_univ _, ne⟩)) i.2).symm
  obtain ⟨T, few', found⟩ := solves x (fun i => y i.1 i.2) wrong (mem_filter.2 ⟨mem_univ _, few⟩) ((agree ..).2 right)
  refine sub_eq_zero.1 (spread _ (T ∪ wrong)ᶜ ?_ fun i hi => ?_)
  · have := (card_union_le T wrong).trans (Nat.add_le_add (mem_filter.1 few').2 few)
    rw [card_compl, Fintype.card_fin]
    omega
  · have outside := not_or.1 (mt mem_union.2 (mem_compl.1 (mem_product.1 hi).1))
    rw [mulVec_sub, Pi.sub_apply, (agree ..).1 found i outside.1, right i outside.2, sub_self]

/-! ## Concatenation -/

/-- If each of `m` independent blocks is wrong with probability at most `8^(-J)`, then seldom are more than `m / J` wrong. -/
theorem few_wrong_blocks {Y : Type} {μ : Law Y} {J : ℕ} (J0 : 0 < J) {Wrong : Fin m → Y → Prop} [∀ i, DecidablePred (Wrong i)]
    (rare : ∀ i, μ.pr (Wrong i) ≤ 1 / 8 ^ J) : ((μ.iid (Fin m)).pr fun z => m / J < #{i | Wrong i (z i)}) ≤ 1 / 4 ^ m := by
  let weight (i : Fin m) (y : Y) : ℝ := if Wrong i y then 8 ^ J else 1
  have nonneg (i y) : 0 ≤ weight i y := by unfold weight; split_ifs <;> positivity
  have mean (i) : μ.ex (weight i) ≤ 2 := by
    rw [Law.ex_ite]
    linarith [(le_div_iff₀ (by positivity)).1 (rare i), μ.pr_nonneg (Wrong i)]
  calc _ ≤ (μ.iid (Fin m)).pr fun z => 8 ^ m ≤ ∏ i, weight i (z i) := Law.pr_mono _ fun z many => by
        rw [← prod_filter, prod_const, ← pow_mul']
        exact pow_le_pow_right₀ (by norm_num) ((Nat.div_lt_iff_lt_mul J0).1 many).le
    _ ≤ (∏ i, μ.ex (weight i)) / 8 ^ m :=
      Law.ex_pi_prod _ weight ▸ Law.pr_ge_le _ (fun z => prod_nonneg fun i _ => nonneg i _) (by positivity)
    _ ≤ (∏ _i : Fin m, 2) / 8 ^ m :=
      div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => μ.ex_nonneg _ (nonneg i)) fun i _ => mean i) (by positivity)
    _ = 1 / 4 ^ m := by rw [prod_const, card_univ, Fintype.card_fin, ← div_pow, ← _root_.one_div_pow]; norm_num

theorem HasCode.concatenate {Y : Type} [Bits Y] [Add Y] {noise : Law Y} {J : ℕ} (inner : HasCode (Str a) noise S (1 / 8 ^ J))
    (J0 : 0 < J) (room : κ + m < (m - 2 * (m / J)) * a) :
    HasCode (Str κ) (noise.iid (Fin m)) (m * S + 2 ^ m * (20 * (m * a) ^ 5)) (1 / 4 ^ m) := by
  obtain ⟨encode₁, decode₁, he₁, hd₁, rare⟩ := inner
  obtain ⟨encode₂, decode₂, he₂, hd₂, corrects⟩ := outer_code room
  have blockwise {A B : Type} [Bits A] [Bits B] {f : A → B} (h : HasCirc f S) :
      HasCirc (fun (y : Fin m → A) i => f (y i)) (m * S) :=
    (HasCirc.pi_const fun i => h.comp_proj (IsProj.apply i)).mono (by simp)
  refine ⟨_, _, (blockwise he₁).comp he₂, (hd₂.comp (blockwise hd₁)).mono (add_comm ..).le, fun x => ?_⟩
  exact (Law.pr_mono _ fun z wrong => lt_of_not_ge fun few => wrong (corrects x _ few)).trans
    (few_wrong_blocks J0 fun i => rare (encode₂ x i))

private theorem eventually_small (S a : ℕ) : ∀ᶠ m : ℕ in atTop, m * S + 2 ^ m * (20 * (m * a) ^ 5) ≤ 4 ^ m := by
  filter_upwards [show ∀ᶠ m : ℕ in atTop, m * S + 20 * (m * a) ^ 5 ≤ 2 ^ m by growth] with m small
  rw [show 4 ^ m = 2 ^ m * 2 ^ m from Nat.mul_pow 2 2 m]
  linarith [Nat.mul_le_mul_left (2 ^ m) small, Nat.le_mul_of_pos_left (m * S) (Nat.two_pow_pos m)]

/-- **Forney's theorem.** At every rate below capacity there are codes on `m` blocks of constant length that fail with probability
`4^(-m)` and have `4^m` gates. -/
theorem forney (p0 : 0 ≤ p) (half : p ≤ 1 / 2) (R0 : 0 < R) (below : R < capacity p) :
    ∃ a b : ℕ, 0 < b ∧ R * b ≤ a ∧ ∀ᶠ m : ℕ in atTop, ∀ q, 0 ≤ q → q ≤ p →
      HasCode (Str (m * a)) ((bernoulliBits (Fin b) q).iid (Fin m)) (4 ^ m) (1 / 4 ^ m) := by
  obtain ⟨gap, gap0, hgap⟩ : ∃ gap : ℝ, 0 < gap ∧ R + 2 * gap < capacity p := ⟨(capacity p - R) / 3, by linarith, by linarith⟩
  -- An inner block will have `(J + 2) s` bits, of which `J s - 2` carry the message.
  obtain ⟨J, J0, large⟩ := ((eventually_gt_atTop 0).and (show ∀ᶠ J : ℕ in atTop, 2 * R / J ≤ gap by growth)).exists
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  obtain ⟨b, b0, long, inner⟩ := ((eventually_gt_atTop 0).and ((show ∀ᶠ b : ℕ in atTop, 3 * (J + 2 : ℝ) ≤ gap * b by growth).and
    (shannon p0 half (by positivity) hgap (show (0 : ℝ) < 1 / 8 ^ (J + 2) by positivity)))).exists
  obtain ⟨s, lo, hi⟩ : ∃ s : ℕ, R * b / J + 2 ≤ s ∧ s ≤ R * b / J + 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have cancel : J * (R * b / J) = R * b := by field_simp
  have rate : R * b + 2 ≤ (J * s : ℕ) := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left lo J0'.le, show (1 : ℝ) ≤ J by exact_mod_cast J0]
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ J * s by exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans rate)
  obtain ⟨S, inner⟩ := inner ((J + 2) * s) (by
    have := mul_le_mul_of_nonneg_right large b.cast_nonneg
    rw [show 2 * R / J * b = 2 * (R * b / J) by ring] at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hi J0'.le])
  refine ⟨a, b, b0, by simpa [ha] using rate, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_small S ((J + 2) * s)] with m m0 small q q0 le
  refine ((inner q q0 le).concatenate (by omega) ?_).mono small le_rfl
  rw [Nat.sub_mul, Nat.lt_sub_iff_add_lt]
  linarith only [m0, Nat.mul_le_mul_right s (Nat.div_mul_le_self m (J + 2)), congrArg (m * ·) ha]

end AlekhnovichSize.Tightness
