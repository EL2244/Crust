import Mathlib
import ConcreteOracleModel

open Finset Classical Real SpotCheckBinding.KeepingAttackCore SpotCheckBinding.PosteriorCoupling

/-! succ is the probability of an event in an experiment, it can be small for every resampler, and
Theorem 1 at the parameters of the opening table. -/
namespace SpotCheckBinding.CausalProverAttack
section View
variable {Tb I W : Type} [Fintype Tb] [Fintype W] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)]

lemma chain [∀ i, Nonempty (Y i)] (f : Fin N → (∀ i, Y i) → ℝ)
    (h1 : ∀ (k j : Fin N) y a, k < j → f k (Function.update y j a) = f k y)
    (h2 : ∀ k y, ∑ a, f k (Function.update y k a) = 1) : ∑ y, ∏ k, f k y = 1 := by
  have key : ∀ m ≤ N, (∑ y, ∏ k ∈ univ.filter (fun k : Fin N => k.1 < m), f k y) *
      ∏ k ∈ univ.filter (fun k : Fin N => k.1 < m), (Fintype.card (Y k) : ℝ) = Fintype.card (∀ i, Y i) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      let j : Fin N := ⟨m, hm⟩
      have e : univ.filter (fun k : Fin N => k.1 < m + 1) = insert j (univ.filter fun k => k.1 < m) := by
        ext k; simp [j, Fin.ext_iff]; omega
      have hj : j ∉ univ.filter (fun k : Fin N => k.1 < m) := by simp [j]
      rw [← ih (by omega), e, prod_insert hj, ← mul_assoc]
      congr 1
      simp only [prod_insert hj]
      let sw : (∀ i, Y i) × Y j → (∀ i, Y i) × Y j := fun p => (Function.update p.1 j p.2, p.1 j)
      have hs : Function.Involutive sw := fun p => by simp [sw]
      calc _ = ∑ p : (∀ i, Y i) × Y j, f j p.1 * ∏ k ∈ univ.filter (fun k : Fin N => k.1 < m), f k p.1 := by
            rw [Fintype.sum_prod_type, sum_mul]; simp [mul_comm]
        _ = _ := (hs.bijective.sum_comp _).symm
        _ = _ := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun y _ => ?_
            have : ∀ a, ∏ k ∈ univ.filter (fun k : Fin N => k.1 < m), f k (Function.update y j a)
                = ∏ k ∈ univ.filter (fun k : Fin N => k.1 < m), f k y := fun a =>
              prod_congr rfl fun k hk => h1 k j y a (mem_filter.1 hk).2
            simp only [sw, this]; rw [← sum_mul, h2, one_mul]
  have := key N le_rfl
  simp only [Fin.is_lt, filter_true, ← Nat.cast_prod, ← Fintype.card_pi] at this
  exact mul_right_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) (this.trans (one_mul _).symm)

/-- The weights in succ: whatever the resampler, the oracle answers g are uniform. With φ = 1 the
weights add up to 1. -/
theorem weights [∀ i, Nonempty (Y i)] (V : Tb → W × (∀ i, Y i) → I)
    (κ : ∀ k : Fin N, I × (W × (∀ j : {j : Fin N // j.1 < k.1}, Y j)) → Y k → Y k → ℝ)
    (k1 : ∀ k a g, ∑ y, κ k a g y = 1) (ω : Tb × (W × (∀ i, Y i))) (φ : (∀ i, Y i) → ℝ) :
    ∑ z' : W × (∀ i, Y i), ∑ g : (∀ i, Y i), φ g *
      (cnt V (V ω.1 ω.2) z' 0 / #{ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = V ω.1 ω.2} *
        ∏ k, ((Fintype.card (Y k) : ℝ)⁻¹ * κ k (V ω.1 ω.2, past k z') (g k) (z'.2 k)))
      = (∑ g, φ g) / Fintype.card (∀ i, Y i) := by
  set D := #{ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = V ω.1 ω.2} with hD
  have D0 : (D : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨ω, by simp⟩).ne'
  let c : W → ℝ := fun w => #{ω' ∈ ({ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = V ω.1 ω.2} : Finset _) | ω'.2.1 = w}
  have hc : ∀ z', cnt V (V ω.1 ω.2) z' 0 = c z'.1 := fun z' => by
    simp only [cnt, c, filter_filter]; simp
  have hs : ∑ w, c w = D := by
    rw [hD, card_eq_sum_card_fiberwise (f := fun ω' => ω'.2.1) (t := univ) (by simp)]; simp [c]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum, div_eq_mul_inv, Fintype.sum_prod_type]
  congr 1
  simp only [hc, prod_mul_distrib, ← mul_sum]
  rw [sum_congr rfl fun w _ => congrArg (fun x => c w / D * (_ * x))
    (chain (fun k y => κ k (V ω.1 ω.2, past k (w, y)) (g k) (y k)) (fun k j y a h => ?_) fun k y => ?_),
    ← sum_mul, ← sum_div, hs, div_self D0]
  · simp [Fintype.card_pi]
  · have : past k (w, Function.update y j a) = past k (w, y) := Prod.ext rfl (funext fun i =>
      Function.update_of_ne (fun e => by have := i.2; rw [e] at this; omega) _ _)
    simp only [this, Function.update_of_ne h.ne]
  · have : ∀ a, past k (w, Function.update y k a) = past k (w, y) := fun a => Prod.ext rfl (funext fun i =>
      Function.update_of_ne (fun e => by have := i.2; rw [e] at this; omega) _ _)
    simp only [this, Function.update_self, k1]

/-- If the view fixes a checked answer, every resampler needs the oracle's luck. -/
theorem succ_le [Nonempty Tb] [Nonempty W] [∀ i, Nonempty (Y i)] (V : Tb → W × (∀ i, Y i) → I) (κ)
    (k0 : ∀ k a g y, 0 ≤ κ k a g y) (k1 : ∀ k a g, ∑ y, κ k a g y = 1) (J : Finset (Fin N)) (Bad)
    (j : Fin N) (hj : j ∈ J) (hV : ∀ t z t' z', V t' z' = V t z → z'.2 j = z.2 j) :
    succ V κ J Bad ≤ 1 / Fintype.card (Y j) := by
  have hn : (0 : ℝ) < Fintype.card (Tb × (W × (∀ i, Y i))) := by exact_mod_cast Fintype.card_pos
  rw [succ, div_le_iff₀ hn, mul_comm, ← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun ω _ => le_trans (sum_le_sum fun z' _ => sum_le_sum fun g _ => ?_)
    ((weights V κ k1 ω fun g => if g j = ω.2.2 j then 1 else 0).trans ?_).le
  · have : 0 ≤ cnt V (V ω.1 ω.2) z' 0 / #{ω' : Tb × (W × (∀ i, Y i)) | V ω'.1 ω'.2 = V ω.1 ω.2} *
        ∏ k, ((Fintype.card (Y k) : ℝ)⁻¹ * κ k (V ω.1 ω.2, past k z') (g k) (z'.2 k)) :=
      mul_nonneg (by unfold cnt; positivity)
        (prod_nonneg fun k _ => mul_nonneg (by positivity) (k0 _ _ _ _))
    split_ifs with a b b
    · rw [one_mul]
    · obtain ⟨⟨⟨t, e⟩, h⟩, -⟩ := a
      exact absurd ((h j hj).trans (hV _ _ _ _ e)) b
    · rwa [one_mul]
    · rw [zero_mul]
  · rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero),
      sum_boole, one_mul]
    have := chain (Y := Y) (fun k y => if k = j then (if y j = ω.2.2 j then 1 else 0) else (Fintype.card (Y k) : ℝ)⁻¹)
      (fun k i y a h => by
        split_ifs with e <;> first | rfl | (subst e; simp_all [Function.update_of_ne h.ne]))
      (fun k y => by
        by_cases e : k = j
        · subst e; simp
        · simp [e, Fintype.card_ne_zero])
    simp only [← mul_prod_erase univ _ (mem_univ j), if_true, ← sum_mul, sum_boole,
      prod_congr rfl fun k hk => if_neg (ne_of_mem_erase hk), prod_inv_distrib] at this
    rw [Fintype.card_pi, Nat.cast_prod, ← mul_prod_erase univ _ (mem_univ j), mul_comm,
      (mul_inv_eq_one₀ (prod_ne_zero_iff.2 fun _ _ => by exact_mod_cast Fintype.card_ne_zero)).1 this]
end View

/-- If the kept point of call k reveals the answer of a checked call j, as in a hash chain, no
resampler wins with probability above 1/|A|. -/
theorem chain_resists {W X H A : Type} [Fintype W] [Fintype X] [Fintype A] [AddCommGroup A] [Nonempty W]
    {p : ℕ} (ξ : Fin p → W → (Fin p → A) → X) (h : X → H) (K J : Finset (Fin p)) {j k : Fin p}
    (hk : k ∈ K) (hj : j ∈ J) (hξ : ∀ w y w' y', h (ξ k w y) = h (ξ k w' y') → y j = y' j) (ker)
    (k0 : ∀ k a g y, 0 ≤ ker k a g y) (k1 : ∀ k a g, ∑ y, ker k a g y = 1) (Bad) :
    succ (Y := fun _ => A) (view ξ h K) ker J Bad ≤ 1 / Fintype.card A :=
  succ_le (Y := fun _ => A) (view ξ h K) ker k0 k1 J Bad j hj fun _ _ _ _ e =>
    hξ _ _ _ _ (view_right ξ h K e hk).1

lemma hm_table (x : ℝ) (hx : 0 ≤ x) : eta (1 / 82) (exp (-(x + exp (-1))))
    ≤ 19 / 20 / (768 * log 2) * ((1 - eta (1 / 82) (exp (-(x + exp (-1))))) * x) := by
  have l1 := log_two_lt_d9
  have l2 := log_two_gt_d9
  have e1 := exp_neg_one_lt_d9
  have f1 : exp (-(x + exp (-1))) < 1 := exp_lt_one_iff.2 (by linarith [exp_pos (-1)])
  have l3 : 9 * log 2 + (1 - 512 / 568) ≤ log 568 := by
    have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 568 / 512 by norm_num)
    rw [log_div (by norm_num) (by norm_num), show (512 : ℝ) = 2 ^ 9 by norm_num, log_pow] at this
    norm_num at this ⊢; linarith
  have f2 : (1 - x - exp (-1) + log 568) / 568 ≤ exp (-(x + exp (-1))) := by
    have := add_one_le_exp (-(x + exp (-1)) + log 568)
    rw [exp_add, exp_log (by norm_num)] at this
    linarith
  generalize exp (-(x + exp (-1))) = f at *
  have hr : 82 / 81 / 568 ≤ 19 / 20 / (768 * log 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  generalize 19 / 20 / (768 * log 2) = r at *
  rw [eta]
  rcases le_total ((1 / 82 - f) / (1 - f)) 0 with h | h
  · rw [max_eq_right h]; exact mul_nonneg (by linarith) (by linarith)
  · rw [max_eq_left h, show 1 - (1 / 82 - f) / (1 - f) = 81 / 82 / (1 - f) by
      have : 1 - f ≠ 0 := by linarith
      field_simp; ring, div_mul_eq_mul_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hr hx]

/-- **Seventeen checked calls do not bind 2^19 bits or more.** Inputs have 768 bits, at most 16 calls
are checked besides the last, and the lists hold a fraction 2^64 / 2^M of the producer's inputs. Some
resampler that keeps at most 680 calls wins with probability at least 2^-103, where binding allows
2^-104 + 2^-128 for 2^24 queries. -/
theorem seventeen_calls {W X A : Type} [Fintype W] [Fintype X] [Fintype A] [AddCommGroup A] [Nonempty W]
    (hX : Fintype.card X = 2 ^ 768) (M : ℕ) (hM : 2 ^ 19 ≤ M) {N : ℕ}
    (ξ : Fin (N + 1) → W → (Fin (N + 1) → A) → X) (hξ : Causal ξ)
    {Cn : Type} [Fintype Cn] (pr : Cn → ℝ) (h0 : ∀ c, 0 ≤ pr c) (h1 : ∑ c, pr c = 1)
    (J : Cn → Finset (Fin (N + 1))) (hJ : ∀ c, #(J c) ≤ 16) :
    ∃ K : Finset (Fin (N + 1)), Fin.last N ∈ K ∧ #K ≤ 680 ∧ ∃ ker,
      (∀ k a g y, 0 ≤ ker k a g y) ∧ (∀ k a g, ∑ y, ker k a g y = 1) ∧
      ∀ Bad, (∀ i, (#{w | Bad i w} : ℝ) ≤ 2 ^ 64 / 2 ^ M * Fintype.card W) →
      1 / 2 ^ 103 ≤ ∑ c, pr c * succ (Y := fun _ => A) (view ξ id K) ker (J c \ K) Bad := by
  haveI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (hX ▸ Nat.one_lt_two_pow (by norm_num))
  have hc : (Fintype.card X : ℝ) = 2 ^ 768 := by rw [hX, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨K, a, b, ker, c, d, e⟩ := resample_bound ξ hξ id pr h0 h1 J 16 hJ (fun d => d + exp (-1))
    ((concaveOn_id (convex_Ici 0)).add_const _) (maj_add _) (fun x hx => by positivity)
    (1 / 82) (19 / 20) 680 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hc, log_pow]; exact hm_table) (by norm_num)
  have b' : #K ≤ 680 := by exact_mod_cast b
  refine ⟨K, a, b', ker, c, d, fun Bad hB => ?_⟩
  have := e Bad _ hB
  have s : (2 : ℝ) ^ 64 / 2 ^ M * (Fintype.card X : ℝ) ^ #K ≤ 1 / 2 ^ 110 := by
    rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_mul, ← pow_add,
      ← pow_add, one_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have t : (1 : ℝ) / 2 ^ 103 + 1 / 2 ^ 110 ≤ (1 / 82) ^ 16 / 2 := by norm_num
  linarith

#print axioms weights
#print axioms chain_resists
#print axioms seventeen_calls
end SpotCheckBinding.CausalProverAttack
