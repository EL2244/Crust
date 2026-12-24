import RandomShortening.Bias.LongSums
import RandomShortening.Kernel.Counting
import RandomShortening.Kernel.Sparse
import RandomShortening.Predictors

/-!
# Few rows lie in the kernel of a typical run

Because the bias is so small, a long sum of the rows drawn is almost never on the list (Section 2.2). An entry that is
worth `λ` bits to the observer can only be a sum of about `λ / g` rows, and each term takes `κ + a` bits to name. So to
someone who knows the kernel, an entry in the kernel is worth only a tiny fraction of what it was. We call such a person
an *expert* on the kernel.
-/

noncomputable section

namespace RandomShortening.Kernel

open Bias Classical Finset Module Submodule

variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype ι] (p : Params F)

/-! ## What the entries of the list are worth -/

/-- Round the surprises up to multiples of `g` bits. They still satisfy Kraft's inequality. -/
theorem exists_costs {Ω : Finset V} (short : #Ω ≤ 2 ^ p.D) (P : Predictor F V) :
    ∃ (R : Finset V) (cost : V → ℕ), #R ≤ 2 ^ p.D ∧ (∀ x, 1 ≤ cost x ∧ 11 * cost x < p.D) ∧
      ∑ r ∈ R, p.β ^ cost r ≤ 1 / 2 ∧ ∀ x ∈ Ω, ∃ r ∈ R, r - x ∈ P.Θ ∧ p.g * cost r ≤ P.surprise p.D x + 2 * p.g := by
  -- Take one representative of each coset that meets `Ω`.
  obtain ⟨R, listed, distinct, cover⟩ :=
    exists_subset_injOn_image_eq_of_surjOn (Ω : Set V) (Ω.image P.Θ.mkQ) coe_image.le
  obtain ⟨hℓ, hκ, hg, hN, hD⟩ := p.sizes_real
  have g_large : (100 : ℝ) ≤ p.g := by linarith [Nat.cast_nonneg (α := ℝ) p.a]
  have g_pos : (0 : ℝ) < p.g := by linarith
  have round (x : V) : ∃ c : ℕ, P.surprise p.D x + p.g ≤ p.g * c ∧ p.g * c ≤ P.surprise p.D x + 2 * p.g := by
    have lower := (div_le_iff₀ g_pos).1 (Nat.le_ceil (P.surprise p.D x / p.g))
    have upper := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg (P.surprise_nonneg p.D x) g_pos.le)).le g_pos.le
    rw [add_mul, div_mul_cancel₀ _ g_pos.ne'] at upper
    refine ⟨⌈P.surprise p.D x / p.g⌉₊ + 1, ?_, ?_⟩ <;> push_cast <;> linarith
  choose cost lower upper using round
  have few : #R ≤ 2 ^ p.D := (card_le_card listed).trans short
  refine ⟨R, cost, few, fun x => ⟨Nat.pos_of_ne_zero fun zero => ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · have := lower x
    rw [zero, Nat.cast_zero] at this
    linarith [P.surprise_nonneg p.D x]
  · have : (11 * cost x : ℝ) < p.D := by
      linarith [upper x, P.surprise_le p.D x, mul_le_mul_of_nonneg_right g_large (Nat.cast_nonneg (cost x))]
    exact_mod_cast this
  · have each (r : V) : p.β ^ cost r ≤ (P.guess.pr (· - r ∈ P.Θ) + 2⁻¹ ^ p.D) * p.β :=
      calc p.β ^ cost r ≤ 2 ^ (-P.surprise p.D r) * p.β := by
            rw [Params.β, ← pow_mul, half_pow, half_pow, ← Real.rpow_add two_pos]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [lower r])
        _ ≤ _ := by
            rw [Predictor.surprise, neg_neg, Real.two_rpow_logb (lt_max_of_lt_right (by positivity))]
            exact mul_le_mul_of_nonneg_right
              (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (Law.pr_nonneg ..))) p.β_pos.le
    have guessed : ∑ r ∈ R, P.guess.pr (· - r ∈ P.Θ) ≤ 1 := by
      rw [← Law.ex_card_filter _ R fun r y => y - r ∈ P.Θ]
      refine Law.ex_le_const _ fun y => Nat.cast_le_one.2 (card_le_one.2 fun r hr r' hr' => ?_)
      rw [mem_filter] at hr hr'
      exact distinct hr.1 hr'.1 ((Submodule.Quotient.eq _).2 (by simpa using sub_mem hr'.2 hr.2))
    have capped : #R * (2⁻¹ : ℝ) ^ p.D ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast few
    refine (sum_le_sum fun r _ => each r).trans ?_
    rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (add_le_add guessed capped) p.β_pos.le, p.β_le]
  · obtain ⟨r, hr, same⟩ := mem_image.1 (cover.ge (mem_image_of_mem _ hx))
    have close : r - x ∈ P.Θ := (Submodule.Quotient.eq _).1 same
    have : P.guess.pr (· - r ∈ P.Θ) = P.guess.pr (· - x ∈ P.Θ) :=
      Law.pr_congr _ fun y => ⟨fun h => by simpa using add_mem h close, fun h => by simpa using sub_mem h close⟩
    exact ⟨r, hr, close, by simpa only [Predictor.surprise, this] using upper r⟩

variable {p} [Finite F] [Finite V] {ν : Law V} {K ω e : ℕ}

/-! ## Relations with the list are sparse -/

/-- By Lemma 5.4 and a union bound over all small sets of entries, almost every run is sparse. -/
theorem pr_not_sparse_le (h : SmallBias F p.β ν) (dim : finrank F V = K) (hK : K ≤ 2 ^ p.κ) (run : Fintype.card ι + ω = K)
    (long : 100 * ω ≤ K) {Θ₀ : Submodule F V} {R : Finset V} {cost : V → ℕ} {t : ℕ} (short : #R ≤ 2 ^ p.D)
    (kraft : ∑ r ∈ R, p.β ^ cost r ≤ 1 / 2) (room : finrank F Θ₀ + t + ((p.D + 1) * t + p.g) ≤ ω) :
    (ν.iid ι).pr (¬Sparse Θ₀ R cost t ·) ≤ 4 * p.β := by
  have sizes := p.sizes
  have q_pos : (0 : ℝ) < Nat.card F := two_pos.trans_le (two_le_card F)
  let Long (X : Finset V) (u : ι → V) : Prop :=
    ∃ s : ι → F, 5 * (∑ x ∈ X, cost x + 1) ≤ hammingNorm s ∧ ∑ i, s i • u i ∈ Θ₀ ⊔ span F (X : Set V)
  have witness (u : ι → V) (dense : ¬Sparse Θ₀ R cost t u) : ∃ X ∈ smallSubsets R t, Long X u := by
    simp only [Sparse, not_forall] at dense
    obtain ⟨X, listed, few, many⟩ := dense
    obtain ⟨s, relation, heavy⟩ := exists_heavy_relation u (Θ₀ ⊔ span F (X : Set V))
    exact ⟨X, mem_smallSubsets.2 ⟨listed, few⟩, s, by omega, relation⟩
  have each (X : Finset V) (hX : X ∈ smallSubsets R t) :
      (ν.iid ι).pr (Long X) ≤ 2 * 2⁻¹ ^ ((p.D + 1) * t + p.g) + p.β * ∏ x ∈ X, p.β ^ cost x := by
    have few := (mem_smallSubsets.1 hX).2
    have small := finrank_sup_span_le Θ₀ X
    have bound : (ν.iid ι).pr (Long X) ≤ _ := h.pr_long_sum_le dim (by omega) hK (by omega) _ (by omega)
    obtain ⟨gap, total⟩ : ∃ gap, K = Fintype.card ι + finrank F (Θ₀ ⊔ span F (X : Set V) : Submodule F V) + gap :=
      Nat.exists_eq_add_of_le (by omega)
    have medium : (2⁻¹ : ℝ) ^ (p.g / 4 * (5 * (∑ x ∈ X, cost x + 1))) ≤ p.β * ∏ x ∈ X, p.β ^ cost x := by
      rw [prod_pow_eq_pow_sum, ← pow_succ', Params.β, ← pow_mul, ← mul_assoc]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    rw [congrArg ((Nat.card F : ℝ) ^ ·) total, pow_add _ _ gap, ← div_div, div_self (pow_pos q_pos _).ne', one_div,
      ← inv_pow] at bound
    linarith [inv_card_pow_le F (by omega : (p.D + 1) * t + p.g ≤ gap),
      inv_card_pow_le F (by omega : (p.D + 1) * t + p.g ≤ K / 4)]
  have products : ∑ X ∈ smallSubsets R t, ∏ x ∈ X, p.β ^ cost x ≤ 2 :=
    calc _ ≤ ∑ X ∈ R.powerset, ∏ x ∈ X, p.β ^ cost x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun X _ _ => prod_nonneg fun x _ => (pow_pos p.β_pos _).le
      _ ≤ Real.exp (∑ r ∈ R, p.β ^ cost r) :=
          (prod_one_add R).ge.trans (Real.prod_one_add_le_exp_sum R fun x => (pow_pos p.β_pos (cost x)).le)
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (kraft.trans Real.half_lt_log_two.le)
      _ = 2 := Real.exp_log two_pos
  have count : #(smallSubsets R t) * (2⁻¹ : ℝ) ^ ((p.D + 1) * t + p.g) ≤ p.β := card_smallSubsets_mul_le short le_rfl
  refine (Law.pr_mono _ witness).trans ((Law.pr_exists_mem_le ..).trans ((sum_le_sum each).trans ?_))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left products p.β_pos.le]

/-! ## Experts -/

/-- A code for combinations of rows, at `κ + a + 2` bits for each term. -/
theorem exists_law_of_sums (p : Params F) (few : Fintype.card ι ≤ 2 ^ p.κ) :
    ∃ S : Law (ι → F), ∀ s, 2⁻¹ ^ ((p.κ + p.a + 2) * hammingNorm s + 1) ≤ S.mass s := by
  have := Fintype.ofFinite F
  have total := sum_pow_hammingNorm_le_two p few
  have pos : 0 < ∑ s : ι → F, ((2⁻¹ : ℝ) ^ (p.κ + p.a + 2)) ^ hammingNorm s :=
    sum_pos (fun _ _ => by positivity) univ_nonempty
  refine ⟨.ofMass (fun s => ((2⁻¹ : ℝ) ^ (p.κ + p.a + 2)) ^ hammingNorm s / _) (fun s => div_nonneg (by positivity) pos.le)
    (by rw [← sum_div, div_self pos.ne']), fun s => ?_⟩
  rw [Law.mass_ofMass, pow_succ, pow_mul, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) pos total

omit [Finite F] in
/-- A guess modulo `Θ` at the entries of a list can be turned into a guess modulo a few of its entries. -/
theorem exists_guess_mod_entries (Ω : Finset V) (Θ : Submodule F V) (Q : Law V) :
    ∃ B ⊆ Ω, #B ≤ 2 * finrank F Θ ∧ ∃ Q' : Law V, ∀ x ∈ Ω, Q.pr (· - x ∈ Θ) ≤ Q'.pr (· - x ∈ span F (B : Set V)) := by
  obtain ⟨B, listed, few, enough⟩ := exists_small_span (Ω : Set V) Θ
  refine ⟨B, coe_subset.1 listed, few, Q.map fun y => Classical.epsilon fun x => x ∈ Ω ∧ y - x ∈ Θ, fun x hx => ?_⟩
  rw [Law.pr_map]
  refine Q.pr_mono fun y close => ?_
  obtain ⟨mem, close'⟩ := Classical.epsilon_spec (p := fun x => x ∈ Ω ∧ y - x ∈ Θ) ⟨x, hx, close⟩
  exact enough _ mem x hx (by simpa using sub_mem close close')

variable (p) in
/-- Modulo `Θ`, the guess `Q` knows every list entry in `Φ` to within a fraction `O(1 / ℓ⁶)` of its surprise under `P`. -/
def IsExpert (Ω : Finset V) (P : Predictor F V) (Φ Θ : Submodule F V) (Q : Law V) : Prop :=
  ∀ x ∈ Ω, x ∈ Φ → (2 : ℝ) ^ (-(22 / p.ℓ ^ 6 * (P.surprise p.D x + 3 * p.g))) ≤ Q.pr (· - x ∈ Θ)

omit [Field F] [Finite F] in
/-- This is where the choice of `g` is used. -/
theorem length_of_sum_le {w c : ℕ} {surprise : ℝ} (short : w ≤ 11 * c) (cost : p.g * c ≤ surprise + 2 * p.g) :
    (((p.κ + p.a + 2) * w + 1 : ℕ) : ℝ) ≤ 22 / p.ℓ ^ 6 * (surprise + 3 * p.g) := by
  have sizes := p.sizes
  have : ((p.κ + p.a + 2) * w + 1) * p.ℓ ^ 6 ≤ 22 * (c + 1) * p.g :=
    calc _ ≤ (2 * (p.κ + p.a) * (11 * c) + 22 * (p.κ + p.a)) * p.ℓ ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul (by omega) short) (by omega))
      _ = 22 * (c + 1) * ((p.κ + p.a) * p.ℓ ^ 6) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ p.le_g
  have : (((p.κ + p.a + 2) * w + 1 : ℕ) : ℝ) * p.ℓ ^ 6 ≤ 22 * (c + 1) * p.g := by exact_mod_cast this
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (Nat.cast_pos.2 (by omega)) 6)]
  linarith

/-- **Almost every run has experts.** Every subspace that holds the rows of the run, and is at most `e` dimensions larger
than their span, has an expert that works modulo a few list entries. -/
theorem pr_no_expert_le (h : SmallBias F p.β ν) (dim : finrank F V = K) (hK : K ≤ 2 ^ p.κ) (run : Fintype.card ι + ω = K)
    (long : 100 * ω ≤ K) (he : 1 ≤ e) (hω : e * p.D ^ 4 ≤ ω) {Ω : Finset V} (short : #Ω ≤ 2 ^ p.D)
    {P : Predictor F V} (excess : finrank F P.Θ ≤ e) :
    (ν.iid ι).pr (fun u => ¬∀ Φ, rowSpan F u ≤ Φ → finrank F Φ ≤ finrank F (rowSpan F u) + e →
      ∃ B ∈ smallSubsets Ω (e * p.D ^ 2), ∃ Q, IsExpert p Ω P Φ (span F (B : Set V)) Q) ≤ 4 * p.β := by
  obtain ⟨R, cost, few, costs, kraft, cover⟩ := exists_costs p short P
  obtain ⟨D₀, D₁, D₂, D₃, D₄⟩ := powers p he
  have hg : p.g ≤ p.D := by have := p.sizes; omega
  refine le_trans (Law.pr_mono _ fun u => mt fun sparse Φ inside tight => ?_)
    (pr_not_sparse_le (Θ₀ := P.Θ) (t := p.D * (2 * e) + 11) h dim hK run long few kraft (by linarith))
  obtain ⟨Θ, le, small, sums⟩ := Sparse.exists_short_sums (Φ := P.Θ ⊔ Φ) sparse costs (sup_le_sup_left inside _)
    (by have := finrank_add_le_finrank_add_finrank P.Θ Φ; omega)
  -- The expert guesses a short sum of the rows.
  obtain ⟨S, mass⟩ := exists_law_of_sums (ι := ι) p (by omega)
  obtain ⟨B, listed, card, Q, better⟩ := exists_guess_mod_entries Ω Θ (S.map fun s => ∑ i, s i • u i)
  refine ⟨B, mem_smallSubsets.2 ⟨listed, by linarith⟩, Q, fun x hx hΦ => le_trans ?_ (better x hx)⟩
  obtain ⟨r, hr, close, cheap⟩ := cover x hx
  obtain ⟨s, weight, sum⟩ := sums r hr (mem_sup.2 ⟨r - x, close, x, hΦ, sub_add_cancel r x⟩)
  calc _ ≤ (2⁻¹ : ℝ) ^ ((p.κ + p.a + 2) * hammingNorm s + 1) := by
        rw [half_pow]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (_root_.neg_le_neg (length_of_sum_le weight cheap))
    _ ≤ S.mass s := mass s
    _ ≤ S.pr fun s => ∑ i, s i • u i - x ∈ Θ := S.mass_le_pr (by simpa using add_mem sum (le close))

end RandomShortening.Kernel
