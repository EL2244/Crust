import NikeParties.Basic.Product
import Shared.Probability.Concentration.Jensen

/-! # Finner's generalization of Hölder's inequality (Lemma 6.5) -/

noncomputable section

namespace NikeParties

open Finset

variable {Ω J ι V : Type} [Fintype J] {k : ℕ}

section Holder
variable {F : Ω → ℝ} {G : J → Ω → ℝ}

/-- Hölder's inequality with `k` factors. -/
theorem holder (μ : Law Ω) (hk : k ≠ 0) (factors : Fintype.card J = k) {c : ℝ} (hc : 0 ≤ c) (hF : ∀ ω, 0 ≤ F ω)
    (hG : ∀ i ω, 0 ≤ G i ω) (h : ∀ ω, F ω ^ k ≤ c * ∏ i, G i ω) : μ.ex F ^ k ≤ c * ∏ i, μ.ex (G i) := by
  have root {x : ℝ} (hx : 0 ≤ x) : ∃ r, 0 ≤ r ∧ r ^ k = x :=
    ⟨x ^ (k : ℝ)⁻¹, Real.rpow_nonneg hx _, Real.rpow_inv_natCast_pow hx hk⟩
  obtain ⟨b, b0, rfl⟩ := root hc
  choose X X0 hX using fun i ω => root (hG i ω)
  have le (ω) : F ω ≤ b * ∏ i, X i ω :=
    le_of_pow_le_pow_left₀ hk (mul_nonneg b0 (prod_nonneg fun i _ => X0 i ω))
      (by simpa only [mul_pow, ← prod_pow, hX] using h ω)
  calc μ.ex F ^ k ≤ (μ.ex fun ω => b * ∏ i, X i ω) ^ k := pow_le_pow_left₀ (μ.ex_nonneg _ hF) (μ.ex_mono le) k
    _ ≤ b ^ k * ∏ i, μ.ex (G i) := by
      rw [Law.ex_const_mul, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ hc
      simpa only [card_univ, factors, hX] using μ.holder_prod univ X fun i _ ω _ => X0 i ω

/-- The same for sums. -/
theorem holder_sum (Z : Finset Ω) (hk : k ≠ 0) (factors : Fintype.card J = k) (hF : ∀ ω, 0 ≤ F ω)
    (hG : ∀ i ω, 0 ≤ G i ω) (h : ∀ ω, F ω ^ k ≤ ∏ i, G i ω) : (∑ ω ∈ Z, F ω) ^ k ≤ ∏ i, ∑ ω ∈ Z, G i ω := by
  obtain rfl | nonempty := Z.eq_empty_or_nonempty
  · simp [factors]
  have mean := holder (unifOn Z nonempty) hk factors zero_le_one hF hG fun ω => by simpa using h ω
  simp only [ex_unifOn, one_mul, prod_div_distrib, prod_const, card_univ, factors, div_pow] at mean
  exact (div_le_div_iff_of_pos_right (pow_pos (Nat.cast_pos.2 nonempty.card_pos) k)).1 mean

/-- There may be any number of factors if at most `k` of them vary. -/
theorem holder_few (μ : Law Ω) (hk : k ≠ 0) (R : Finset J) (few : #R ≤ k) (const : ∀ i ∉ R, ∀ ω ω', G i ω = G i ω')
    (hF : ∀ ω, 0 ≤ F ω) (hG : ∀ i ω, 0 ≤ G i ω) (h : ∀ ω, F ω ^ k ≤ ∏ i, G i ω) : μ.ex F ^ k ≤ ∏ i, μ.ex (G i) := by
  classical
  let G' : R ⊕ Fin (k - #R) → Ω → ℝ := Sum.elim (fun i => G i) fun _ _ => 1
  have padded := holder (G := G') μ hk (by simpa using Nat.add_sub_cancel' few)
    (prod_nonneg (s := Rᶜ) fun i _ => μ.ex_nonneg _ (hG i)) hF (by rintro (i | i) ω <;> simp [G', hG]) fun ω => by
      rw [prod_congr rfl fun i hi => (μ.ex_congr (const i (mem_compl.1 hi) · ω)).trans (μ.ex_const _)]
      simpa only [G', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const_one, mul_one,
        prod_coe_sort R (G · ω), prod_compl_mul_prod] using h ω
  simpa only [G', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Law.ex_const, prod_const_one, mul_one,
    prod_coe_sort R fun i => μ.ex (G i), prod_compl_mul_prod] using padded

end Holder

variable {μ : Law (ι → V)}

/-- The coordinates with the same set of readers form a block. We average over one block at a time. -/
private theorem finner_blocks (hμ : IsProduct μ) (hk : k ≠ 0) (readers : ι → Finset J) (blocks : List (Finset J))
    (few : ∀ R ∈ blocks, #R ≤ k) {F : (ι → V) → ℝ} {G : J → (ι → V) → ℝ}
    (own : ∀ i, DependsOn (G i) {p | i ∈ readers p ∧ readers p ∈ blocks})
    (hF : ∀ T, 0 ≤ F T) (hG : ∀ i T, 0 ≤ G i T) (h : ∀ T, F T ^ k ≤ ∏ i, G i T) : μ.ex F ^ k ≤ ∏ i, μ.ex (G i) := by
  induction blocks generalizing F G with
  | nil => exact holder_few μ hk ∅ k.zero_le (fun i _ _ _ => own i (by simp)) hF hG h
  | cons R blocks ih =>
    let average (X : (ι → V) → ℝ) (T) := μ.ex fun T' => X (splice {p | readers p ≠ R} T T')
    have mean (X) : μ.ex X = μ.ex (average X) := hμ.resample (S := fun _ => {p | readers p ≠ R}) (fun _ _ _ => rfl) X
    rw [mean F, prod_congr rfl fun i _ => mean (G i)]
    refine ih (fun R hR => few R (.tail _ hR)) (fun i T₁ T₂ same => μ.ex_congr fun T' => own i fun p hp => ?_)
      (fun _ => μ.ex_nonneg _ fun _ => hF _) (fun _ _ => μ.ex_nonneg _ fun _ => hG ..) fun T =>
      holder_few μ hk R (few R (.head _)) (fun i hi _ _ => own i fun p hp => ?_) (fun _ => hF _) (fun _ _ => hG ..)
        fun _ => h _
    · by_cases inside : readers p = R
      · simp [inside]
      · simpa [inside] using same p ⟨hp.1, (List.mem_cons.1 hp.2).resolve_left inside⟩
    · have outside : readers p ≠ R := fun inside => hi (inside ▸ hp.1)
      simp [outside]

/-- **Lemma 6.5.** Finner's inequality, for events such that each coordinate matters to at most `k` of them. -/
theorem finner (hμ : IsProduct μ) (hk : k ≠ 0) (readers : ι → Finset J) (few : ∀ p, #(readers p) ≤ k)
    (A : J → (ι → V) → Prop) (own : ∀ i, DependsOn (A i) {p | i ∈ readers p}) :
    (μ.pr fun T => ∀ i, A i T) ^ k ≤ ∏ i, μ.pr (A i) := by
  classical
  simp only [Law.pr_eq]
  refine finner_blocks hμ hk readers (univ.filter (#· ≤ k)).toList (by simp)
    (fun i _ _ same => by simp only [own i fun p hp => same p ⟨hp, by simpa using few p⟩])
    (fun _ => by positivity) (fun _ _ => by positivity) fun T => ?_
  split_ifs with all
  · simp [all]
  · exact (zero_pow hk).trans_le (prod_nonneg fun _ _ => by positivity)

end NikeParties
