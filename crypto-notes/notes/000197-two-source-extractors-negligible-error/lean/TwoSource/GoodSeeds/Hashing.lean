import TwoSource.GoodSeeds.FixedSeeds

/-!
# Appending a hash of the source to the advice (the proof of Lemma 9.5)

A seed is a pair `(ζ, y)` of a key for the hash function and a seed for the correlation breaker. It is good if `ζ`
rarely gives a collision, and `y` works conditioned on every list of hash values that is not very unlikely.

The paper averages over the hash values. Here they are included in the union bound, which makes the conditions on
`ζ` and on `y` separate.
-/

noncomputable section

namespace TwoSource

variable {Ω ι α Seed Advice Key Hash β : Type} [Finite β] [Nonempty β]
  (CB : α → Seed → Advice × Key × Hash → β) (H : Key → α → Hash) (μ : Law Ω) (X : ι → Ω → α)

/-- The correlation breaker, with the key and the hash of the source appended to its advice. -/
def hashed (x : α) (seed : Key × Seed) (a : Advice) : β := CB x seed.2 (a, seed.1, H seed.1 x)

/-- The probability that, under the key `ζ`, another variable has the same hash as `X i`. -/
def collisionProb (i : ι) (ζ : Key) : ℝ := μ.pr fun ω => ∃ j, j ≠ i ∧ H ζ (X j ω) = H ζ (X i ω)

/-- Take `X i` and any `u` further variables, each with a string of extended advice. Then the seed `y` works conditioned
on the hash values in the advice being the true ones, unless this has probability below `2⁻ᴬ`. -/
def BreaksAll (i : ι) (u A : ℕ) (δ : ℝ) (y : Seed) : Prop :=
  ∀ c : Fin (u + 1) → ι × Advice × Key × Hash, (c 0).1 = i →
    let E := fun ω => (fun j => H (c j).2.2.1 (X (c j).1 ω)) = fun j => (c j).2.2.2
    2⁻¹ ^ A ≤ μ.pr E → Breaks CB (μ.cond E) (fun ω j => X (c j).1 ω) (fun j => (c j).2) δ y

variable {CB H μ X} {i : ι} {u k A : ℕ} {ε δ : ℝ}

/-- Step 1: on average over the key, collisions are rare. -/
theorem mean_collisionProb_le [Fintype ι] [Finite Key] [Nonempty Key] (nonneg : 0 ≤ ε)
    (universal : ∀ x x', x ≠ x' → ((unif Key).pr fun ζ => H ζ x = H ζ x') ≤ ε)
    (distinct : ∀ ω ∈ μ.support, ∀ j, X j ω = X i ω → j = i) :
    (unif Key).ex (collisionProb H μ X i) ≤ Fintype.card ι * ε := by
  refine (Law.ex_comm _ _ _).trans_le (μ.ex_le_const_support fun ω hω => ?_)
  refine (unif Key).pr_exists_le_card_mul_const (E := fun j ζ => j ≠ i ∧ H ζ (X j ω) = H ζ (X i ω)) fun j => ?_
  by_cases hj : j = i
  · exact (Law.pr_eq_zero _ fun _ h => h.1 hj).trans_le nonneg
  · exact (Law.pr_mono _ fun _ => And.right).trans (universal _ _ (mt (distinct ω hω j) hj))

/-- Step 2: a union bound over the variables and the extended advice. -/
theorem pr_not_breaksAll_le [Fintype ι] [Fintype Advice] [Fintype Key] [Fintype Hash] [Finite Seed] [Nonempty Seed]
    (breaker : IsCorrelationBreaker CB u k ε) (source : μ.IsSource (X i) (k + A)) (nonneg : 0 ≤ ε) (pos : 0 < δ) :
    ((unif Seed).pr fun y => ¬BreaksAll CB H μ X i u A δ y) ≤
      Fintype.card (Fin (u + 1) → ι × Advice × Key × Hash) * (ε / δ) := by
  simp only [BreaksAll, not_forall, exists_prop]
  refine Law.pr_exists_le_card_mul_const _ fun c => ?_
  by_cases likely : (c 0).1 = i ∧
    2⁻¹ ^ A ≤ μ.pr fun ω => (fun j => H (c j).2.2.1 (X (c j).1 ω)) = fun j => (c j).2.2.2
  · obtain ⟨rfl, likely⟩ := likely
    exact (Law.pr_mono _ fun _ h => h.2.2).trans
      (breaker.pr_not_breaks_le (X := fun ω j => X (c j).1 ω) (source.cond likely) _ pos)
  · exact (Law.pr_eq_zero _ fun _ h => likely ⟨h.1, h.2.1⟩).trans_le (by positivity)

/-- Step 3: conditioning on the hash values. They are unlikely, or show a collision, or leave constant advice that
differs from that of the first evaluation. -/
theorem BreaksAll.goodSeed [Fintype Hash] {y : Seed} (h : BreaksAll CB H μ X i u A δ y) (nonneg : 0 ≤ δ) (ζ : Key) :
    GoodSeed (hashed CB H) μ X i u
      (δ + (Fintype.card (Fin (u + 1) → Hash) * 2⁻¹ ^ A + collisionProb H μ X i ζ)) (ζ, y) := by
  classical
  refine goodSeed_of_tuples fun index seeds advice first seed => ?_
  let G (ω : Ω) (j : Fin (u + 1)) := H (seeds j).1 (X (index j) ω)
  let Unlikely (g : Fin (u + 1) → Hash) := μ.pr (G · = g) < 2⁻¹ ^ A
  let Collision (g : Fin (u + 1) → Hash) := ∃ j, index j ≠ i ∧ (seeds j).1 = (seeds 0).1 ∧ g j = g 0
  have unlikely : (μ.pr fun ω => Unlikely (G ω)) ≤ Fintype.card (Fin (u + 1) → Hash) * 2⁻¹ ^ A := by
    refine le_trans (μ.pr_mono fun ω hω => ⟨G ω, hω, rfl⟩)
      (μ.pr_exists_le_card_mul_const (E := fun g ω => Unlikely g ∧ G ω = g) fun g => ?_)
    by_cases hg : Unlikely g
    · exact (μ.pr_mono fun _ => And.right).trans hg.le
    · exact (μ.pr_eq_zero fun _ h => hg h.1).trans_le (by positivity)
  have collision : (μ.pr fun ω => Collision (G ω)) ≤ collisionProb H μ X i ζ :=
    μ.pr_mono fun ω ⟨j, other, key, value⟩ => ⟨index j, other, by simpa only [G, key, seed, first] using value⟩
  refine ((Law.uniformGiven_of_cond G (fun g => if Unlikely g ∨ Collision g then 1 else δ) fun g _ => ?_).mono
    ?_).comp Prod.snd
  · split_ifs with bad
    · exact Law.uniformGiven_one _ _ _
    have likely : 2⁻¹ ^ A ≤ μ.pr (G · = g) := not_lt.1 (not_or.1 bad).1
    have value {ω} (hω : ω ∈ (μ.cond (G · = g)).support) (j) : hashed CB H (X (index j) ω) (seeds j) (advice j) =
        CB (X (index j) ω) (seeds j).2 (advice j, (seeds j).1, g j) := by
      rw [← ((Law.mem_support_cond (lt_of_lt_of_le (by positivity) likely)).1 hω).2]
      rfl
    have breaks := h (fun j => (index j, advice j, (seeds j).1, g j)) first likely (fun j => (seeds j).2) (by rw [seed])
    refine (breaks.congr fun ω hω => value hω 0).of_determined fun ω hω ω' hω' eq => funext fun j => ?_
    refine (value hω j).trans ((congrFun eq ⟨j, fun same => ?_⟩).trans (value hω' j).symm)
    simp only [Prod.mk.injEq] at same
    exact bad (.inr ⟨j, fun eq => j.2 (Prod.ext eq same.1), same.2⟩)
  · rw [μ.ex_ite fun ω => Unlikely (G ω) ∨ Collision (G ω)]
    linarith [μ.pr_or_le (fun ω => Unlikely (G ω)) fun ω => Collision (G ω),
      mul_nonneg (μ.pr_nonneg fun ω => Unlikely (G ω) ∨ Collision (G ω)) nonneg]

/-- **Lemma 9.5**, for any correlation breaker and hash function. The union bound is over `2 ^ Λ` choices. -/
theorem IsCorrelationBreaker.mostSeedsGood [Fintype Advice] [Nonempty Advice] [Fintype Key] [Nonempty Key]
    [Fintype Hash] [Finite Seed] [Nonempty Seed] {a Λ ν : ℕ}
    (breaker : IsCorrelationBreaker CB u k (2⁻¹ ^ (Λ + (ν + 1) + (ν + 2))))
    (universal : ∀ x x', x ≠ x' → ((unif Key).pr fun ζ => H ζ x = H ζ x') ≤ 2⁻¹ ^ (u + (ν + 1 + (ν + 2))))
    (ha : Fintype.card (Advice × Key × Hash) ≤ 2 ^ a) (hΛ : (u + a) * (u + 1) ≤ Λ) :
    MostSeedsGood (hashed CB H) (k + (Λ + (ν + 1))) u (2⁻¹ ^ ν) := by
  intro Ω ι _ μ X i few source distinct
  have : Nonempty ι := ⟨i⟩
  have sources : Fintype.card ι ≤ 2 ^ u := few.trans Nat.lt_two_pow_self
  have choices : Fintype.card (Fin (u + 1) → ι × Advice × Key × Hash) ≤ 2 ^ Λ := by
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos hΛ)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, pow_mul, pow_add 2]
    gcongr
  have values : Fintype.card (Fin (u + 1) → Hash) ≤ 2 ^ Λ :=
    (Fintype.card_le_of_surjective (fun c j => (c j).2.2.2) fun g =>
      ⟨fun j => (i, Classical.arbitrary _, Classical.arbitrary _, g j), rfl⟩).trans choices
  have badKeys : ((unif Key).pr fun ζ => 2⁻¹ ^ (ν + 2) < collisionProb H μ X i ζ) ≤ 2⁻¹ ^ (ν + 1) := by
    refine (Law.pr_gt_le _ (fun _ => μ.pr_nonneg _) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 ?_)
    rw [← pow_add]
    exact (mean_collisionProb_le (by positivity) universal distinct).trans (mul_half_pow_le sources le_rfl)
  have badSeeds : ((unif Seed).pr fun y => ¬BreaksAll CB H μ X i u (Λ + (ν + 1)) (2⁻¹ ^ (ν + 2)) y) ≤
      2⁻¹ ^ (ν + 1) := by
    refine (pr_not_breaksAll_le breaker source (by positivity) (by positivity)).trans ?_
    rw [pow_add _ _ (ν + 2), mul_div_cancel_right₀ _ (by positivity)]
    exact mul_half_pow_le choices le_rfl
  rw [← pr_unif_fst (Ξ := Seed)] at badKeys
  rw [← pr_unif_snd (Ξ := Key)] at badSeeds
  refine (Law.pr_le_add _ fun seed bad => ?_).trans ((add_le_add badKeys badSeeds).trans_eq (by ring))
  by_contra good
  rw [not_or, not_lt, not_not] at good
  refine bad ((good.2.goodSeed (by positivity) seed.1).mono ?_)
  exact (add_le_add le_rfl (add_le_add (mul_half_pow_le values le_rfl) good.1)).trans_eq (by ring)

end TwoSource
