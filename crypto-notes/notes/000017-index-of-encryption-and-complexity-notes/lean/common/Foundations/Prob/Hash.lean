import Foundations.Prob.Indist

/-! Collision probability: when it is nearly minimal, the law is close to uniform.
The leftover hash lemma. -/

noncomputable section

namespace Pke

variable {α : Type} {ε : ℝ}

/-- The probability that two independent samples are equal. -/
noncomputable def Law.collision (μ : Law α) : ℝ := μ.ex fun a => μ.pr (· = a)

theorem Law.collision_eq_sum [Fintype α] (μ : Law α) : μ.collision = ∑ a, μ.pr (· = a) ^ 2 := by
  simp only [collision, μ.ex_eq_sum, sq]

theorem collision_law {Ω : Type} [Finite Ω] [Nonempty Ω] (X : Ω → α) :
    (law X).collision = (unif (Ω × Ω)).pr fun p => X p.2 = X p.1 := by
  rw [unif_prod]
  rfl

theorem close_unif_of_collision [Fintype α] [Nonempty α] {μ : Law α} (hε : 0 ≤ ε)
    (h : μ.collision ≤ (1 + 4 * ε ^ 2) / Fintype.card α) : Close ε μ (unif α) := by
  have pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have variance : ∑ a, |μ.pr (· = a) - 1 / Fintype.card α| ^ 2 = ∑ a, μ.pr (· = a) ^ 2 - 1 / Fintype.card α := by
    simp only [sq_abs, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      μ.sum_pr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  refine close_of_sum_abs (le_of_sq_le_sq ?_ (by positivity))
  simp only [pr_unif_eq]
  calc _ ≤ Fintype.card α * ∑ a, |μ.pr (· = a) - 1 / Fintype.card α| ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ Fintype.card α * ((1 + 4 * ε ^ 2) / Fintype.card α - 1 / Fintype.card α) := by
      rw [variance, ← μ.collision_eq_sum]
      gcongr
    _ = (2 * ε) ^ 2 := by
      field_simp
      ring

section Hash
variable {Z W Y : Type} [Nonempty Z] [Nonempty W]

/-- The collision probability of the pair of hash function and hash value. -/
theorem collision_hash [Fintype Z] [Finite W] (H : Z → W → Y) :
    (law fun p : Z × W => (p.1, H p.1 p.2)).collision =
      1 / Fintype.card Z * (unif (Z × W × W)).pr fun p => H p.1 p.2.1 = H p.1 p.2.2 := by
  have point (z y) : (law fun p : Z × W => (p.1, H p.1 p.2)).pr (· = (z, y)) =
      1 / Fintype.card Z * (unif W).pr fun w => y = H z w := by
    rw [law_prod, Law.pr_bind, Law.ex_eq_sum, Finset.sum_eq_single_of_mem z (Finset.mem_univ z), pr_unif_eq]
    · simp [eq_comm]
    · intro z' _ hz
      rw [pr_law]
      simp [Law.pr, hz]
  rw [← law_equiv (Equiv.prodAssoc Z W W) id |>.trans law_id, pr_law, unif_prod, Law.pr_bind, ← Law.ex_const_mul]
  exact congrArg (unif (Z × W)).ex (funext fun p => point _ _)

/-- Under a universal hash function two uniform points collide when they coincide, and otherwise only with
small probability. -/
theorem pr_hash_eq_le [Finite Z] [Fintype W] {H : Z → W → Y} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w w', w ≠ w' → ((unif Z).pr fun z => H z w = H z w') ≤ c) :
    ((unif (Z × W × W)).pr fun p => H p.1 p.2.1 = H p.1 p.2.2) ≤ c + 1 / Fintype.card W := by
  classical
  have equal : ((unif (W × W)).pr fun w => w.2 = w.1) = 1 / Fintype.card W := by
    simpa [Law.collision, pr_unif_eq] using (collision_law fun w : W => w).symm
  calc _ = (unif (W × W)).ex fun w => (unif Z).pr fun z => H z w.1 = H z w.2 :=
        congrArg (Law.pr · _) (law_prod' fun p => p)
    _ ≤ (unif (W × W)).ex fun w => c + if w.2 = w.1 then 1 else 0 := by
        refine Law.ex_mono _ fun w => ?_
        split_ifs with e
        · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left hc)
        · exact (h _ _ (Ne.symm e)).trans_eq (add_zero c).symm
    _ = c + 1 / Fintype.card W := by rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, equal]

end Hash

/-- The leftover hash lemma under a bound on the collision probability. -/
theorem leftover_hash {Z W Y : Type} [Finite Z] [Nonempty Z] [Finite W] [Nonempty W] [Fintype Y] [Nonempty Y]
    (H : Z → W → Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ((unif (Z × W × W)).pr fun p => H p.1 p.2.1 = H p.1 p.2.2) ≤ (1 + 4 * δ ^ 2) / Fintype.card Y) :
    Close δ (law fun p : Z × W => (p.1, H p.1 p.2)) (unif (Z × Y)) := by
  have := Fintype.ofFinite Z
  refine close_unif_of_collision hδ ?_
  rw [collision_hash, Fintype.card_prod, Nat.cast_mul, ← one_mul (1 + 4 * δ ^ 2), mul_div_mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The leftover hash lemma when the family is universal and the hashed point is uniform. -/
theorem leftover_hash_of_universal {Z W Y : Type} [Finite Z] [Nonempty Z] [Fintype W] [Nonempty W] [Fintype Y]
    [Nonempty Y] (H : Z → W → Y)
    (universal : ∀ w w', w ≠ w' → ((unif Z).pr fun z => H z w = H z w') ≤ 1 / Fintype.card Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (card : (Fintype.card Y : ℝ) ≤ 4 * δ ^ 2 * Fintype.card W) :
    Close δ (law fun p : Z × W => (p.1, H p.1 p.2)) (unif (Z × Y)) := by
  refine leftover_hash H hδ ((pr_hash_eq_le (by positivity) universal).trans ?_)
  rw [add_div, add_le_add_iff_left, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)
    (Nat.cast_pos.2 Fintype.card_pos), one_mul]
  exact card

/-- The leftover hash lemma for additive maps with surjective differences. -/
theorem leftover_hash_add {A W Y : Type} [AddGroup A] [Finite A] [Fintype W] [Nonempty W] [AddCommGroup Y] [Fintype Y]
    (H : W → A →+ Y) (onto : ∀ w w', w ≠ w' → Function.Surjective (H w - H w')) {δ : ℝ} (hδ : 0 ≤ δ)
    (card : (Fintype.card Y : ℝ) ≤ 4 * δ ^ 2 * Fintype.card W) :
    Close δ (law fun p : A × W => (p.1, H p.2 p.1)) (unif (A × Y)) :=
  leftover_hash_of_universal (fun a w => H w a) (fun w w' ne => by
    simpa only [AddMonoidHom.sub_apply, sub_eq_zero] using
      (pr_eq_of_unif (law_of_surjective _ (onto w w' ne)) 0).le) hδ card

/-- The inequality by which the leftover hash lemma yields l + 1 bits with error 2 ^ (-l) out of n ≥ 3 l
uniform bits. -/
theorem two_mul_two_pow_le {l n : ℕ} (h : 3 * l ≤ n) : (2 : ℝ) * 2 ^ l ≤ 4 * (1 / 2 ^ l) ^ 2 * 2 ^ n :=
  calc (2 : ℝ) * 2 ^ l ≤ 4 * 2 ^ l := by gcongr; norm_num
    _ = 4 * (1 / 2 ^ l) ^ 2 * 2 ^ (3 * l) := by rw [pow_mul']; field_simp
    _ ≤ _ := by gcongr; exact one_le_two

end Pke
