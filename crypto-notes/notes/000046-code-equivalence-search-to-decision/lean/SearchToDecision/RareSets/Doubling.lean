import SearchToDecision.RareSets.Regular
import SearchToDecision.Analysis.Quantile

/-!
# Doubling the number of steps

Say that the value of `p` *stays* at `x` if, from nearly every neighbor of `x`, one more step brings back a fraction `1/Λ` of
`p(x)` on average. At a regular point this can be improved in two ways, which are the two parts of the proof of Lemma 11.3.

* At a constant share of the neighbors, the value of `T p` stays with the factor about `√Λ`. The exceptions become 8 times as
  frequent.
* The value stays for steps of twice the width, with the factor about `Λ^(3/2)`. The frequency of exceptions is about squared.

Together they double the width and replace `Λ` by about `Λ^(3/4)`, so the losses do not compound. Since the second part has
room to spare, the first needs only the pairwise independence of the middle points, and the paper's threshold functions `g` do
not appear.
-/

noncomputable section
namespace SearchToDecision
open Fintype (card)
namespace RareSets

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] {m : ℕ} {α τ Λ Λ' : ℝ} {p : Matrix ρ ι F → ℝ}
  {x : Matrix ρ ι F}

/-- All but a fraction `ε` of the neighbors `z` of `x` have `T p (z) ≥ p(x) / Λ`. Steps have width `m`. -/
def Stays (m : ℕ) (Λ ε : ℝ) (p : Matrix ρ ι F → ℝ) (x : Matrix ρ ι F) : Prop := T m (fun z => ind (Λ * T m p z < p x)) x ≤ ε

theorem exists_third_element (hq : 4 ≤ card F) : ∃ c : F, c ≠ 0 ∧ c ≠ 1 :=
  ENat.exists_ne_ne_of_three_le (by simpa using Nat.le_of_succ_le hq) 0 1

/-- If the first of three middle points has the least value, and that value is not too small, then the far end has a value nearly
as large, unless the triple is exceptional. -/
theorem exceptional_of_far_small (hp : Floored α p) (hτ : 0 ≤ τ) (hΛ' : 0 ≤ Λ') (root : τ * Λ ≤ Λ' ^ 2) {ℓ : Line F ρ ι m} {c : F}
    (third : c ≠ 0 ∧ c ≠ 1) (large : p x ≤ Λ * T m p (middle x ℓ 0)) (le₁ : T m p (middle x ℓ 0) ≤ T m p (middle x ℓ 1))
    (le₂ : T m p (middle x ℓ 0) ≤ T m p (middle x ℓ c)) (small : Λ' * T m (T m p) (far x ℓ) < T m p (middle x ℓ 0)) :
    Exceptional τ p x ℓ (0, 1, c) := by
  refine ⟨⟨zero_ne_one, third.1.symm, third.2.symm⟩, ?_⟩
  have hu := ((hp.smooth m).pos (middle x ℓ 0)).le
  have hv := (((hp.smooth m).smooth m).pos (far x ℓ)).le
  dsimp only
  generalize T m p (middle x ℓ 0) = u, T m (T m p) (far x ℓ) = v at *
  calc τ * p x * v ^ 2 ≤ τ * (Λ * u) * v ^ 2 := by gcongr
    _ = u * (τ * Λ * v ^ 2) := by ring
    _ ≤ u * u * u := by grw [root, ← mul_pow, small, sq, mul_assoc]
    _ ≤ _ := by have := hu.trans le₁; gcongr

/-- **First part.** The factor `Λ` becomes its square root at a constant share of the neighbors. -/
theorem Stays.square_root (hq : 4 ≤ card F) (hp : Floored α p) (hτ : 0 ≤ τ) (hΛ' : 0 ≤ Λ') (root : τ * Λ ≤ Λ' ^ 2)
    (stays : Stays m Λ (1 / 2 ^ 11) p x) (regular : Regular τ m p x) :
    1 / 2 ^ 13 ≤ T m (fun z => ind (p x ≤ Λ * T m p z ∧ Stays m Λ' (1 / 2 ^ 8) (T m p) z)) x := by
  obtain ⟨c, third⟩ := exists_third_element hq
  -- The target set: the neighbors whose value is among the lowest, but still at least `p(x) / Λ`.
  obtain ⟨a, few, enough⟩ : ∃ a, T m (fun z => ind (T m p z < a)) x ≤ 1 / 2 ^ 10 ∧
      1 / 2 ^ 10 ≤ T m (fun z => ind (T m p z ≤ a)) x := by
    simp only [T_eq_move m _ x]
    exact exists_quantile (unif (Move F ρ ι m)) (fun s => T m p (move x s)) (by norm_num) (by norm_num)
  let target (z : Matrix ρ ι F) : ℝ := ind (p x ≤ Λ * T m p z ∧ T m p z ≤ a)
  let fails (z y : Matrix ρ ι F) : ℝ := ind (Λ' * T m (T m p) y < T m p z)
  have target_large : T m (fun z => ind (T m p z ≤ a)) x ≤ T m target x + T m (fun z => ind (Λ * T m p z < p x)) x := by
    simp only [T_eq_move m _ x]
    exact Law.pr_le_add _ fun s low => (le_or_gt _ _).imp_left fun large => ⟨large, low⟩
  -- From the target set, a failing step needs a still lower middle point, or an exceptional triple.
  have cause (ℓ : Line F ρ ι m) : target (middle x ℓ 0) * fails (middle x ℓ 0) (far x ℓ) ≤
      target (middle x ℓ 0) * ind (T m p (middle x ℓ 1) < a) + target (middle x ℓ 0) * ind (T m p (middle x ℓ c) < a) +
        ind (∃ c, Exceptional τ p x ℓ c) := by
    simp only [target, fails, ← ind_and]
    grw [← ind_or_le, ← ind_or_le]
    refine ind_mono fun ⟨hit, small⟩ => or_iff_not_imp_left.2 fun lowest => ⟨(0, 1, c), ?_⟩
    simp only [hit, true_and, not_or, not_lt] at lowest
    exact exceptional_of_far_small hp hτ hΛ' root third hit.1 (hit.2.trans lowest.1) (hit.2.trans lowest.2) small
  have rarely_fails := Law.ex_mono (unif _) cause
  rw [mean_two_steps (fun z y => target z * fails z y), Law.ex_add, Law.ex_add,
    mean_two_middles zero_ne_one target fun z => ind (T m p z < a),
    mean_two_middles third.1.symm target fun z => ind (T m p z < a), ← pr_eq_ex_ind] at rarely_fails
  -- By Markov's inequality, few steps fail from about half of the target set.
  have markov (z) : 1 / 2 ^ 8 * target z ≤
      1 / 2 ^ 8 * ind (p x ≤ Λ * T m p z ∧ Stays m Λ' (1 / 2 ^ 8) (T m p) z) + T m (fun y => target z * fails z y) z := by
    have nonneg : 0 ≤ T m (fails z) z := T_ind_nonneg ..
    simp only [T_const_mul, target]
    refine mul_ind_le (by positivity) fun hit => ?_
    rw [ind_true hit, one_mul]
    rcases le_total (T m (fails z) z) (1 / 2 ^ 8) with rare | frequent
    · linarith only [nonneg, ind_true (P := _ ∧ Stays m Λ' (1 / 2 ^ 8) (T m p) z) ⟨hit.1, rare⟩]
    · exact le_add_of_nonneg_of_le (by positivity) frequent
  have half := T_mono m markov x
  rw [T_add_fun, T_const_mul, T_const_mul] at half
  rw [Stays] at stays
  rw [Regular] at regular
  grw [few, regular] at rarely_fails
  linarith only [half, rarely_fails, target_large, enough, stays]

/-- If three middle points have large values and the far end has a small one, the triple is exceptional. -/
theorem exceptional_of_three_large (hp : Floored α p) (hΛ : 0 < Λ) (hΛ' : 0 ≤ Λ') (root : τ * Λ ^ 3 ≤ Λ' ^ 2) {ℓ : Line F ρ ι m}
    {c d e : F} (distinct : c ≠ d ∧ c ≠ e ∧ d ≠ e) (hc : p x ≤ Λ * T m p (middle x ℓ c)) (hd : p x ≤ Λ * T m p (middle x ℓ d))
    (he : p x ≤ Λ * T m p (middle x ℓ e)) (small : Λ' * T m (T m p) (far x ℓ) < p x) : Exceptional τ p x ℓ (c, d, e) := by
  refine ⟨distinct, le_of_mul_le_mul_left ?_ (pow_pos hΛ 3)⟩
  have hx := (hp.pos x).le
  have hv := (((hp.smooth m).smooth m).pos (far x ℓ)).le
  dsimp only
  generalize T m (T m p) (far x ℓ) = v at *
  calc Λ ^ 3 * (τ * p x * v ^ 2) = p x * (τ * Λ ^ 3 * v ^ 2) := by ring
    _ ≤ p x * (p x * p x) := by grw [root, ← mul_pow, small, sq]
    _ ≤ Λ * T m p (middle x ℓ c) * (Λ * T m p (middle x ℓ d) * (Λ * T m p (middle x ℓ e))) := by gcongr <;> linarith
    _ = _ := by ring

/-- **Second part.** The width doubles. Of four middle points, three have large values unless two have small ones. -/
theorem Stays.double (hq : 4 ≤ card F) (hp : Floored α p) (hΛ : 0 < Λ) (hΛ' : 0 ≤ Λ') (root : τ * Λ ^ 3 ≤ Λ' ^ 2)
    (stays : Stays m Λ (1 / 2 ^ 8) p x) (regular : Regular τ m p x) : Stays (m + m) Λ' (1 / 2 ^ 11) p x := by
  obtain ⟨c⟩ : Nonempty (Fin 4 ↪ F) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  let Low (i : Fin 4) (ℓ : Line F ρ ι m) : Prop := Λ * T m p (middle x ℓ (c i)) < p x
  have two_low (i : Fin 4 × Fin 4) : ℙ[ℓ, i.1 ≠ i.2 ∧ Low i.1 ℓ ∧ Low i.2 ℓ] ≤ 1 / 2 ^ 8 * (1 / 2 ^ 8) := by
    by_cases ne : i.1 ≠ i.2
    · simp only [pr_eq_ex_ind, ind_and, ind_true ne, one_mul]
      rw [mean_two_middles (c.injective.ne ne) (fun z => ind (Λ * T m p z < p x)) fun z => ind (Λ * T m p z < p x)]
      exact mul_self_le_mul_self (T_ind_nonneg ..) stays
    · exact (Law.pr_eq_zero _ fun _ h => ne h.1).trans_le (by norm_num)
  have cause (ℓ : Line F ρ ι m) (small : Λ' * T m (T m p) (far x ℓ) < p x) :
      (∃ i : Fin 4 × Fin 4, i.1 ≠ i.2 ∧ Low i.1 ℓ ∧ Low i.2 ℓ) ∨ ∃ c, Exceptional τ p x ℓ c := by
    refine (Classical.em _).imp_right fun at_most_one => ?_
    obtain ⟨i, others⟩ : ∃ i, ∀ j, j ≠ i → ¬Low j ℓ := by
      by_cases some : ∃ i, Low i ℓ
      · exact some.imp fun i hi j ne hj => at_most_one ⟨(j, i), ne, hj, hi⟩
      · exact ⟨0, fun j _ hj => some ⟨j, hj⟩⟩
    have large (j : Fin 3) := not_lt.1 (others _ (i.succAbove_ne j))
    exact ⟨_, exceptional_of_three_large hp hΛ hΛ' root (by simp) (large 0) (large 1) (large 2) small⟩
  rw [Stays, T_add, T_add]
  calc _ = ℙ[ℓ : Line F ρ ι m, Λ' * T m (T m p) (far x ℓ) < p x] :=
        (mean_two_steps (fun _ y => ind (Λ' * T m (T m p) y < p x)) x).symm
    _ ≤ _ := (Law.pr_le_add _ cause).trans (add_le_add (Law.pr_exists_le_card_mul_const _ two_low) regular)
    _ ≤ 1 / 2 ^ 11 := by norm_num

end RareSets

end SearchToDecision
