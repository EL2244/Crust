import ThreeQueryLCC.Guess.Entropy

/-!
# The stall (Step 1 of Lemma 9.2)

We add copies of `ψ x` and of `u x` to the register `E` for as long as one of them lowers `H(A | E)` by more than `D`.
The entropy lies between `0` and `ln dim A`, so this stops after at most `ln dim A / D` copies.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Matrix Finset Real
open Fintype (card)

variable {A W E X : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] [Fintype E] [Fintype X]
  {ψ : X → A → ℝ} {w : X → W → ℝ} {Φ : Matrix E X ℝ} {s : ℝ}

/-- The penalty of an operator that ignores the new register is unchanged. -/
theorem penalty_lift (hw : ∀ x, w x ⬝ᵥ w x = 1) (Y : Matrix (A × E) (A × E) ℝ) :
    ‖onRight A (adjoin w Φ)ᵀ * lift W Y‖² = ‖onRight A Φᵀ * Y‖² := by
  have entry (p q) : (onRight A (adjoin w Φ)ᵀ * lift W Y) p q = (onRight A Φᵀ * Y) p (q.1, q.2.2) * w p.2 q.2.1 := by
    simp only [onRight_mul_apply, Fintype.sum_prod_type_right, sum_mul]
    exact sum_congr rfl fun e _ => by simp [lift, adjoin_apply]; ring
  have hw' (x) : ∑ b, w x b * w x b = 1 := hw x
  rw [frob, sum_middle]
  refine sum_congr rfl fun q _ => sum_comm.trans ?_
  simp only [entry, mul_mul_mul_comm _ (w _ _), ← mul_sum, hw', mul_one]

theorem cost_lift (hw : ∀ x, w x ⬝ᵥ w x = 1) (Y : Matrix (A × E) (A × E) ℝ) :
    cost ψ (adjoin w Φ) s (lift W Y) = cost ψ Φ s Y := by
  rw [cost, adjoin_adjoin, lift_mul_interpose, ← map_sub, frob_interpose hw, penalty_lift hw, cost]

variable [DecidableEq E]

variable (ψ w Φ) in
/-- The conditional mutual information `I(A : W | E) = H(A | E) - H(A | WE)`, where `W` holds `w x`. -/
def condMutualInfo : ℝ := condEntropy ψ Φ - condEntropy ψ (adjoin w Φ)

variable (ψ w Φ) in
/-- The part of `I(A : W | E)` that belongs to the scale `s`. -/
def gain (s : ℝ) : ℝ := minCost ψ Φ s - minCost ψ (adjoin w Φ) s

theorem hasIntegral_gain (hψ : ∀ x, ψ x ⬝ᵥ ψ x = 1) (hw : ∀ x, w x ⬝ᵥ w x = 1) (hΦ : ‖Φ‖² = 1) :
    HasIntegral (gain ψ w Φ) (condMutualInfo ψ w Φ) :=
  ((hasIntegral_minCost hψ hΦ).sub (hasIntegral_minCost hψ ((frob_adjoin hw Φ).trans hΦ))).congr
    (fun _ _ => sub_sub_sub_cancel_right _ _ _) rfl

/-- **Lemma 9.1**, for resolvents. If `A` and `W` are nearly independent given `E`, then the paths with and without `W`
nearly agree. -/
theorem path_sub_le_gain (hw : ∀ x, w x ⬝ᵥ w x = 1) (hs : 0 < s) :
    ‖path ψ (adjoin w Φ) s - interpose w (path ψ Φ s)‖² ≤ gain ψ w Φ s := by
  have := minCost_add_le ψ (adjoin w Φ) hs (lift W (cutoff ψ Φ s))
  rw [cost_lift hw, adjoin_adjoin, lift_mul_interpose] at this
  exact le_sub_iff_add_le'.2 this

/-- The columns of `Φ` are states, each with the same probability. -/
def IsUniform (Φ : Matrix E X ℝ) : Prop := ∀ x, Φᵀ x ⬝ᵥ Φᵀ x = (card X : ℝ)⁻¹

omit [DecidableEq E] in
theorem IsUniform.frob_eq [Nonempty X] (h : IsUniform Φ) : ‖Φ‖² = 1 :=
  (sum_congr rfl fun x _ => h x).trans (by simp)

omit [DecidableEq E] [DecidableEq W] in
theorem IsUniform.adjoin (h : IsUniform Φ) (hw : ∀ x, w x ⬝ᵥ w x = 1) : IsUniform (adjoin w Φ) := fun x =>
  (tensor_dotProduct (w x) (w x) (Φᵀ x) (Φᵀ x)).trans (by rw [hw, h, one_mul])

/-- **The stall.** Given a small register `E`, neither another copy of `ψ x` nor a copy of `w x` says much more about
`A`. -/
theorem exists_stall [Nonempty X] [Nonempty A] [Nonempty W] (hψ : ∀ x, ψ x ⬝ᵥ ψ x = 1) (hw : ∀ x, w x ⬝ᵥ w x = 1)
    {D L : ℝ} (hD : 0 < D) (hA : log (card A) ≤ L) (hW : log (card W) ≤ L) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (Φ : Matrix E X ℝ), IsUniform Φ ∧
      card E ≤ exp (log (card A) / D * L) ∧ condMutualInfo ψ ψ Φ ≤ D ∧ condMutualInfo ψ w Φ ≤ D := by
  by_contra never
  -- Otherwise, `j` copies lower the entropy by `j * D`, for every `j`.
  have falls (j : ℕ) : ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (Φ : Matrix E X ℝ), IsUniform Φ ∧
      card E ≤ exp (j * L) ∧ condEntropy ψ Φ + j * D ≤ log (card A) := by
    induction j with
    | zero =>
      have h : IsUniform (of fun (_ : Unit) (_ : X) => √(card X : ℝ)⁻¹) := fun x =>
        (Fintype.sum_unique _).trans (mul_self_sqrt (by positivity))
      exact ⟨Unit, _, _, _, h, by simp, by simpa using condEntropy_le hψ h.frob_eq⟩
    | succ j ih =>
      obtain ⟨E, _, _, Φ, hΦ, size, entropy⟩ := ih
      have few : j ≤ log (card A) / D := (le_div_iff₀ hD).2 (by linarith [condEntropy_nonneg hψ hΦ.frob_eq])
      have small := size.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right few ((log_natCast_nonneg _).trans hA)))
      have grow {V : Type} [Fintype V] (hV : log (card V) ≤ L) : card (V × E) ≤ exp ((j + 1 : ℕ) * L) := by
        rw [Fintype.card_prod, Nat.cast_mul, Nat.cast_succ, add_one_mul, exp_add, mul_comm]
        exact mul_le_mul size ((le_exp_log _).trans (exp_le_exp.2 hV)) (by positivity) (by positivity)
      obtain h | h := not_and_or.1 fun h => never ⟨E, _, ‹_›, Φ, hΦ, small, h⟩
      · exact ⟨_, _, inferInstance, _, hΦ.adjoin hψ, grow hA, by rw [condMutualInfo] at h; push_cast; linarith⟩
      · exact ⟨_, _, inferInstance, _, hΦ.adjoin hw, grow hW, by rw [condMutualInfo] at h; push_cast; linarith⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (log (card A) / D)
  obtain ⟨E, _, _, Φ, hΦ, -, entropy⟩ := falls j
  linarith [(div_lt_iff₀ hD).1 hj, condEntropy_nonneg hψ hΦ.frob_eq]

end ThreeQueryLCC.Guess
