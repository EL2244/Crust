import RandomLinearCodes.GeneralBound.UnionBound
import Shared.Probability.Entropy.Binary

/-!
# No list has too many coincidences (Steps 2 and 3 of Theorem 4.1)

The product of the potentials over the tree of a list and over all the columns is estimated in two ways. It is large if the
list has many coincidences (Lemma 3.6), and with high probability it is small for every list (Lemma 4.2).

The paper's Steps 2 and 3 are one computation here, with a parameter `θ`: Step 2 is `θ = 1`, and Step 3 is
`θ = ρ / (1 - ρ)`.
-/

noncomputable section

open Finset Matrix Real

namespace RandomLinearCodes

variable {F : Type} [Field F] [DecidableEq F] {k n L : ℕ} {ρ θ : ℝ}

/-- **(4.2).** A list of `ℓ + 1` messages is *bad* if it has at least `ℓ ρ n` coincidences with some received word. -/
def Bad (ρ : ℝ) (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin k → F)) : Prop :=
  ∃ y : Fin n → F, ρ * n * (#S - 1 : ℕ) ≤ (∑ i, coincidences (· ⬝ᵥ Gᵀ i = y i) S : ℕ)

/-- Some list of between `2` and `L + 1` messages is bad. -/
def HasBadList (ρ : ℝ) (L : ℕ) (G : Matrix (Fin k) (Fin n) F) : Prop := ∃ S, 2 ≤ #S ∧ #S ≤ L + 1 ∧ Bad ρ G S

/-- Lemma 3.6 with `λ = θ² q`, and with `C(ℓ, b) θᵇ ≤ (1 + θ)^ℓ` from the binomial theorem. -/
theorem one_position [Splitting F k] {q : ℝ} (hq : 0 ≤ q) (hθ : 0 < θ) (g : Fin k → F) (z : F) (S : Finset (Fin k → F)) :
    (θ ^ 4 * q) ^ coincidences (· ⬝ᵥ g = z) S / ((1 + θ) ^ 2) ^ (#S - 1) ≤ ∏ P ∈ tree S, P.potential (θ ^ 2 * q) g := by
  refine le_trans ?_ (le_prod_potential (by positivity) g z S)
  have hb : coincidences (· ⬝ᵥ g = z) S ≤ #S - 1 := Nat.sub_le_sub_right (agreeing_le _ S) 1
  unfold placements
  generalize coincidences (· ⬝ᵥ g = z) S = b, #S - 1 = ℓ at hb ⊢
  have pos : (0 : ℝ) < ℓ.choose b := Nat.cast_pos.2 (Nat.choose_pos hb)
  have binomial : θ ^ b * ℓ.choose b ≤ (1 + θ) ^ ℓ := by simpa [mul_comm] using ℓ.sum_choose_mul_pow_le_one_add_pow hθ.le {b}
  rw [div_le_div_iff₀ (by positivity) (pow_pos pos 2)]
  calc _ = (θ ^ 2 * q) ^ b * (θ ^ b * ℓ.choose b) ^ 2 := by ring
    _ ≤ (θ ^ 2 * q) ^ b * ((1 + θ) ^ ℓ) ^ 2 := by gcongr
    _ = _ := by rw [pow_right_comm]

/-- A bad list has a large product of potentials. -/
theorem Bad.le_prod [Splitting F k] {q : ℝ} (hq : 0 ≤ q) (hθ : 0 < θ) (h1 : 1 ≤ θ ^ 4 * q) {G : Matrix (Fin k) (Fin n) F}
    {S : Finset (Fin k → F)} (bad : Bad ρ G S) :
    (((θ ^ 4 * q) ^ ρ / (1 + θ) ^ 2) ^ n) ^ (#S - 1) ≤ ∏ P ∈ tree S, P.totalPotential (θ ^ 2 * q) G := by
  obtain ⟨y, hy⟩ := bad
  have h0 := zero_le_one.trans h1
  have cost : 0 ≤ ((1 + θ) ^ 2) ^ (#S - 1) := pow_nonneg (sq_nonneg _) _
  calc _ = (θ ^ 4 * q) ^ (ρ * n * (#S - 1 : ℕ)) / (((1 + θ) ^ 2) ^ (#S - 1)) ^ n := by
        rw [rpow_mul h0, rpow_mul h0, rpow_natCast, rpow_natCast, div_pow, div_pow, pow_right_comm ((1 + θ) ^ 2)]
    _ ≤ (θ ^ 4 * q) ^ (∑ i, coincidences (· ⬝ᵥ Gᵀ i = y i) S) / (((1 + θ) ^ 2) ^ (#S - 1)) ^ n :=
        div_le_div_of_nonneg_right ((rpow_le_rpow_of_exponent_le h1 hy).trans_eq (rpow_natCast _ _)) (pow_nonneg cost n)
    _ = ∏ i, (θ ^ 4 * q) ^ coincidences (· ⬝ᵥ Gᵀ i = y i) S / ((1 + θ) ^ 2) ^ (#S - 1) := by
        rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ i, ∏ P ∈ tree S, P.potential (θ ^ 2 * q) (Gᵀ i) :=
        prod_le_prod₀ (fun _ _ => div_nonneg (pow_nonneg h0 _) cost) fun i _ => one_position hq hθ _ _ S
    _ = _ := prod_comm

variable [Fintype F]

/-- The two estimates compared. -/
theorem pr_hasBadList_le {μ : ℝ} (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hμ : 1 ≤ μ)
    (mean : ∀ P : FlagPartition F k, (unif (Fin k → F)).ex (P.potential (θ ^ 2 * Fintype.card F)) ≤ μ ^ P.dim) :
    (unif (Matrix (Fin k) (Fin n) F)).pr (HasBadList ρ L) ≤
      (μ * (1 + θ) ^ 2 / (θ ^ 4) ^ ρ) ^ n * (Fintype.card F : ℝ) ^ (k + L - ρ * n) := by
  obtain ⟨_⟩ : Nonempty (Splitting F k) := inferInstance
  have hq : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.2 Fintype.card_pos
  have small {τ} := union_bound (n := n) (τ := τ) hL (mul_nonneg (sq_nonneg θ) (Nat.cast_nonneg _)) (zero_le_one.trans hμ)
    (mean := mean)
  generalize (Fintype.card F : ℝ) = q at hq small ⊢
  have hq0 : 0 < q := one_pos.trans_le hq
  let τ := (θ ^ 4 * q) ^ ρ / (1 + θ) ^ 2
  have hτ : 0 < τ := by unfold τ; positivity
  calc _ ≤ q ^ (k + L) * (μ / τ) ^ n := by
        obtain h1 | h1 := le_total 1 (θ ^ 4 * q)
        · exact (Law.pr_mono _ fun G ⟨S, two, hS, bad⟩ => by exact ⟨S, two, hS, bad.le_prod hq0.le hθ h1⟩).trans (small hτ)
        · -- Here `τ ≤ 1 ≤ μ`, and the bound says nothing.
          have : τ ≤ 1 := (div_le_one (by positivity)).2 ((rpow_le_one (by positivity) h1 hρ).trans (one_le_pow₀ (by linarith)))
          exact (Law.pr_le_one _ _).trans
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (one_le_pow₀ ((one_le_div hτ).2 (this.trans hμ))))
    _ = _ := by
        have : μ / τ = μ * (1 + θ) ^ 2 / (θ ^ 4) ^ ρ / q ^ ρ := by
          rw [div_div_eq_mul_div, mul_rpow (by positivity) hq0.le, div_div]
        rw [this, div_pow _ (q ^ ρ), rpow_sub hq0, rpow_mul hq0.le, ← Nat.cast_add, rpow_natCast, rpow_natCast]
        ring

/-- **Step 2.** The overhead is a factor `4 · 2.29` for each message in each position. -/
theorem pr_hasBadList_le_const (hL : 1 ≤ L) (hρ : 0 ≤ ρ) :
    (unif (Matrix (Fin k) (Fin n) F)).pr (HasBadList ρ L) ≤ 9.16 ^ n * (Fintype.card F : ℝ) ^ (k + L - ρ * n) := by
  rw [show (9.16 : ℝ) = 2.29 * (1 + 1) ^ 2 / (1 ^ 4) ^ ρ by rw [one_pow, one_rpow]; norm_num]
  exact pr_hasBadList_le hL hρ one_pos (by norm_num) fun P => by simpa only [one_pow, one_mul] using P.ex_potential_le

/-- **Step 3.** At low and at high rates, a different `θ` has less overhead. -/
theorem pr_hasBadList_le_entropy (hL : 1 ≤ L) (h0 : 0 < ρ) (h1 : ρ < 1) :
    (unif (Matrix (Fin k) (Fin n) F)).pr (HasBadList ρ L) ≤
      (16 ^ binaryEntropy ρ) ^ n * (Fintype.card F : ℝ) ^ (k + L - ρ * n) := by
  have h1 := sub_pos.2 h1
  let θ := ρ / (1 - ρ)
  have hθ : 0 < θ := div_pos h0 h1
  have overhead : (16 : ℝ) ^ binaryEntropy ρ = (1 + θ) ^ 2 * (1 + θ) ^ 2 / (θ ^ 4) ^ ρ := by
    refine log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    rw [log_div (by positivity) (by positivity), log_rpow (by norm_num), log_rpow (by positivity), ← pow_add, log_pow, log_pow,
      show 1 + θ = (1 - ρ)⁻¹ by unfold θ; field_simp; ring, log_inv, log_div h0.ne' h1.ne',
      show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    push_cast
    linear_combination 4 * binaryEntropy_mul_log_two ρ
  rw [overhead]
  exact pr_hasBadList_le hL h0.le hθ (one_le_pow₀ (by linarith)) fun P => P.ex_potential_le_binomial hθ.le

end RandomLinearCodes
