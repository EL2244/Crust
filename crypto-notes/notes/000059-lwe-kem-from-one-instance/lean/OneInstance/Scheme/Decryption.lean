import OneInstance.Scheme.NoiseTail
import OneInstance.Scheme.Sampler

/-!
# Decryption almost never fails (Section 4)

The terms with `A` cancel, and beside the message only products of short vectors remain. For every key they are almost
always too small to affect the outcome.
-/

noncomputable section
namespace OneInstance
open Finset Matrix

/-- The vector `(-v, u)` for the recipient's secret vector `(u, v)`. Its inner product with the sender's `(x, w)` is
the noise `⟨u, w⟩ - ⟨v, x⟩`. -/
def turned {n R : Type} [Neg R] (key : n ⊕ n → R) : n ⊕ n → R := Sum.elim (fun i => -key (.inr i)) fun i => key (.inl i)

/-- The terms with `A` cancel in `b - ⟨z, v⟩`. -/
theorem only_noise_remains {n R : Type} [Fintype n] [CommRing R] (A : Matrix n n R) (key e : n ⊕ n → R) (message : R) :
    (key ∘ .inl + A *ᵥ (key ∘ .inr)) ⬝ᵥ (e ∘ .inr) + message - (e ∘ .inl + Aᵀ *ᵥ (e ∘ .inr)) ⬝ᵥ (key ∘ .inr)
      = turned key ⬝ᵥ e + message := by
  have cancel : (A *ᵥ (key ∘ .inr)) ⬝ᵥ (e ∘ .inr) = (Aᵀ *ᵥ (e ∘ .inr)) ⬝ᵥ (key ∘ .inr) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  have noise : turned key ⬝ᵥ e = -((e ∘ .inl) ⬝ᵥ (key ∘ .inr)) + (key ∘ .inl) ⬝ᵥ (e ∘ .inr) := by
    simp [dotProduct, turned, Fintype.sum_sum_type, mul_comm]
  rw [add_dotProduct, add_dotProduct, cancel, noise]
  ring

/-- The residue has a representative of absolute value below 2048. -/
def SmallNoise (z : Zq) : Prop := ∃ t : ℤ, |t| < 2048 ∧ z = t

/-- A small noise does not affect the decoded bit. -/
theorem SmallNoise.decodes {z : Zq} (small : SmallNoise z) (bit : Bool) :
    decide ((z + if bit then 4096 else 0).val ∈ Icc 2048 6143) = bit := by
  obtain ⟨t, small, rfl⟩ := small
  obtain ⟨above, below⟩ := abs_lt.1 small
  have zero := ZMod.val_intCast (n := 8191) t
  have one := ZMod.val_intCast (n := 8191) (t + 4096)
  rw [Int.cast_add, Int.cast_ofNat] at one
  cases bit
  · rw [ite_eq_right Bool.false_ne_true, add_zero, decide_eq_false_iff_not, mem_Icc]
    omega
  · rw [ite_eq_left rfl, decide_eq_true_eq, mem_Icc]
    omega

namespace Parameters

/-- Chernoff's bound, with the base `x`, for the probability that the noise of one bit is not small. -/
def noiseBound (P : Parameters) {K : Type} [Field K] (x : K) : K :=
  2 * ((∏ a, ((∑ b, P.t b * signedPower x (a.val * b.val)) / (P.n + P.n : ℕ)) ^ P.t a) / x ^ 2048)

variable {P : Parameters}

/-- It holds for every secret vector of the recipient, and a uniform one of the sender. -/
theorem pr_noise_large_le (listed : P ∈ sets) {key : P.Pair} (secret : key ∈ P.Ω) {x : ℝ} (large : 1 ≤ x) :
    (P.uniformSecret.pr fun e => ¬SmallNoise (turned key ⬝ᵥ e)) ≤ P.noiseBound x := by
  obtain ⟨τ, rfl⟩ := secret
  obtain ⟨entry, list, right⟩ := exists_entries listed
  rw [← counts_reorder entry finSumFinEquiv] at right
  -- Both vectors are shuffles of a list `L` of integers, and so the noise is an integer.
  let L (i : Fin P.n ⊕ Fin P.n) : ℕ := entry (finSumFinEquiv i)
  have integer (σ) : turned (shuffle τ (P.pairOfList P.L)) ⬝ᵥ shuffle σ (P.pairOfList P.L)
      = (turned (shuffle τ fun i => (L i : ℤ)) ⬝ᵥ shuffle σ fun i => (L i : ℤ) : ℤ) := by
    have cast (σ i) : shuffle σ (P.pairOfList P.L) i = (shuffle σ (fun i => (L i : ℤ)) i : ℤ) := by
      simp only [list, pairOfList_ofFn, shuffle, L]
      split_ifs <;> simp only [Int.cast_neg, Int.cast_natCast]
    rw [dotProduct, dotProduct, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    cases i <;> simp only [turned, cast, Sum.elim_inl, Sum.elim_inr, Int.cast_mul, Int.cast_neg]
  have size (i) : (turned (shuffle τ fun i => (L i : ℤ)) i).natAbs = L ((Equiv.sumComm _ _).trans τ.1 i) := by
    cases i <;> simp [turned, shuffle, apply_ite Int.natAbs]
  rw [uniformSecret_eq, pr_law]
  refine (Law.pr_mono _ fun σ notSmall => not_lt.1 fun small => notSmall ⟨_, small, integer σ⟩).trans
    ((pr_dotProduct_large_le large (turned (shuffle τ fun i => (L i : ℤ))) L 2048).trans_eq ?_)
  -- The bound depends only on the counts.
  simp only [size]
  rw [Equiv.prod_comp _ fun i => (∑ j, signedPower x (L i * L j)) / Fintype.card (Fin P.n ⊕ Fin P.n),
    prod_by_counts (fun i => entry (finSumFinEquiv i))
      fun a => (∑ j, signedPower x (a.val * L j)) / Fintype.card (Fin P.n ⊕ Fin P.n)]
  have inner (a : ℕ) : ∑ j, signedPower x (a * L j) = ∑ b, P.t b * signedPower x (a * b.val) :=
    right ▸ sum_by_counts (fun i => entry (finSumFinEquiv i)) fun b => signedPower x (a * b.val)
  simp only [inner, right, Fintype.card_sum, Fintype.card_fin, noiseBound]

/-- The failure probability for every key and message, by a union bound over the bits. -/
theorem error_le (listed : P ∈ sets) {keys} (drawn : keys ∈ P.scheme.gen.support) (μ : P.Message) {x : ℝ} (large : 1 ≤ x) :
    P.scheme.error keys μ ≤ P.m * (P.ρ * P.noiseBound x) := by
  obtain ⟨A, -, drawn⟩ := Law.mem_support_bind.1 drawn
  obtain ⟨key, sampled, rfl⟩ := Law.mem_support_map.1 drawn
  have oneBit (bit : Fin P.ℓA × Fin ℓB) :
      ((P.sample.iid (Fin ℓB)).pr fun e => ¬SmallNoise (turned (key bit.1) ⬝ᵥ e bit.2)) ≤ P.ρ * P.noiseBound x := by
    have alone := Law.pr_pi_apply (fun _ : Fin ℓB => P.sample) bit.2 fun e : P.Pair => ¬SmallNoise (turned (key bit.1) ⬝ᵥ e)
    refine alone.trans_le ((sample_pr_le listed _).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (pr_noise_large_le listed (mem_Ω_of_sampled listed (Law.mem_support_pi.1 sampled bit.1)) large) P.ρ_nonneg
  have union := Law.pr_exists_le_card_mul_const _ oneBit
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at union
  refine le_trans ((Law.pr_map _ _ _).trans_le (Law.pr_mono _ fun e wrong => ?_)) union
  by_contra none
  refine wrong (congrArg some (funext fun j => funext fun i => ?_))
  have right := (not_not.1 (not_exists.1 none (i, j))).decodes (μ j i)
  rwa [← only_noise_remains A] at right

/-- For a rational base, the bound can be evaluated exactly. -/
private theorem error_le_of_evaluated (listed : P ∈ sets) (x ρ δ : ℚ) (ties : P.ρ ≤ ρ)
    (evaluated : 1 ≤ x ∧ 0 ≤ P.noiseBound x ∧ P.m * (ρ * P.noiseBound x) ≤ δ)
    {keys} (drawn : keys ∈ P.scheme.gen.support) (μ : P.Message) : P.scheme.error keys μ ≤ δ := by
  obtain ⟨large, nonneg, small⟩ := evaluated
  have rational : P.noiseBound (x : ℝ) = (P.noiseBound x : ℚ) := by
    simp only [noiseBound, signedPower]
    push_cast
    rfl
  calc P.scheme.error keys μ ≤ P.m * (P.ρ * (P.noiseBound x : ℚ)) :=
        rational ▸ error_le listed drawn μ (by exact_mod_cast large)
    _ ≤ P.m * (ρ * (P.noiseBound x : ℚ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ties (by exact_mod_cast nonneg)) (Nat.cast_nonneg _)
    _ ≤ δ := by exact_mod_cast small

end Parameters

/-! ## The three sets

The bounds are below `2 ^ -202.3`, `2 ^ -356.3` and `2 ^ -282.5`. -/

set_option exponentiation.threshold 400

theorem error₁_le {keys} (drawn : keys ∈ set₁.scheme.gen.support) (μ) : set₁.scheme.error keys μ ≤ 0.8 / 2 ^ 202 :=
  (Parameters.error_le_of_evaluated (P := set₁) (by simp [sets]) 1.154 1.0178 (0.8 / 2 ^ 202) (ρ₁_le.trans (by norm_num))
    (by decide +kernel) drawn μ).trans (by norm_num)

theorem error₂_le {keys} (drawn : keys ∈ set₂.scheme.gen.support) (μ) : set₂.scheme.error keys μ ≤ 0.8 / 2 ^ 356 :=
  (Parameters.error_le_of_evaluated (P := set₂) (by simp [sets]) 1.283 1.0318 (0.8 / 2 ^ 356) (ρ₂_le.trans (by norm_num))
    (by decide +kernel) drawn μ).trans (by norm_num)

theorem error₃_le {keys} (drawn : keys ∈ set₃.scheme.gen.support) (μ) : set₃.scheme.error keys μ ≤ 0.7 / 2 ^ 282 :=
  (Parameters.error_le_of_evaluated (P := set₃) (by simp [sets]) 1.22 1.05006 (0.7 / 2 ^ 282) (ρ₃_le.trans (by norm_num))
    (by decide +kernel) drawn μ).trans (by norm_num)

/-- **Decryption succeeds** for every key and every message, except with probability below `2⁻²⁰²`. -/
theorem decryption_succeeds : DecryptionSucceeds := by
  intro P listed
  simp only [sets, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> intro keys drawn μ
  · exact (error₁_le drawn μ).trans_lt (by norm_num)
  · exact (error₂_le drawn μ).trans_lt (by norm_num)
  · exact (error₃_le drawn μ).trans_lt (by norm_num)

end OneInstance
