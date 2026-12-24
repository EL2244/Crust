import EquivalenceEncryption.Background.CountingCodes
import EquivalenceEncryption.Rigidity.InvariantCodes.Vectors
import EquivalenceEncryption.Rigidity.Modules.Invariants

/-! # A symmetric or skew-symmetric matrix preserves few self-dual codes (Lemma 10.7)

The induction is the paper's, with two changes. It counts the invariant codes, and divides by the number of all codes only at the
end, so Witt's theorem is not needed. And in place of `r` it follows the rank of `A - λ` for one fixed `λ` in the field, capped at
half the dimension. For the best `λ` this is at most `r`. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Finset QuadraticSpace
open scoped Classical

section Induction
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [QuadraticSpace F V] {p k n : ℕ}

/-- Counting the pairs of an invariant code and one of its non-zero vectors in two ways. -/
theorem invariantCount_mul [Fintype V] (hp : Fintype.card F = p) (A : V →ₗ[F] V) (dimension : finrank F V = 2 * k) :
    invariantCount A * (p ^ k - 1) = ∑ v with v ≠ 0, Nat.card {C // IsInvariantCode A C ∧ v ∈ C} := by
  have := Fintype.ofFinite (Submodule F V)
  simp only [invariantCount, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun C _ => ?_
  by_cases h : IsInvariantCode A C
  · have half : k = finrank F C := by have := h.selfDual.finrank_eq; omega
    rw [ite_eq_left h, one_mul, ← card_filter, half, ← card_mem_submodule hp, ← card_erase_of_mem (a := 0) (by simp)]
    exact congrArg card (by ext v; simp [h])
  · simp [h]

/-- The bound on the number of invariant codes, for the dimension `2 k ≤ n`, the capped rank `m` and a centralizer of dimension
`H`. -/
def countBound (p n k m H : ℕ) : ℝ := 3 ^ k * (2 * n * p) ^ m * (p : ℝ) ^ (H / 8 - k / 2 : ℝ)

/-- How the bound changes from `V` to `⟨v⟩ᗮ / ⟨v⟩`. -/
theorem countBound_step (hp : 0 < p) (hn : 0 < n) {k' m m' H H' c ρ w : ℕ} (hk : k' + c = k) (hm : m' + ρ ≤ m)
    (hH : H' + 4 * w ≤ H + 4 * c) :
    countBound p n k' m' H' ≤ countBound p n k m H * ((p / 3) ^ c / (2 * n * p) ^ ρ / √p ^ w) := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 hp
  subst hk
  have ranks : (2 * n * p : ℝ) ^ m' ≤ (2 * n * p) ^ m / (2 * n * p) ^ ρ := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact_mod_cast Nat.pow_le_pow_right (by positivity) hm
  have centralizers : (p : ℝ) ^ (H' / 8 - k' / 2 : ℝ) ≤ (p : ℝ) ^ (H / 8 - (k' + c : ℕ) / 2 : ℝ) * p ^ c / √p ^ w := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ w, ← Real.rpow_mul pos.le, ← Real.rpow_natCast _ c, ← Real.rpow_add pos,
      ← Real.rpow_sub pos]
    refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hp) ?_
    rify at hH ⊢
    linarith
  unfold countBound
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ranks (by positivity)) centralizers (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add, div_pow]
  field_simp

/-- **The induction.** A self-adjoint or skew-adjoint operator with a small centralizer preserves few self-dual subspaces. -/
theorem invariantCount_le [NeZero (2 : F)] (hp : Fintype.card F = p) (large : 8 ≤ p) {ε : F} (hε : ε ≠ 0) (c : F)
    {A : V →ₗ[F] V} (adjoint : AreAdjoint A (ε • A)) (dimension : finrank F V = 2 * k) (le : 2 * k ≤ n) :
    invariantCount A ≤ countBound p n k (min k (2 * k - nullity A (X - C c))) (homDim A A) := by
  have hp0 : 0 < p := by omega
  induction k using Nat.strong_induction_on generalizing V with
  | _ k ih =>
  have : Finite V := Module.finite_of_finite F
  have := Fintype.ofFinite V
  obtain rfl | pos := k.eq_zero_or_pos
  · have bot (C : Submodule F V) : C = ⊥ := Submodule.finrank_eq_zero.1 (by have := C.finrank_le; omega)
    have one : invariantCount A ≤ 1 := Finite.card_le_one_iff_subsingleton.2 ⟨fun C D => Subtype.ext ((bot _).trans (bot _).symm)⟩
    simpa [countBound] using (Nat.cast_le_one.2 one).trans (Real.one_le_rpow (Nat.one_le_cast.2 hp0) (by positivity))
  have hn : 0 < n := by omega
  obtain ⟨β, hβ, β_eq⟩ : ∃ β, 0 < β ∧ β = countBound p n k (min k (2 * k - nullity A (X - C c))) (homDim A A) :=
    ⟨_, by unfold countBound; positivity, rfl⟩
  let Y := LinearMap.ker (aeval A (X - C c))
  -- The codes that contain a given vector are counted in `⟨v⟩ᗮ / ⟨v⟩`.
  have through (v : V) (nonzero : v ≠ 0) : Nat.card {C // IsInvariantCode A C ∧ v ∈ C} ≤
      β * ((1 / (6 * n)) ^ #(weyrDrop A v) / √p ^ ∑ ν ∈ weyrDrop A v, weyr A ν +
        if Exceptional Y v then p / 3 / √p ^ finrank F Y else 0) := by
    rcases isEmpty_or_nonempty {C // IsInvariantCode A C ∧ v ∈ C} with _ | ⟨⟨code, hcode, mem⟩⟩
    · rw [Nat.card_of_isEmpty, Nat.cast_zero]
      split_ifs <;> positivity
    obtain ⟨Q, _, _, _, _, R, adjoint', h⟩ := exists_descent adjoint hε (hcode.le_ortho mem mem)
    have smaller := h.finrank_add
    have ones := (weyrDrop_nonempty A nonzero).card_pos
    have eigenspace : nullity A (X - C c) ≤ nullity R (X - C c) + 2 := by
      rw [← weyr_linear, ← weyr_linear]
      exact h.weyr_le _
    have fits := rank_add_nullity R (X - C c)
    obtain ⟨k', hk⟩ : ∃ k', k' + #(weyrDrop A v) = k := ⟨k - #(weyrDrop A v), by omega⟩
    refine (Nat.cast_le.2 h.card_le).trans ((ih k' (by omega) adjoint' (by omega) (by omega)).trans ?_)
    by_cases stays : #(weyrDrop A v) = 1 ∧ nullity R (X - C c) + 2 ≤ nullity A (X - C c)
    · -- The rank stays the same only if `v` is exceptional.
      have eigenvector := h.eigenvector stays.1 _ stays.2
      have exceptional : Exceptional Y v := ⟨hcode.selfDual.form_eq_zero mem mem, eigenvector.1, eigenvector.2⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hβ.le)
      rw [ite_eq_left exceptional, β_eq]
      refine (countBound_step hp0 hn hk (ρ := 0) (w := nullity A (X - C c)) (m := min k (2 * k - nullity A (X - C c))) (by omega)
        (le_trans (by linarith [exceptional.nullity_le adjoint]) h.homDim_le)).trans_eq ?_
      rw [stays.1, pow_one, pow_zero, div_one]
      rfl
    · -- Otherwise the capped rank drops by at least `dim ⟨v⟩`.
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by split_ifs <;> positivity)) hβ.le)
      rw [β_eq, show (1 / (6 * n) : ℝ) = p / 3 / (2 * n * p) by field_simp; norm_num, div_pow]
      exact countBound_step hp0 hn hk (by omega) h.homDim_le
  have big : (8 : ℝ) ≤ p ^ k := by exact_mod_cast large.trans (Nat.le_self_pow pos.ne' p)
  have pairs := congrArg (Nat.cast (R := ℝ)) (invariantCount_mul hp A dimension)
  push_cast [Nat.cast_sub (Nat.one_le_pow k p hp0)] at pairs
  rw [← β_eq]
  refine le_of_mul_le_mul_right (pairs.trans_le ((sum_le_sum fun v hv => through v (mem_filter.1 hv).2).trans ?_)) (by linarith)
  rw [← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hβ.le
  linarith [sum_ordinary_le hp A dimension hn le, sum_exceptional_le hp Y dimension {v | v ≠ 0}]

end Induction

open Matrix in
/-- **Lemma 10.7.** A matrix with `Nᵀ = ±N` preserves a uniform self-dual code with probability about `p ^ (-Δ / 8)` at most. -/
theorem pr_preserves_le {p : OddPrime} {n : ℕ} (four : 4 ∣ n) (pos : 0 < n) (large : 8 ≤ p.val) {N : Table p n} {ε : 𝔽 p}
    (hε : ε ≠ 0) (symmetric : Nᵀ = ε • N) :
    ((uniformSelfDual p n).pr fun C => C ⬝ N ≤ C) ≤
      √3 ^ n * (2 * n * p.val) ^ minRank (weyrOf N) * (p.val : ℝ) ^ (-Δ (weyrOf N) / 8 : ℝ) := by
  obtain ⟨k, even, rfl⟩ : ∃ k, 2 ∣ k ∧ n = 2 * k := ⟨n / 2, by omega⟩
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.2 p.prime.pos
  have dimension := finrank_fin_fun (𝔽 p) (n := 2 * k)
  have adjoint : AreAdjoint N.vecMulLinear (ε • N.vecMulLinear) := fun x y => by
    simp only [form_pi, LinearMap.smul_apply, vecMulLinear_apply]
    rw [← vecMul_smul, ← symmetric, vecMul_transpose, dotProduct_mulVec]
  obtain ⟨c, best⟩ : ∃ c, min k (2 * k - nullity N.vecMulLinear (X - C c)) ≤ minRank (weyrOf N) := by
    rcases Nat.lt_or_ge (minRank (weyr N.vecMulLinear)) k with small | big
    · exact (exists_eigenvalue N.vecMulLinear (by omega)).imp fun c h => by unfold weyrOf; omega
    · exact ⟨0, (min_le_left ..).trans big⟩
  have fraction : ((uniformSelfDual p (2 * k)).pr fun C => C ⬝ N ≤ C) =
      invariantCount N.vecMulLinear / Nat.card {C : Code p (2 * k) // SelfDual C} := by
    rw [uniformSelfDual, Law.pr_cond (pr_unif_pos (exists_selfDual p four)), pr_unif', pr_unif',
      div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
    congr 2
    exact Nat.card_congr (Equiv.subtypeEquivRight fun C =>
      ⟨fun h => ⟨h.1, (End.mem_invtSubmodule_iff_map_le _).2 h.2⟩,
        fun h => ⟨h.selfDual, (End.mem_invtSubmodule_iff_map_le _).1 h.invariant⟩⟩)
  have exponent : (-Δ (weyrOf N) / 8 : ℝ) = homDim N.vecMulLinear N.vecMulLinear / 8 - k / 2 - k.choose 2 := by
    have complement := congrArg (Nat.cast (R := ℝ)) (dimension ▸ Δ_add_homDim N.vecMulLinear)
    push_cast at complement
    rw [Nat.cast_choose_two]
    linarith
  rw [fraction, exponent, Real.rpow_sub hp, Real.rpow_natCast, ← mul_div_assoc, pow_mul, Real.sq_sqrt (by norm_num)]
  refine div_le_div₀ (by positivity) ((invariantCount_le (ZMod.card p.val) large hε c adjoint dimension le_rfl).trans ?_)
    (by positivity) (by exact_mod_cast pow_le_card_selfDual p even)
  unfold countBound
  gcongr
  exact_mod_cast Nat.mul_pos (Nat.mul_pos two_pos pos) p.prime.pos

end EquivalenceEncryption.Rigidity
