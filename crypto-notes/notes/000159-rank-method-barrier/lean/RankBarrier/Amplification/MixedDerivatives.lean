import RankBarrier.Amplification.DerivativeSpans
import Shared.Algebra.Primes.Lucas

/-!
# From order `θ` to the mixed derivatives of order `pθ` (Step 3 of Lemma A.2)

Let `θ` be a power of the characteristic `p`. By Lucas's theorem, every derivative of order at most `pθ` is a product of `p`
derivatives of order at most `θ`, except for the pure ones of order `pθ`. By Petridis's lemma, applying these `p` times to a
suitable subspace costs only about `p` times as many dimensions as applying them once.
-/

namespace RankBarrier

open Module Finset
open MvPolynomial (monomialsUpToDegree mem_monomialsUpToDegree)

variable {F ν : Type} [Field F] {h : ℕ} {S T : Submodule (RationalFn F h) (ν → RationalFn F h)}

local notation "K" => RationalFn F h
local notation "Λ" => monomialsUpToDegree (Fin h)

/-- `T` contains the derivatives of `S` of order at most `θ`, except possibly the *pure* ones, which have order `θ` in a
single variable. -/
def ContainsMixed (θ : ℕ) (S T : Submodule K (ν → K)) : Prop :=
  ∀ α : Fin h →₀ ℕ, ∑ j, α j ≤ θ → (∀ j, α j < θ) → ∀ u ∈ S, hasseVec α u ∈ T

theorem containsMixed_one (S : Submodule K (ν → K)) : ContainsMixed 1 S S := fun α _ small u hu => by
  rwa [show α = 0 from Finsupp.ext fun j => Nat.lt_one_iff.1 (small j), hasseVec_zero]

/-! ## Factoring a derivative -/

/-- By Vandermonde's identity, if `(|α| choose m)` is nonzero then so is some `(α choose β)` with `|β| = m`. -/
private theorem exists_choose_ne_zero (α : Fin h → ℕ) (s : Finset (Fin h)) {m : ℕ} (hm : ((∑ j ∈ s, α j).choose m : F) ≠ 0) :
    ∃ β : Fin h →₀ ℕ, ∑ j, β j = m ∧ (∀ j ∉ s, β j = 0) ∧ ∀ j, ((α j).choose (β j) : F) ≠ 0 := by
  induction s using Finset.induction_on generalizing m with
  | empty => cases m with
    | zero => exact ⟨0, by simp⟩
    | succ m => simp at hm
  | insert i s hi ih =>
    rw [sum_insert hi, Nat.add_choose_eq, Nat.cast_sum] at hm
    obtain ⟨x, hx, ne⟩ := exists_ne_zero_of_sum_ne_zero hm
    rw [Nat.cast_mul, mul_ne_zero_iff] at ne
    obtain ⟨β, sum, outside, nonzero⟩ := ih ne.2
    refine ⟨.single i x.1 + β, by simpa [sum_add_distrib, Finsupp.single_apply, sum] using hx, fun j hj => ?_, fun j => ?_⟩
    · rw [mem_insert, not_or] at hj
      simp [outside j hj.2, Ne.symm hj.1]
    · obtain rfl | other := eq_or_ne i j
      · simpa [outside i hi] using ne.1
      · simpa [other] using nonzero j

/-- Some of the coordinates of a mixed exponent have a sum in the interval `[θ, pθ)`. -/
private theorem exists_partial_sum {p θ : ℕ} (hp : 2 ≤ p) (hθ : 0 < θ) {α : Fin h → ℕ} (lower : θ ≤ ∑ j, α j)
    (upper : ∑ j, α j ≤ p * θ) (mixed : ∀ j, α j < p * θ) : ∃ s, θ ≤ ∑ j ∈ s, α j ∧ ∑ j ∈ s, α j < p * θ := by
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ j, α j ≠ 0)
  have := add_sum_erase univ α (mem_univ j)
  have := Nat.mul_le_mul_right θ hp
  by_cases all : ∑ j, α j < p * θ
  · exact ⟨univ, lower, all⟩
  by_cases one : θ ≤ α j
  · exact ⟨{j}, by simpa using ⟨one, mixed j⟩⟩
  · exact ⟨univ.erase j, by omega⟩

variable (p : ℕ) [prime : Fact p.Prime] [CharP F p] {i : ℕ}

/-- A mixed derivative of order between `θ = pⁱ` and `pθ` has a factor of order `θ`. -/
private theorem exists_factor {α : Fin h →₀ ℕ} (lower : p ^ i ≤ ∑ j, α j) (upper : ∑ j, α j ≤ p * p ^ i)
    (mixed : ∀ j, α j < p * p ^ i) : ∃ β β', α = β + β' ∧ ∑ j, β j = p ^ i ∧ (multiChoose β β' : F) ≠ 0 := by
  have pos : 0 < p ^ i := Nat.pow_pos prime.out.pos
  obtain ⟨s, lower, upper⟩ := exists_partial_sum prime.out.two_le pos lower upper mixed
  have lucas : ((∑ j ∈ s, α j).choose (p ^ i) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p, Nat.dvd_iff_mod_eq_zero, Choose.choose_pow_modEq_div,
      Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul pos).2 upper)]
    exact (Nat.div_pos lower pos).ne'
  obtain ⟨β, sum, -, nonzero⟩ := exists_choose_ne_zero α s lucas
  obtain ⟨β', rfl⟩ := exists_add_of_le (show β ≤ α from fun j =>
    not_lt.1 fun lt => nonzero j (by rw [Nat.choose_eq_zero_of_lt lt, Nat.cast_zero]))
  exact ⟨β, β', rfl, sum, by rw [multiChoose, Nat.cast_prod]; exact prod_ne_zero_iff.2 fun j _ => nonzero j⟩

/-- So `Λ_θ Λ_(kθ) S` contains the mixed derivatives of order at most `(k + 1)θ`, for `k < p`. -/
private theorem hasseVec_mem_derivSpan_derivSpan {k : ℕ} (hk : k < p) {α : Fin h →₀ ℕ} (order : ∑ j, α j ≤ (k + 1) * p ^ i)
    (mixed : ∀ j, α j < p * p ^ i) {u : ν → K} (hu : u ∈ S) :
    hasseVec α u ∈ derivSpan (Λ (p ^ i)) (derivSpan (Λ (k * p ^ i)) S) := by
  rcases le_total (∑ j, α j) (p ^ i) with small | large
  · exact hasseVec_mem_derivSpan (mem_monomialsUpToDegree.2 small) (le_derivSpan (by simp) hu)
  obtain ⟨β, β', rfl, sum, nonzero⟩ := exists_factor (F := F) p large (order.trans (Nat.mul_le_mul_right _ hk)) mixed
  have nonzero : (multiChoose β β' : K) ≠ 0 := map_natCast (algebraMap F K) _ ▸ (map_ne_zero _).2 nonzero
  rw [← Submodule.smul_mem_iff _ nonzero, ← hasseVec_hasseVec]
  refine hasseVec_mem_derivSpan (mem_monomialsUpToDegree.2 sum.le) (hasseVec_mem_derivSpan (mem_monomialsUpToDegree.2 ?_) hu)
  simp only [Finsupp.add_apply, sum_add_distrib, sum, Nat.succ_mul] at order
  omega

/-! ## Counting dimensions -/

variable [Fintype ν]

private theorem isLowerSet_upToDegree (k : ℕ) : IsLowerSet (SetLike.coe (Λ k)) := fun _ _ le hα =>
  mem_monomialsUpToDegree.2 ((sum_le_sum fun j _ => le j).trans (mem_monomialsUpToDegree.1 hα))

/-- For a subspace of least excess, each application of `Λ_θ` adds at most `λ = 1 + 1/p` times as many dimensions as the one
before. So `k + 1` of them add at most `1 + λ + … + λᵏ` times as many as the first. -/
private theorem finrank_derivSpan_derivSpan_le
    (least : ∀ U ≤ S, excess (Λ (p ^ i)) (1 + (p : ℝ)⁻¹) S ≤ excess (Λ (p ^ i)) (1 + (p : ℝ)⁻¹) U) {k : ℕ} (hk : k < p) :
    (finrank K (derivSpan (Λ (p ^ i)) (derivSpan (Λ (k * p ^ i)) S)) - finrank K S : ℝ) ≤
      p * ((1 + (p : ℝ)⁻¹) ^ (k + 1) - 1) * (finrank K (derivSpan (Λ (p ^ i)) S) - finrank K S) := by
  have inv : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.2 prime.out.ne_zero)
  induction k with
  | zero =>
    rw [derivSpan_eq_self (S := S) (by simp) (by simp [Finsupp.ext_iff])]
    simp [inv]
  | succ k ih =>
    have factors : derivSpan (Λ ((k + 1) * p ^ i)) S ≤ derivSpan (Λ (p ^ i)) (derivSpan (Λ (k * p ^ i)) S) :=
      derivSpan_le.2 fun α hα u =>
        have order := mem_monomialsUpToDegree.1 hα
        hasseVec_mem_derivSpan_derivSpan p (by omega) order fun j =>
          ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans order).trans_lt
            (Nat.mul_lt_mul_of_pos_right hk (Nat.pow_pos prime.out.pos))
    have petridis := excess_derivSpan_le (isLowerSet_upToDegree _) least (isLowerSet_upToDegree ((k + 1) * p ^ i)) (by simp)
    have previous := mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (Nat.cast_le.2 (Submodule.finrank_mono factors)) _).trans (ih (by omega)))
      (by positivity : 0 ≤ 1 + (p : ℝ)⁻¹)
    simp only [excess] at petridis
    linear_combination petridis + previous - (finrank K (derivSpan (Λ (p ^ i)) S) - finrank K S : ℝ) * inv

omit prime in
/-- The arithmetic of Step 3, which rests on `(1 + 1/p)ᵖ ≤ 3`. The hypothesis is inequality (A.3). -/
private theorem total_cost_le (hp : 1 ≤ p) {growth loss c : ℝ} (hg : 0 ≤ growth) (hl : 0 ≤ loss)
    (first : growth + (p : ℝ)⁻¹ * loss ≤ c) : c + loss + (p * ((1 + (p : ℝ)⁻¹) ^ p - 1) - 1) * growth ≤ 2 * p * c := by
  have hp : (1 : ℝ) ≤ p := mod_cast hp
  have inv : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have three : (1 + (p : ℝ)⁻¹) ^ p ≤ 3 := Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le
  linear_combination mul_le_mul_of_nonneg_right three (by positivity : 0 ≤ p * growth) +
    mul_le_mul_of_nonneg_left first (by linarith : (0 : ℝ) ≤ 2 * p - 1) +
    mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hp) hl - 2 * loss * inv

/-- **Steps 2 and 3 of Lemma A.2.** If `T` contains the derivatives of `S` of order at most `θ = pⁱ`, then at `2p` times the
cost it contains the mixed derivatives of order at most `pθ`. -/
theorem exists_containsMixed {c : ℝ} (contains : derivSpan (Λ (p ^ i)) S ≤ T) (cost : finrank K T ≤ finrank K S + c) :
    ∃ S' T' : Submodule K (ν → K),
      S' ≤ S ∧ T ≤ T' ∧ finrank K T' ≤ finrank K S' + 2 * p * c ∧ ContainsMixed (p * p ^ i) S' T' := by
  obtain ⟨S', le, least⟩ := exists_least_excess (Λ (p ^ i)) (1 + (p : ℝ)⁻¹) S
  have succ : p - 1 + 1 = p := Nat.sub_add_cancel prime.out.pos
  have growth := finrank_derivSpan_derivSpan_le p (fun U hU => least U (hU.trans le)) (k := p - 1) (by omega)
  have first := least S le_rfl
  have T₁_le : derivSpan (Λ (p ^ i)) S' ≤ T ⊓ derivSpan (Λ (p ^ i)) (derivSpan (Λ ((p - 1) * p ^ i)) S') :=
    le_inf ((derivSpan_mono subset_rfl le).trans contains) (derivSpan_mono subset_rfl (le_derivSpan (by simp)))
  refine ⟨S', T ⊔ derivSpan (Λ (p ^ i)) (derivSpan (Λ ((p - 1) * p ^ i)) S'), le, le_sup_left, ?_, fun α order mixed u hu =>
    Submodule.mem_sup_right (hasseVec_mem_derivSpan_derivSpan p (by omega) (by rwa [succ]) mixed hu)⟩
  have mono {U U' : Submodule K (ν → K)} (le : U ≤ U') : (finrank K U : ℝ) ≤ finrank K U' :=
    Nat.cast_le.2 (Submodule.finrank_mono le)
  have S'_le := mono (le_derivSpan (S := S') (by simp : 0 ∈ Λ (p ^ i)))
  simp only [excess, succ] at first growth
  generalize derivSpan (Λ (p ^ i)) (derivSpan (Λ ((p - 1) * p ^ i)) S') = Tₚ at growth T₁_le ⊢
  generalize derivSpan (Λ (p ^ i)) S' = T₁ at growth T₁_le first S'_le
  have sum := congrArg (Nat.cast (R := ℝ)) (Submodule.finrank_sup_add_finrank_inf_eq T Tₚ)
  rw [Nat.cast_add, Nat.cast_add] at sum
  have := total_cost_le p prime.out.pos (sub_nonneg.2 S'_le) (sub_nonneg.2 (mono le)) (c := c) (by linarith [mono contains])
  linarith [mono T₁_le]

end RankBarrier
