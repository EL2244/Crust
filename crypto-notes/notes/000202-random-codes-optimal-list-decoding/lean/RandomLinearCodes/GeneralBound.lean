import RandomLinearCodes.Statements
import RandomLinearCodes.GeneralBound.BadLists
import RandomLinearCodes.GeneralBound.RandomMatrix

/-!
# Theorem 4.1

Codewords that are all close to one word have many coincidences (Step 1), and with high probability no list has many
coincidences (`BadLists`).
-/

open Finset Matrix LinearCode

namespace RandomLinearCodes

variable {F : Type} [Field F] [DecidableEq F] {k n L ℓ : ℕ} {ρ : ℝ} {G : Matrix (Fin k) (Fin n) F}

/-- Without coincidences, all but one of the codewords would differ from `y` in every position. Each coincidence removes
one of these differences. -/
theorem le_sum_dist_add_coincidences (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin k → F)) (y : Fin n → F) :
    n * (#S - 1) ≤ ∑ x ∈ S, hammingDist (x ᵥ* G) y + ∑ i, coincidences (· ⬝ᵥ Gᵀ i = y i) S := by
  simp only [hammingDist_eq_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine le_trans (by simp) (sum_le_sum (f := fun _ => #S - 1) fun i _ => ?_)
  have : (∑ x ∈ S, if (x ᵥ* G) i = y i then 0 else 1) + agreeing (· ⬝ᵥ Gᵀ i = y i) S = #S := by
    rw [agreeing, card_filter, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_congr rfl fun x _ => ?_
    rw [show (x ᵥ* G) i = x ⬝ᵥ Gᵀ i from rfl]
    split_ifs <;> rfl
  unfold coincidences
  omega

/-- **Step 1.** If no list is bad, the row space is average-radius list-decodable. -/
theorem decodable_of_not_hasBadList (hn : 0 < n) (good : ¬HasBadList ρ L G) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) :
    AvgRadiusDecodable (ofGenerator G : Set (Fin n → F)) (ℓ / (ℓ + 1) * (1 - ρ)) ℓ := by
  intro y T hT size
  choose! message encodes using fun c hc => mem_ofGenerator.1 (hT c hc)
  have injective : Set.InjOn message T := fun c hc d hd h => by rw [← encodes c hc, h, encodes d hd]
  rw [← card_image_of_injOn injective] at size
  have few := not_le.1 fun h => good ⟨T.image message, by omega, by omega, y, h⟩
  have count := (Nat.cast_le (α := ℝ)).2 (le_sum_dist_add_coincidences G (T.image message) y)
  rw [sum_image injective, sum_congr rfl fun c hc => by rw [encodes c hc]] at count
  rw [size, Nat.add_sub_cancel] at few count
  simp only [relDist, ← sum_div]
  rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (by positivity), lt_div_iff₀ (Nat.cast_pos.2 hn)]
  push_cast at few count
  linarith

/-- If no list is bad, the matrix has full rank: a nonzero `x` with `x G = 0` would make the list `{0, x}` bad. -/
theorem dim_of_not_hasBadList (hL : 1 ≤ L) (hρ : ρ ≤ 1) (good : ¬HasBadList ρ L G) : (ofGenerator G).dim = k := by
  refine (dim_ofGenerator fun x hx => ?_).trans (Fintype.card_fin k)
  by_contra hne
  have size := card_pair hne
  have both (i : Fin n) : coincidences (· ⬝ᵥ Gᵀ i = 0) {x, 0} = 1 := by
    have : x ⬝ᵥ Gᵀ i = 0 := congrFun hx i
    rw [coincidences, agreeing, filter_true_of_mem (by simpa using this), size]
  refine good ⟨{x, 0}, by omega, by omega, fun _ => 0, ?_⟩
  simpa [both, size] using mul_le_of_le_one_left n.cast_nonneg hρ

theorem dim_le_length {R : ℝ} (hk : k = R * n) (hR : R ≤ 1) : k ≤ n :=
  Nat.cast_le.1 (hk.trans_le (mul_le_of_le_one_left n.cast_nonneg hR))

theorem rate_pos {R : ℝ} (k_pos : 0 < k) (hk : k = R * n) : 0 < R :=
  pos_of_mul_pos_left (hk ▸ Nat.cast_pos.2 k_pos) n.cast_nonneg

/-- **Theorem 4.1.** -/
theorem general_bound : GeneralBound := by
  intro F _ _ _ n k L R ε k_pos hk hε gap hL
  have hR := rate_pos k_pos hk
  have hkn := dim_le_length hk (by linarith)
  -- Steps 2 and 3: a random matrix rarely has a bad list.
  have rare : (unif (Matrix (Fin k) (Fin n) F)).pr (HasBadList (R + ε) L) ≤
      min 9.16 (16 ^ binaryEntropy (R + ε)) ^ n * (Fintype.card F : ℝ) ^ (L - ε * n) := by
    rw [show L - ε * n = k + L - (R + ε) * n by rw [hk]; ring, min_def]
    split_ifs
    · exact pr_hasBadList_le_const hL (by linarith)
    · exact pr_hasBadList_le_entropy hL (by linarith) (by linarith)
  -- Step 1: a matrix without one generates a code of dimension `k` that is list-decodable.
  refine le_trans ((sub_le_sub_left rare 1).trans ?_) (pr_rowSpace_le hkn _)
  rw [← Law.pr_not]
  refine Law.pr_mono _ fun G good => ⟨dim_of_not_hasBadList hL (by linarith) good, fun ℓ h1 hℓ => ?_⟩
  rw [sub_sub]
  exact decodable_of_not_hasBadList (k_pos.trans_le hkn) good h1 hℓ

end RandomLinearCodes
