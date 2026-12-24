import ConstantDepthEncryption.Background.Hybrid
import ConstantDepthEncryption.SparseKeys.Assumption.RegularKeys
import ConstantDepthEncryption.SparseKeys.Assumption.Weight
import ConstantDepthEncryption.SparseKeys.Basic
import ConstantDepthEncryption.Statements.SparseKeys

/-!
# The sparse-key assumption of Degwekar, Vaikuntanathan and Vasudevan (Lemma 13.3 and Corollary 13.2)

Their key is not confined to blocks, but it can be put into blocks at random. Its weight `w` is nearly always above `κ / 4`, and
given `w` it is uniform. So it is a regular key for `w` random blocks. We give each block `√n` columns, where the paper takes as
many as fit.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter Real

/-- In whole numbers, `κ` lies between the squares of `⌊log n⌋` and `⌊log n⌋ + 1`. -/
theorem IsLogSquared.bounds {κ n : ℕ} (h : IsLogSquared κ n) : Nat.log 2 n ^ 2 ≤ κ ∧ κ ≤ (Nat.log 2 n + 1) ^ 2 := by
  have lower := natLog_two_le_logb n
  have upper := (logb_lt_natLog_two_add_one n).le
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) lower 2
  have := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans lower) upper 2
  obtain ⟨above, below⟩ := abs_lt.1 h
  constructor <;> refine Nat.le_of_lt_add_one ((Nat.cast_lt (α := ℝ)).1 ?_) <;> push_cast <;> linarith

/-- **Step 1 of Lemma 13.3.** A key with at most `κ / 4` ones has a negligible probability. -/
theorem light_keys_negligible (c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ ℓ κ, n - 1 ≤ ℓ → IsLogSquared κ n →
    ((sparseVector ℓ κ).pr fun k => 4 * hammingNorm k ≤ κ) ≤ 1 / n ^ c := by
  have grows : Tendsto (Nat.log 2) atTop atTop := by growth
  have room : ∀ᶠ n : ℕ in atTop, 2 * ((Nat.log 2 n + 1) ^ 2) ^ 2 ≤ n - 1 := by growth
  have tail : ∀ᶠ ν : ℕ in atTop, (1 / 2 ^ ν ^ 2 + (ν + 1) ^ 2 * exp (-ν ^ 2 / 8)) * (2 ^ (ν + 1)) ^ c ≤ 1 := by growth
  filter_upwards [room, grows.eventually tail, eventually_ge_atTop 2] with n room tail two ℓ κ long logSquared
  obtain ⟨κ_ge, κ_le⟩ := logSquared.bounds
  calc _ ≤ (1 / 2) ^ κ + κ * exp (-κ / 8) := sparseVector_seldom_light (by omega) (le_trans (by gcongr) (room.trans long))
    _ ≤ 1 / 2 ^ Nat.log 2 n ^ 2 + (Nat.log 2 n + 1) ^ 2 * exp (-Nat.log 2 n ^ 2 / 8) := by
        refine add_le_add ((pow_le_pow_of_le_one (by norm_num) (by norm_num) κ_ge).trans_eq (one_div_pow _ _)) ?_
        gcongr <;> assumption_mod_cast
    _ ≤ 1 / (2 ^ (Nat.log 2 n + 1)) ^ c := (le_div_iff₀ (by positivity)).2 tail
    _ ≤ 1 / n ^ c := by gcongr; exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le

/-- **Steps 2 and 3 of Lemma 13.3.** For a uniform key of any weight `w` between `κ / 4` and `κ`, the pair `(A, A k)` looks
uniform. There is room for `w` blocks of `√n` columns, and that many blocks hide their sum. -/
theorem heavy_keys_look_uniform (d c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ ℓ κ w, n - 1 ≤ ℓ → ℓ ≤ n → IsLogSquared κ n → κ < 4 * w → w ≤ κ →
    LookAlike .andOr (n ^ c) d (1 / n ^ c) ((fixedWeight ℓ w).bind (withProduct n)) (unif _) := by
  have grows : Tendsto Nat.sqrt atTop atTop := by growth
  have room : ∀ᶠ n : ℕ in atTop, (Nat.log 2 n + 1) ^ 2 * n.sqrt ≤ n - 1 := by growth
  have size : ∀ᶠ n : ℕ in atTop, n * n + n + n ^ c ≤ n.sqrt ^ (2 * c + 6) := by growth
  filter_upwards [grows.eventually (planted_sum_negligible d (2 * c + 6)), room, size, eventually_gt_atTop 0]
    with n hides room size pos ℓ κ w long short logSquared heavy sparse
  obtain ⟨κ_ge, κ_le⟩ := logSquared.bounds
  have : NeZero w := ⟨by omega⟩
  have : NeZero n.sqrt := ⟨(Nat.sqrt_pos.2 pos).ne'⟩
  have enough : Nat.log 2 n.sqrt ≤ κ := (Nat.log_mono_right n.sqrt_le_self).trans ((Nat.le_self_pow two_ne_zero _).trans κ_ge)
  have hides := hides (Fin w) (Fin n.sqrt) (Str n) (by rw [Fintype.card_fin]; omega) (Fintype.card_fin _)
  refine (fixed_weight_keys_look_uniform hides ?_ ?_).mono (le_add_self.trans size) le_rfl ?_
  · exact le_trans (by simpa using Nat.mul_le_mul_left n short) (le_self_add.trans size)
  · exact (Nat.mul_le_mul_right _ (sparse.trans κ_le)).trans (room.trans long)
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_add_self.trans size)

/-- **Lemma 13.3.** The pair `(A, A k)` looks uniform, for a matrix with `n` rows and `n - 1` or `n` columns. -/
theorem sparse_product_looks_uniform (d c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ ℓ κ, n - 1 ≤ ℓ → ℓ ≤ n → IsLogSquared κ n →
    LookAlike .andOr (n ^ c) d (1 / n ^ c) (sparseProduct n ℓ κ) (unif _) := by
  have total : ∀ᶠ n : ℕ in atTop, (1 / n ^ (c + 1) + 1 / n ^ (c + 1) : ℝ) ≤ 1 / n ^ c := by growth
  filter_upwards [light_keys_negligible (c + 1), heavy_keys_look_uniform d (c + 1), total, eventually_gt_atTop 0]
    with n light heavy total pos ℓ κ long short logSquared
  -- Draw the weight of the key first.
  have weight_first :=
    calc sparseProduct n ℓ κ = (sparseVector ℓ κ).bind (withProduct n) := Law.bind_comm ..
      _ = (sparseVector ℓ κ).bind fun k => (fixedWeight ℓ (hammingNorm k)).bind (withProduct n) := by
          rw [← Law.bind_bind, ← sparseVector_eq_bind]
  have unless_light := LookAlike.bind_of_bad (sparseVector ℓ κ) (fun k => 4 * hammingNorm k ≤ κ) (by positivity)
    fun k mem many => heavy ℓ κ (hammingNorm k) long short logSquared (not_le.1 many) (hammingNorm_le_of_mem_sparseVector mem)
  rw [weight_first]
  exact unless_light.mono (Nat.pow_le_pow_right pos c.le_succ) le_rfl (by linarith [light ℓ κ long logSquared])

/-- **Corollary 13.2.** -/
theorem sparse_key_assumption : Statements.SparseKeyAssumption := fun d c =>
  (sparse_product_looks_uniform d c).mono fun n h κ => h n κ (n.sub_le 1) le_rfl

end ConstantDepthEncryption
