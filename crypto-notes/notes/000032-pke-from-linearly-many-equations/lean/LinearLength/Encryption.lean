import LinearLength.Blocks
import LinearLength.Lists
import LinearLength.Scheme.Algorithms
import LinearLength.Scheme.Amplification
import LinearLength.Scheme.Decryption
import LinearLength.Scheme.Security

/-!
# Encryption from linearly many noisy equations (Section 4.3)

On hypergraphs with enough multipliers, Construction 4.2 decrypts correctly, and it is weakly secure if 3LIN is hard on
the two lists of triples. The hypergraphs `H (q, 15, m)` have such multipliers and can be computed in polynomial time,
so the XOR lemma gives Theorem 1.3. Their lists expand, which gives Corollary 1.4.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Filter Real

/-! ## The weak scheme -/

section
variable {K : Type} [Field K] [Finite K] [Bits K] {κ : Law K} {η : ℝ} {H : ℕ → Triples}

theorem Hard.comp (hard : Hard H κ η) {m : ℕ → ℕ} (grow : Tendsto m atTop atTop) : Hard (fun k => H (m k)) κ η :=
  fun c => grow.eventually (hard c)

/-- A hard problem leaves room for an attacker of size `k ^ c` and a reduction of linear size. -/
theorem Hard.eventually_looksRandom (hard : Hard H κ η) {M : ℕ → ℕ} (long : ∀ k, k ≤ M k) (longer : ∀ k, M k ≤ (H k).M)
    (c d : ℕ) : ∀ᶠ k in atTop, LooksRandom (H k) κ η (k ^ c + d * M k) (1 / 4) := by
  have room : ∀ᶠ M : ℕ in atTop, M ^ c + d * M ≤ M ^ (c + 2) := by growth
  filter_upwards [hard (c + 2), (tendsto_atTop_mono long tendsto_id).eventually room] with k random room
  refine Indist.mono random ?_ le_rfl
  linarith [Nat.pow_le_pow_left (long k) c, Nat.pow_le_pow_left (longer k) (c + 2)]

end

/-- Proposition 4.3 for a family of hypergraphs, with at least `k` blocks at the security parameter `k`. -/
theorem isWeaklySecure_scheme {F : Type} [Field F] [Fintype F] [CharP F 2] {H : ℕ → Hypergraph 15}
    {T : ∀ k, LinearCode F (H k).Edge} {η γ : ℝ} {D n : ℕ} (nonneg : 0 ≤ η) (below : η < 1) (pos : 0 < γ)
    (long : ∀ k, k ≤ (H k).M) (partite : ∀ k, (H k).IsPartite) (degree : ∀ k, (H k).DegreeAtMost D)
    (multipliers : ∀ k, (H k).HasMultipliers (T k) γ (ψ η / 2)) (bits : 8 * logb 2 (Fintype.card F) / (γ * ψ η) ≤ n)
    (key : Hard (fun k => Hkey (H k)) (nonzero (GF n)) η) (ciphertext : Hard (fun k => Hct (H k)) (nonzero (GF n)) η) :
    IsWeaklySecure fun k => scheme (GF n) η (H k) (T k) where
  correct c := by
    obtain ⟨a, rate, decrypts⟩ := decryption_works η D nonneg below
    filter_upwards [show ∀ᶠ k : ℕ in atTop, exp (-(a * k)) ≤ 1 / (k ^ c : ℕ) by growth] with k negligible
    refine (decrypts F _ _ γ pos (partite k) (degree k) (multipliers k) n bits).mono (le_trans ?_ negligible)
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (long k)) rate.le))
  hides c := by
    obtain ⟨d, reduction⟩ := weak_security n
    filter_upwards [key.eventually_looksRandom long (fun k => by rw [M_Hkey]; omega) c d,
      ciphertext.eventually_looksRandom long (fun k => by rw [M_Hct]; omega) c d] with k key ciphertext
    exact (reduction F (H k) (T k) η _ _ key ciphertext).mono le_rfl (by norm_num)

/-! ## The theorem and its corollary -/

/-- The logarithm of the security parameter, rounded up a little. -/
theorem exists_logarithm : ∃ m : ℕ → ℕ,
    Tendsto m atTop atTop ∧ (∀ k, 2 ≤ m k) ∧ (∀ k, k ≤ 2 ^ m k) ∧ PTime enc m ∧ PBound enc fun k => 2 ^ m k := by
  have above (k : ℕ) : k ≤ 2 ^ (Nat.log 2 k + 2) := (Nat.lt_pow_of_log_lt one_lt_two (by omega)).le
  have below (k : ℕ) : 2 ^ (Nat.log 2 k + 2) ≤ 4 * k + 4 := by rw [pow_add]; linarith [Nat.pow_log_le_add_one 2 k]
  refine ⟨_, tendsto_atTop_atTop.2 fun b => ?_, fun _ => Nat.le_add_left .., above, by ptime, .of_le (by ptime) below⟩
  exact ⟨2 ^ b, fun k far => (Nat.pow_le_pow_iff_right one_lt_two).1 (far.trans (above k))⟩

/-- **Theorem 1.3.** -/
theorem encryption_from_assumption : EncryptionFromAssumption := by
  rintro η zero_le lt_one ⟨θ, n, large, hard⟩
  obtain ⟨nonneg, below⟩ : (0 : ℝ) ≤ η ∧ (η : ℝ) < 1 := by exact_mod_cast And.intro zero_le lt_one
  -- Let `m` be the logarithm of the security parameter, so that `M` is polynomially related to it.
  obtain ⟨m, grow, two, long, computable, short⟩ := exists_logarithm
  let T (k : ℕ) := Blocks.multipliers θ (2 ^ logh η) (m k)
  have weak : IsWeaklySecure fun k => scheme (GF n) η (blocks θ (m k)) (T k) :=
    isWeaklySecure_scheme nonneg below (by positivity)
      (long := fun k => (long k).trans (Blocks.two_pow_le_M θ (two k)))
      (partite := fun _ => Blocks.isPartite)
      (degree := fun _ => Blocks.degreeAtMost)
      (multipliers := fun k => θ.hasMultipliers nonneg below (m k))
      (bits := enough_bits θ large)
      (key := (hard _ Hkey_mem_schemeLists).comp grow)
      (ciphertext := (hard _ Hct_mem_schemeLists).comp grow)
  have computed : Computed enc (fun k => blocks θ (m k)) T := Blocks.computed θ _ _ computable short
  exact weak.encryptionExists (computed.feasible n zero_le lt_one.le)

/-- The lists are `(D, N ^ δ)`-expanders, and neither `D` nor `δ` depends on `n`. -/
theorem HardOnExpanders.assumption {η : ℝ} (hard : HardOnExpanders η fun δ N => N ^ δ) (θ : Directions η) :
    Assumption η := by
  obtain ⟨δ, pos, expand⟩ := lists_expand η θ
  obtain ⟨n, large, hard⟩ := ((eventually_ge_atTop (n₀ η)).and (hard (3 * 2 ^ logq η) δ pos)).exists
  exact ⟨θ, n, large, fun H mem => hard H (expand H mem)⟩

/-- **Corollary 1.4.** -/
theorem encryption_from_expanders : EncryptionFromExpanders := fun η nonneg below hard =>
  let ⟨θ⟩ := Directions.nonempty (η := η) (by exact_mod_cast nonneg) (by exact_mod_cast below)
  encryption_from_assumption η nonneg below (hard.assumption θ)

end LinearLength
