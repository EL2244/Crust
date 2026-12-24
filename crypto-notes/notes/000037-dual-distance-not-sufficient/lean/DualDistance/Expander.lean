import DualDistance.Expander.Graph
import DualDistance.Expander.Partner
import DualDistance.Expander.Wiring
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# The partly random system

Proposition 6.4 and Theorem 1.2. Two demands meet here. The rank test needs `κ = Ω(r²)` equations for each variable,
because the multipliers span that many dimensions on a star. The random draw expands as long as `κ` is well below
`r ^ (9/4)`, because a walk of two steps returns to a small set with probability `O(r⁻³)`. For large `r` there is room
for both.
-/

noncomputable section
namespace DualDistance
open Finset Real Shared

/-- Any multiple `κ` of `r²` satisfies (6.2) once `r` is large. -/
theorem eventually_room (K k : ℕ) (hK : 0 < K) (hk : 0 < k) :
    ∃ r₀, ∀ r : ℕ, r₀ ≤ r → (K * r ^ 2 : ℕ) * k ^ 2 * exp (4 * k) * (5 / r ^ 3 : ℝ) ^ (3 / 4 : ℝ) ≤ 1 := by
  push_cast
  exact Filter.eventually_atTop.1 (by growth)

/-- The graphs of Proposition 6.1 come in sizes that leave only polynomial gaps. -/
theorem exists_siteGraph_family (F : Type) {r : ℕ} [Field F] [Fintype F] [SquareField F r] (hr : 16 ≤ r) :
    ∃ (Γ : ℕ → SiteGraph (r ^ 4)) (𝓜 : ∀ n, LinearCode F (Γ n).Site),
      (∀ n, 2 * n ≤ (Γ n).size) ∧ (PolyBounded fun n => (Γ n).size) ∧ ∀ n, (Γ n).HasMultipliers r (𝓜 n) := by
  choose Γ 𝓜 lower upper good using fun n => exists_siteGraph F hr (m := 2 * (Nat.log 2 n + 2)) (by omega)
  refine ⟨Γ, 𝓜, fun n => le_trans ?_ (lower n), ?_, good⟩
  · rw [Nat.mul_div_cancel_left _ two_pos, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self one_lt_two n).le
  refine PolyBounded.mono (g := fun n => ((n + 1) * 4) ^ (8 * r ^ 4)) (by fun_prop) fun n => (upper n).trans ?_
  calc (r ^ 4) ^ (4 * (2 * (Nat.log 2 n + 2))) ≤ (2 ^ r ^ 4) ^ (4 * (2 * (Nat.log 2 n + 2))) :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = (2 ^ (Nat.log 2 n + 2)) ^ (8 * r ^ 4) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ ((n + 1) * 4) ^ (8 * r ^ 4) :=
        Nat.pow_le_pow_left (pow_add 2 _ 2 ▸ Nat.mul_le_mul_right 4 (Nat.pow_log_le_add_one 2 n)) _

namespace SiteGraph.Wiring
variable {Q k κ ℓ : ℕ} {ε α : ℝ} {Γ : ℕ → SiteGraph Q} (W : ∀ n, (Γ n).Wiring k κ ℓ ε)

theorem sparse (hk : 0 < k) (hℓ : 0 < ℓ) (hκ : 2 * k ≤ κ) (grows : ∀ n, 2 * n ≤ (Γ n).size)
    (polyBounded : PolyBounded fun n => (Γ n).size) : Sparse (fun n => (W n).toSystem) k where
  arity n := (W n).arity
  linear_size := ⟨κ, fun n => by
    rw [(W n).N_eq]
    exact ⟨by linarith [(W n).le_M, Nat.mul_le_mul_right (ℓ * (Γ n).size) hκ],
      by linarith [(W n).M_le, Nat.mul_le_mul_right (κ * ℓ * (Γ n).size) (Nat.one_le_of_lt hk)]⟩⟩
  bounded_stars := ⟨_, fun n => (W n).card_star_le⟩
  grows n := by
    linarith [grows n, (W n).le_M, Nat.le_mul_of_pos_left (Γ n).size (Nat.mul_pos (by omega : 0 < κ) hℓ)]
  polyBounded := PolyBounded.mono (g := fun n => κ * ℓ * (Γ n).size) (by fun_prop) fun n => (W n).M_le

theorem linearlyExpanding (hQ : 0 < Q) (hk : 0 < k) (hℓ : 0 < ℓ) (hε : 0 ≤ ε) (hα : α * (1 + ε) ≤ k - 1) :
    LinearlyExpanding (fun n => (W n).toSystem) α := by
  refine ⟨1 / (k ^ 2 * ℓ * Q), by positivity, fun n => ?_⟩
  convert (W n).expanding hε hα using 1
  rw [(W n).N_eq]
  push_cast
  field_simp

end SiteGraph.Wiring

/-- **Proposition 6.4.** -/
theorem expanders_with_multipliers : ExpandersWithMultipliers := by
  intro k α ρ hk hα hρ
  have k_pos : 0 < k := by omega
  -- The excess that the expansion factor allows.
  obtain ⟨ε, ε_pos, ε_le, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α * (1 + ε) ≤ k - 1 := by
    obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 hα) k
    have min_pos := lt_min pos one_pos
    exact ⟨min ε 1, min_pos, min_le_right _ _, by
      linarith [mul_le_mul (by linarith : α ≤ k) (min_le_left ε 1) min_pos.le k.cast_nonneg]⟩
  -- The number `κ = K r²` of equations for each variable, and a field that is large enough for it.
  obtain ⟨K, hK⟩ := exists_nat_ge (max (2 * k) (512 * k / ρ) : ℝ)
  rw [max_le_iff, div_le_iff₀ hρ] at hK
  have K_large : 2 * k ≤ K := by exact_mod_cast hK.1
  have K_pos : 0 < K := by omega
  obtain ⟨r₀, room⟩ := eventually_room K k K_pos k_pos
  obtain ⟨r, hr, F, _, _, _⟩ := exists_squareField (max r₀ 16)
  have r_pos : 0 < r := by omega
  have : NeZero (r ^ 4) := ⟨by positivity⟩
  -- The graphs of Proposition 6.1, and the systems that Lemma 6.3 draws on them.
  obtain ⟨Γ, 𝓜, grows, polyBounded, good⟩ := exists_siteGraph_family F (le_of_max_le_right hr)
  obtain ⟨ℓ, hℓ⟩ := exists_nat_ge ((2 * k ^ 2 * (r ^ 4 : ℕ) ^ 4 : ℝ) ^ (4 / ε))
  have ℓ_pos : 0 < ℓ := Nat.cast_pos.1 (hℓ.trans_lt' (by positivity))
  have W (n) : (Γ n).Wiring k (K * r ^ 2) ℓ ε := Classical.choice <|
    (good n).contracts.nonempty_wiring (by positivity) hk ε_pos ε_le (by positivity) (room r (le_of_max_le_left hr)) hℓ
  have many_equations (n) : ((W n).N * (256 * r ^ 2) : ℕ) ≤ ρ * (W n).M := by
    have le_M := (Nat.cast_le (α := ℝ)).2 (W n).le_M
    rw [(W n).N_eq]
    push_cast at le_M ⊢
    linear_combination ρ / 2 * le_M + r ^ 2 * ℓ * (Γ n).size / 2 * hK.2
  refine ⟨F, ‹_›, ‹_›, inferInstance, fun n => (W n).toSystem, fun n => (𝓜 n).restrict (W n).site,
    SiteGraph.Wiring.sparse W k_pos ℓ_pos (K_large.trans (Nat.le_mul_of_pos_right K (by positivity))) grows polyBounded,
    SiteGraph.Wiring.linearlyExpanding W (NeZero.pos _) k_pos ℓ_pos ε_pos.le hε,
    fun n => le_trans ?_ (many_equations n), fun n => le_trans ?_ (many_equations n),
    1 / (K * r ^ 2 * ℓ * (r ^ 4) ^ 4), by positivity, fun n T => ?_⟩
  · exact Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (by positivity))
  · rw [← Nat.cast_sum, Nat.cast_le]
    exact (sum_le_sum fun x _ => (W n).dimOn_star_le (good n) x).trans (by simp)
  · have spread := (Nat.cast_le (α := ℝ)).2 ((W n).card_le_dimOn (good n) T)
    push_cast at spread
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linear_combination spread

/-- **Theorem 1.2.** The multipliers of Proposition 6.4 and their partner are a rank test with threshold `γ / 5`. -/
theorem easy_on_expanders : EasyOnExpanders := by
  intro k C α hk hα
  obtain ⟨F, _, _, _, S, B, sparse, expanding, many_equations, few_conditions, γ, hγ, spread⟩ :=
    expanders_with_multipliers k α (1 / (C + 2)) hk hα (by positivity)
  have test (n) := (S n).isRankTest_partner (B n)
  have rare (n) := System.pr_syndromeRank_partner_le hγ.le ((few_conditions n).trans (by gcongr; simp)) (spread n)
  have easy : EasyByRank S (γ / 5) := (separates_of_isRankTest test (by positivity) rare).easyByRank test
  refine ⟨S, sparse, expanding, fun n => ?_, γ / 5, by positivity, easy.easy, easy⟩
  have := many_equations n
  rw [one_div, le_inv_mul_iff₀ (by positivity)] at this
  exact le_trans (Nat.mul_le_mul_right _ (C.le_add_right 2)) (by exact_mod_cast this)

end DualDistance
