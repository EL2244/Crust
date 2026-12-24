import RealLDC.Codes.Decoders
import RealLDC.Hypergraph
import Shared.LinearAlgebra.GrowthTactic

/-!
# The bound on the length (Section 4.2)

The matchings of a code form a hypergraph with `D = 1` and `μ = 0`. Theorem 4.1 says that its walks must be long, and they
are long only if it has many vertices.
-/

noncomputable section

namespace RealLDC

open Finset Filter Real

variable {𝔽 V : Type} [RCLike 𝔽] {k q : ℕ} {a : V → Fin k → 𝔽} {M : Fin k → Finset (Finset V)}

/-- The hypergraph of a code. Each set in the matching for `j` is an edge, with target `e_j`. -/
def codeHypergraph (disjoint : ∀ j, (M j : Set (Finset V)).Pairwise Disjoint)
    (good : ∀ j, ∀ σ ∈ M j, #σ ≤ q ∧ Decodes a σ j) : TargetHypergraph 𝔽 V (Σ j, M j) k q 1 0 where
  vertices σ := σ.2
  space v := 𝔽 ∙ WithLp.toLp 2 (a v)
  target σ := EuclideanSpace.single σ.1 1
  card_vertices_le σ := (good _ _ σ.2.2).1
  finrank_space_le v := (finrank_span_le_card {WithLp.toLp 2 (a v)}).trans (by simp)
  norm_target σ := by simp
  target_mem σ := by
    refine Submodule.span_le.2 ?_
      (Submodule.apply_mem_span_image_of_mem_span (WithLp.linearEquiv 2 𝔽 _).symm.toLinearMap (good _ _ σ.2.2).2)
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem hv (Submodule.mem_span_singleton_self _))
  norm_inner_le := by
    rintro ⟨i, σ, hσ⟩ ⟨j, τ, hτ⟩ v ne vσ vτ
    have : i ≠ j := by
      rintro rfl
      exact disjoint_left.1 (disjoint i hσ hτ (by rintro rfl; exact ne rfl)) vσ vτ
    exact norm_le_zero_iff.2 (EuclideanSpace.orthonormal_single.inner_eq_zero this)

theorem le_card_of_decodes [Fintype V] (h : ∀ j, ∃ σ, Decodes a σ j) : k ≤ Fintype.card V := by
  have top : Submodule.span 𝔽 (Set.range a) = ⊤ := (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun 𝔽 _)).2 fun j => by
    simpa using Submodule.span_mono (Set.image_subset_range _ _) (h j).choose_spec
  simpa using finrank_le_of_span_eq_top top

theorem card_matching_le [Fintype V] {M : Finset (Finset V)} (disjoint : (M : Set (Finset V)).Pairwise Disjoint)
    (nonempty : ∀ σ ∈ M, σ.Nonempty) : #M ≤ Fintype.card V := by
  classical
  exact (card_le_card_biUnion (f := id) disjoint nonempty).trans (card_le_univ _)

/-- The walk has length `O(x log x / L)`, where `x = log n`, `y = log N` and `L = log Δ`. -/
private theorem walk_length_le {c x y L κ : ℝ} (hc : 1 ≤ c) (hL : 2 ≤ L) (Lx : L ≤ x) (Ly : L ≤ y) (yx : y ≤ 2 * x)
    (hκ : κ = 1 / c * (L / y)) :
    2 * ⌈10 / κ * logb 2 (y / κ)⌉₊ + 1 ≤ (80 * c * (c + 1) + 3) * (x * logb 2 x / L) := by
  obtain ⟨c0, L0, x0, y0⟩ : 0 < c ∧ 0 < L ∧ 0 < x ∧ 0 < y := ⟨by linarith, by linarith, by linarith, by linarith⟩
  have logx := one_le_logb one_lt_two (hL.trans Lx)
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have inv : κ⁻¹ ≤ c * (2 * x / L) := by
    rw [hκ, mul_inv, one_div, inv_inv, inv_div]; gcongr
  have inside : y / κ ≤ 2 * c * x ^ 2 :=
    calc y * κ⁻¹ ≤ 2 * x * (c * (2 * x / 2)) := mul_le_mul yx (inv.trans (by gcongr)) (by positivity) (by positivity)
      _ = _ := by ring
  have log : logb 2 (y / κ) ≤ 2 * (c + 1) * logb 2 x := by
    refine (logb_two_le_logb_two (by positivity) inside).trans ?_
    rw [logb_mul (by positivity) (by positivity), logb_pow, Nat.cast_two]
    linarith [logb_two_le_self (show 0 ≤ 2 * c by positivity), le_mul_of_one_le_right c0.le logx]
  have logx0 : 0 < logb 2 x := by linarith
  have real : 10 / κ * logb 2 (y / κ) ≤ 40 * c * (c + 1) * (x * logb 2 x / L) :=
    calc _ ≤ 10 * κ⁻¹ * (2 * (c + 1) * logb 2 x) := mul_le_mul_of_nonneg_left log (by positivity)
      _ ≤ 10 * (c * (2 * x / L)) * (2 * (c + 1) * logb 2 x) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have one : 1 ≤ x * logb 2 x / L := (one_le_div L0).2 (Lx.trans (le_mul_of_one_le_right x0.le logx))
  linarith [(Nat.cast_le (α := ℝ).2 (Nat.ceil_mono real)).trans (Nat.ceil_lt_add_one (by positivity)).le]

/-- Solve the conclusion of Theorem 4.1 for the degree. -/
private theorem rpow_logb_le {b Δ : ℝ} {m p : ℕ} (hb : 2 ≤ b) (hΔ : 1 ≤ Δ) (hp : p ≠ 0) (h : 1 / b ^ m ^ p ≤ 1 / √Δ) :
    logb 2 Δ ^ (p⁻¹ : ℝ) ≤ 2 * logb 2 b * m := by
  have root : 0 < √Δ := sqrt_pos.2 (by linarith)
  have logb1 := one_le_logb one_lt_two hb
  have le := logb_two_le_logb_two root (le_of_one_div_le_one_div (pow_pos (by linarith) _) h)
  rw [logb_sqrt (by linarith), logb_pow, Nat.cast_pow] at le
  refine le_of_pow_le_pow_left₀ hp (mul_nonneg (by linarith) m.cast_nonneg) ?_
  rw [rpow_inv_natCast_pow (logb_nonneg one_lt_two hΔ) hp, mul_pow]
  linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ (show 1 ≤ 2 * logb 2 b by linarith) hp) (pow_nonneg m.cast_nonneg p)]

theorem cast_sub_one_pos (hq : 2 ≤ q) : (0 : ℝ) < q - 1 := sub_pos.2 (Nat.one_lt_cast.2 hq)

theorem div_sub_one_eq (hq : 2 ≤ q) : (q / (q - 1) : ℝ) = 1 / (q - 1) + 1 := by
  rw [div_add_one (cast_sub_one_pos hq).ne', add_sub_cancel]

/-- **Proposition 4.4.** -/
theorem matchings_bound : MatchingsBound := by
  intro q hq
  have q0 : 0 < q := by omega
  obtain ⟨c, hc, c1⟩ : ∃ c : ℝ, c = 40 * q * 2 ^ q ∧ 1 ≤ c :=
    ⟨_, rfl, by exact_mod_cast (show 0 < 40 * q * 2 ^ q by positivity)⟩
  have hb : (2 : ℝ) ≤ 64 * q * 4 ^ q := by
    exact_mod_cast le_trans (by omega) (Nat.le_mul_of_pos_right (64 * q) (show 0 < 4 ^ q by positivity))
  have logb0 : 0 < logb 2 (64 * q * 4 ^ q) := logb_pos one_lt_two (by linarith)
  have c0 : 0 < c := by linarith
  refine ⟨2 * logb 2 (64 * q * 4 ^ q) * (80 * c * (c + 1) + 3), by positivity, fun 𝔽 _ V _ _ k γ a h hΔ => ?_⟩
  choose M large disjoint good using h
  -- With `Δ = γ k`, the hypergraph has between `Δ n` and `n²` edges.
  have n1 : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.2 Fintype.card_pos
  have n0 : (0 : ℝ) < Fintype.card V := by linarith
  have Δ0 : 0 < γ * k := by linarith
  have edges : (Fintype.card (Σ j, M j) : ℝ) = ∑ j, (#(M j) : ℝ) := by simp
  have kn : k ≤ Fintype.card V := le_card_of_decodes fun j => by
    obtain ⟨σ, hσ⟩ := card_pos.1 (Nat.cast_pos.1 ((mul_pos (pos_of_mul_pos_left Δ0 k.cast_nonneg) n0).trans_le (large j)))
    exact ⟨σ, (good j σ hσ).2⟩
  have lower : γ * k * Fintype.card V ≤ Fintype.card (Σ j, M j) := by
    rw [edges]; exact le_trans (le_of_eq (by simp; ring)) (sum_le_sum fun j _ => large j)
  have upper : (Fintype.card (Σ j, M j) : ℝ) ≤ Fintype.card V * Fintype.card V := by
    rw [edges]
    refine (sum_le_sum fun j _ => Nat.cast_le.2 (card_matching_le (disjoint j) fun σ hσ => (good j σ hσ).2.nonempty)).trans ?_
    simpa using mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 kn) n0.le
  have ΔN := (le_mul_of_one_le_right Δ0.le n1).trans lower
  -- By Theorem 4.1, the walk is long.
  have bound := hypergraph_bound 𝔽 V _ k q 1 0 (γ * k) (codeHypergraph disjoint good) hq le_rfl le_rfl (hΔ.trans ΔN)
    (by linarith) ((le_div_iff₀ n0).2 lower)
  rw [zero_add, Nat.cast_one, mul_one, ← hc] at bound
  have long := rpow_logb_le hb (by linarith) (by omega) bound
  -- In a short code, the walk is short.
  have short := walk_length_le c1 (two_le_logb hΔ)
    (logb_two_le_logb_two Δ0 (le_of_mul_le_mul_right (lower.trans upper) n0)) (logb_two_le_logb_two Δ0 ΔN)
    (by rw [two_mul, ← logb_mul n0.ne' n0.ne']; exact logb_two_le_logb_two (Δ0.trans_le ΔN) upper) rfl
  have L0 : 0 < logb 2 (γ * k) := logb_pos one_lt_two (by linarith)
  push_cast [Nat.cast_sub q0] at long
  rw [div_sub_one_eq hq, rpow_add L0, rpow_one, ← le_div_iff₀ L0, one_div, mul_div_assoc, mul_assoc]
  exact long.trans (mul_le_mul_of_nonneg_left short (by positivity))

/-- **Theorem 1.2.** -/
theorem length_bound : LengthBound := by
  intro q hq
  obtain ⟨c, c0, bound⟩ := matchings_bound q hq
  refine ⟨(2 * c + 1)⁻¹, by positivity, fun 𝔽 _ k n ρ C h large => ?_⟩
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ρk : 0 < ρ * k := by linarith
  have ρ0 := pos_of_mul_pos_left ρk k.cast_nonneg
  have : Nonempty (Fin n) := ⟨⟨0, h.length_pos ρ0.le (Nat.cast_pos.1 (pos_of_mul_pos_right ρk ρ0.le))⟩⟩
  have hΔ : 4 ≤ ρ * k / q := (le_div_iff₀ (by linarith)).2 large
  have key := bound 𝔽 (Fin n) k (ρ / q) _ (decoder_gives_matchings 𝔽 k n q ρ C h) (by rwa [div_mul_eq_mul_div])
  rw [div_mul_eq_mul_div, Fintype.card_fin] at key
  have hL := two_le_logb hΔ
  have hx := logb_two_natCast_nonneg n
  generalize logb 2 (ρ * k / q) = L at key hL
  generalize logb 2 n = x at key hx
  have logL := one_le_logb one_lt_two hL
  rw [div_le_iff₀ (by linarith), inv_mul_le_iff₀ (by positivity)]
  have xL := le_mul_of_one_le_right hx logL
  -- Either `log n` is at least `L²`, or `log log n` is at most `2 log L`.
  rcases le_or_gt (L ^ 2) x with huge | small
  · have : L ^ (q / (q - 1) : ℝ) ≤ L ^ 2 := by
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_le (by linarith) ((div_le_iff₀ (by linarith)).2 (by linarith))
    linarith [mul_nonneg c0.le (hx.trans xL)]
  · have : x * logb 2 x ≤ x * logb 2 (L ^ 2) := by
      rcases hx.eq_or_lt with rfl | pos
      exacts [by simp, mul_le_mul_of_nonneg_left (logb_two_le_logb_two pos small.le) hx]
    rw [logb_pow, Nat.cast_two] at this
    linarith [mul_le_mul_of_nonneg_left this c0.le]

/-- **Equation (1.1).** -/
theorem exponent_bound : ExponentBound := by
  intro q ρ hq ρ0
  obtain ⟨c, c0, bound⟩ := length_bound q hq
  have q0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have p0 := one_div_pos.2 (cast_sub_one_pos hq)
  rw [div_sub_one_eq hq] at bound
  generalize (1 / (q - 1) : ℝ) = p at p0 bound
  generalize (q : ℝ) = r at q0 bound
  -- For large `k`, the logarithms of `k` and of `ρ k / q` agree up to a factor of two.
  have large : ∀ᶠ k : ℕ in atTop, 4 * r ≤ ρ * k ∧ logb 2 k / 2 ≤ logb 2 (ρ * k / r) ∧
      logb 2 (logb 2 (ρ * k / r)) ≤ 2 * logb 2 (logb 2 k) := by growth
  refine ⟨c / (4 * 2 ^ p), by positivity, ?_⟩
  filter_upwards [large, eventually_gt_atTop 0] with k ⟨large, log, loglog⟩ k0 𝔽 _ n C h
  have k0' : (0 : ℝ) < k := Nat.cast_pos.2 k0
  have hL := two_le_logb ((le_div_iff₀ q0).2 large)
  have L0 := two_pos.trans_le hL
  rw [← logb_le_logb one_lt_two (by positivity) (Nat.cast_pos.2 (h.length_pos ρ0.le k0)), logb_rpow_eq_mul_logb_of_pos k0']
  calc _ = c * (logb 2 k / 2) ^ (p + 1) / (2 * logb 2 (logb 2 k)) := by
        rw [rpow_add' (by positivity) (by positivity), rpow_one, div_rpow (by positivity) zero_le_two]
        ring
    _ ≤ c * logb 2 (ρ * k / r) ^ (p + 1) / logb 2 (logb 2 (ρ * k / r)) := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) log (by positivity)) c0.le)
        (logb_pos one_lt_two (by linarith)) loglog
    _ ≤ _ := bound 𝔽 k n ρ C h large

/-- **Linear locally decodable codes over the reals have superpolynomial length.** -/
theorem superpolynomial_length : SuperpolynomialLength := by
  intro q t ρ ρ0
  obtain ⟨c, c0, bound⟩ := exponent_bound (q + 2) ρ (by omega) ρ0
  have p0 := one_div_pos.2 (cast_sub_one_pos (q := q + 2) (by omega))
  generalize (1 / ((q + 2 : ℕ) - 1) : ℝ) = p at p0 bound
  have grows : ∀ᶠ k : ℕ in atTop, t < c * logb 2 k ^ p / logb 2 (logb 2 k) := by growth
  filter_upwards [bound, grows, eventually_gt_atTop 1] with k bound grows k1 𝔽 _ n C h
  exact_mod_cast (rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.2 k1) grows).trans_le (bound 𝔽 n C (h.mono (by omega) le_rfl))

end RealLDC
