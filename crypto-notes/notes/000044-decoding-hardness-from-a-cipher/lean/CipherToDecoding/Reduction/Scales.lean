import CipherToDecoding.Cipher.Family
import CipherToDecoding.Reduction.Setting
import Shared.Probability.Part

/-!
# Choosing a block length for each scale

If the cipher is pseudorandom at the cost `2 ^ n ^ α`, then (Pairs) holds at every block length with `n ^ α = ω(s)`.
-/

namespace CipherToDecoding
open Complexity Cryptography Filter Shared

/-- Fewer pairs, indexed by any set. -/
theorem Cipher.PairsLookUniform.restrict {E : Cipher} {μ : Law E.Instance} {q B : ℕ} (h : E.PairsLookUniform μ q B)
    {I : Type} [Fintype I] (le : Fintype.card I ≤ q) :
    (μ.bind fun ω => law fun P : I → Block E.n => ((E.entries ω.2, P), fun i => E.encrypt ω (P i))) ≈[B, 1 / B]
      (μ.bind fun ω => law fun P : I → Block E.n => (E.entries ω.2, P)).prod (unif (I → Block E.n)) := by
  obtain ⟨e⟩ : Nonempty (I ↪ Fin q) := Function.Embedding.nonempty_of_card_le (by simpa using le)
  have fewer := Indist.map_proj h (f := fun v : E.View q => ((v.1, fun i => (v.2 (e i)).1), fun i => (v.2 (e i)).2))
    (by fun_prop)
  refine (congrArg₂ (Indist B (1 / B)) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp fewer
  all_goals
    simp only [Law.ex_map, Law.ex_bind, Law.ex_prod, Cipher.knownPairs, examples, ex_law]
    refine Law.ex_congr _ fun ω => ?_
  · exact ex_unif_comp (law_restrict (Ω := Block E.n) e.injective) fun P =>
      φ ((E.entries ω.2, P), fun i => E.encrypt ω (P i))
  · rw [← ex_unif_pair fun p : (I → Block E.n) × (I → Block E.n) => φ ((E.entries ω.2, p.1), p.2),
      ← ex_unif_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => Block E.n) fun _ => Block E.n)]
    exact ex_unif_comp (law_restrict (Ω := Block E.n × Block E.n) e.injective)
      fun p => φ ((E.entries ω.2, fun i => (p i).1), fun i => (p i).2)

/-- (Pairs) at a block length of the order `s ^ a`, for any `a > 1 / α`. -/
theorem Family.secure {y α a : ℝ} (E : Family y) (h : E.PseudorandomOnDense α) (pos : 0 < α) (lt : α < 1)
    (ha : 1 / α < a) : ∃ S : Secure, (∀ s, ∃ i, S.cipher s = E.member i) ∧
      ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ a ≤ (S.cipher s).n ∧ (S.cipher s).n ≤ 3 * (s : ℝ) ^ a := by
  have product : 1 < a * α := (div_lt_iff₀ pos).1 ha
  have one_lt : 1 < a := ((one_lt_div pos).2 lt).trans ha
  obtain ⟨C, h⟩ := h
  obtain ⟨i₀, h⟩ := eventually_atTop.1 h
  obtain ⟨i, large, size⟩ : ∃ i : ℕ → ℕ, (∀ s, i₀ ≤ i s) ∧
      ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ a ≤ (E.member (i s)).n ∧ (E.member (i s)).n ≤ 3 * (s : ℝ) ^ a := by
    obtain ⟨i, grows, size⟩ := E.exists_index (one_pos.trans one_lt)
    refine ⟨fun s => max (i s) i₀, fun _ => le_max_right _ _, ?_⟩
    filter_upwards [size, grows.eventually_ge_atTop i₀] with s size hs
    rwa [max_eq_left hs]
  choose 𝓛 μ dense random using fun s => h _ (large s)
  refine ⟨⟨fun s => E.member (i s), 𝓛, μ, ?_, fun c => ?_, E.exists_bounded.imp fun _ h _ => h _, ⟨C, dense⟩,
    fun I _ _ => ?_⟩, fun s => ⟨i s, rfl⟩, size⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt a
    have above : ∀ᶠ s : ℕ in atTop, 3 * (s : ℝ) ^ a ≤ (s : ℝ) ^ (k : ℝ) := by growth
    refine polyBounded_iff_eventually.2 ⟨k, ?_⟩
    filter_upwards [size, above] with s size above
    rw [Real.rpow_natCast] at above
    exact_mod_cast size.2.trans above
  · have below : ∀ᶠ s : ℕ in atTop, (c : ℝ) * s ≤ (s : ℝ) ^ a := by growth
    filter_upwards [size, below] with s size below
    exact_mod_cast below.trans size.1
  · have affordable {S : ℕ → ℕ} : Feasible S → ∀ᶠ s in atTop, S s ≤ subexp α (E.member (i s)).n := by
      rintro ⟨c, hS⟩
      have below : ∀ᶠ s : ℕ in atTop, (c : ℝ) * s ≤ (s : ℝ) ^ (a * α) := by growth
      filter_upwards [hS, size, below] with s hS size below
      refine hS.trans (Nat.le_floor ?_)
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two (below.trans ?_)
      rw [Real.rpow_mul (Nat.cast_nonneg s)]
      exact Real.rpow_le_rpow (by positivity) size.1 pos.le
    refine .of_alike_prod (π := fun s => (μ s).bind fun ω => law fun P => ((E.member (i s)).entries ω.2, P))
      (.of_indist (.const 1) fun S hS pos => ?_)
    filter_upwards [affordable hS, affordable (Few.card I)] with s hS hI
    refine ((random s).restrict hI).mono hS ?_
    rw [Nat.cast_one]
    exact one_div_le_one_div_of_le (by exact_mod_cast pos s) (by exact_mod_cast hS)

/-- (Pairs) at a block length where the degree of the rounds is at most `s ^ ρ`, for any `ρ > y / α`. -/
theorem Family.secure_of_degree {y α ρ : ℝ} (E : Family y) (h : E.PseudorandomOnDense α) (pos : 0 < α) (lt : α < 1)
    (y_pos : 0 < y) (above : y / α < ρ) : ∃ S : Secure, ∀ᶠ s : ℕ in atTop, 2 ^ (S.cipher s).rounds ≤ (s : ℝ) ^ ρ := by
  obtain ⟨a, enough, short⟩ := exists_between (show 1 / α < ρ / y by rwa [lt_div_iff₀ y_pos, one_div, inv_mul_eq_div])
  rw [lt_div_iff₀ y_pos] at short
  obtain ⟨S, member, size⟩ := E.secure h pos lt enough
  obtain ⟨C, C_pos, degree⟩ := E.exists_degree_bounds
  obtain ⟨D, hD⟩ : ∃ D : ℝ, C * 3 ^ y = D := ⟨_, rfl⟩
  have large : ∀ᶠ s : ℕ in atTop, D * (s : ℝ) ^ (a * y) ≤ (s : ℝ) ^ ρ := by growth
  refine ⟨S, ?_⟩
  filter_upwards [size, large] with s size large
  obtain ⟨i, hi⟩ := member s
  rw [hi] at size ⊢
  calc (2 : ℝ) ^ (E.member i).rounds ≤ C * ((E.member i).n : ℝ) ^ y := (degree i).1
    _ ≤ C * (3 * (s : ℝ) ^ a) ^ y :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) size.2 y_pos.le) C_pos.le
    _ ≤ (s : ℝ) ^ ρ := by
      rwa [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg s), ← mul_assoc, hD]

/-- (Pairs) at a block length above any given polynomial. -/
theorem Family.secure_of_length {y α : ℝ} (E : Family y) (h : E.PseudorandomOnDense α) (pos : 0 < α) (lt : α < 1)
    {m : ℕ → ℕ} (poly : PolyBounded m) : ∃ S : Secure, ∀ᶠ s in atTop, m s ≤ (S.cipher s).n := by
  obtain ⟨a, enough⟩ := exists_gt (1 / α)
  obtain ⟨k, hm⟩ := polyBounded_iff_eventually.1 poly
  obtain ⟨S, -, size⟩ := E.secure (a := max a k) h pos lt (enough.trans_le (le_max_left _ _))
  refine ⟨S, ?_⟩
  filter_upwards [hm, size, eventually_ge_atTop 1] with s hm size hs
  have := (Real.rpow_le_rpow_of_exponent_le (x := s) (by exact_mod_cast hs) (le_max_right a k)).trans size.1
  rw [Real.rpow_natCast] at this
  exact hm.trans (by exact_mod_cast this)

end CipherToDecoding
