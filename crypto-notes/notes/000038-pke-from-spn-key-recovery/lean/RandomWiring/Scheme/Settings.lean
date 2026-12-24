import ThreeXors.GeneralTheorem.ExplicitTree.GrowingSettings

/-!
# The setting for each value of the security parameter

An index of the general construction is a triple `(W, j, m)`. With `ℓ = log t`, we let `W` be a small power of `ℓ` and
`2 ^ j = W ^ 4`, and we take the largest `m` for which the scheme runs in time `2 ^ O(ℓ)`. This is the sequence `along`
of Three XORs. Section 18 picks the three numbers a little differently, with the same effect.
-/

namespace RandomWiring.Scheme
open Filter Pke Pke.Keys Pke.IndependentFactors Pke.GeneralProof Unif

/-- The index `(W, j, m)` suits the security parameters with `log t = ℓ`: the scheme takes time `2 ^ O(ℓ)`, and
`W ≥ ℓ ^ (1 / q)` and `m ≥ ℓ ^ (c / (c + 1))`. -/
structure Suits (c q ℓ W j m : ℕ) : Prop where
  time : U j * (U j * m) ≤ ℓ
  W_lt : W < 2 ^ j
  W_large : ℓ ≤ W ^ q
  m_large : ℓ ^ c ≤ m ^ (c + 1)

/-- A suitable index can be computed from the security parameter. -/
theorem exists_settings (c₀ : ℕ) {c : ℕ} (c_pos : 0 < c) :
    ∃ (index : ℕ → {i // Ok c₀ i}) (q : ℕ), 0 < q ∧
      (PTree (Coded.enc : ℕ → Unif.Tree) fun t => inp (Ok c₀) args top (index t)) ∧
      ∀ᶠ t in atTop, Suits c q t.log2 (index t).1.1 (index t).1.2.1 (index t).1.2.2 := by
  -- With these exponents, `W ^ θ ≤ m` and `ℓ ≤ W ^ (θ + η)`.
  obtain ⟨η, η_eq⟩ : ∃ η, η = 8 * Generic.E Sig.ka + 1 := ⟨_, rfl⟩
  obtain ⟨θ, θ_eq⟩ : ∃ θ, θ = η * c := ⟨_, rfl⟩
  obtain ⟨ρ, ρ_eq⟩ : ∃ ρ, ρ = θ + 8 * Generic.E Sig.ka := ⟨_, rfl⟩
  have θ_pos : 0 < θ := θ_eq ▸ Nat.mul_pos (by omega) c_pos
  obtain ⟨s₀, c₀_le, setting⟩ := along_ok c₀
  have ok (ℓ : ℕ) (large : 2 ^ (s₀ * ρ) ≤ ℓ) : Ok c₀ (along θ ℓ) := by
    obtain ⟨s_large, m_large, -⟩ := along_facts θ_pos (ρ_eq ▸ large) rfl
    exact ⟨setting _ s_large,
      ((c₀_le.trans s_large).trans Nat.lt_two_pow_self.le).trans ((Nat.le_self_pow θ_pos.ne' _).trans m_large)⟩
  refine ⟨fun t => ⟨along θ (max t.log2 (2 ^ (s₀ * ρ))), ok _ (le_max_right t.log2 _)⟩, θ + η, by omega,
    along_time θ (2 ^ (s₀ * ρ)), ?_⟩
  filter_upwards [tendsto_log2.eventually_ge_atTop (2 ^ (s₀ * ρ)), tendsto_log2.eventually_ge_atTop (2 ^ (ρ * ρ))]
    with t large larger
  obtain ⟨s, s_eq⟩ : ∃ s, s = t.log2.log2 / (θ + 8 * Generic.E Sig.ka) := ⟨_, rfl⟩
  obtain ⟨s_large, m_large, W_large⟩ := along_facts (s₀ := ρ) θ_pos (by rwa [← ρ_eq]) s_eq
  replace W_large := W_large (by omega)
  rw [← η_eq] at W_large
  simp only [max_eq_left large, along, ← s_eq]
  refine ⟨?_, Nat.pow_lt_pow_right (by decide) (by omega), W_large, ?_⟩
  · rw [← mul_assoc, ← sq]
    exact Nat.mul_div_le ..
  · calc t.log2 ^ c ≤ ((2 ^ s) ^ (θ + η)) ^ c := Nat.pow_le_pow_left W_large c
      _ = ((2 ^ s) ^ θ) ^ (c + 1) := by
        rw [← pow_mul (2 ^ s), ← pow_mul (2 ^ s), θ_eq]
        exact congrArg _ (by ring)
      _ ≤ _ := Nat.pow_le_pow_left m_large _

end RandomWiring.Scheme
