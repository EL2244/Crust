import TwoSource.Reduction
import TwoSource.NonMalleable
import TwoSource.Threshold
import TwoSource.Seeded
import TwoSource.GoodSeeds
import TwoSource.Condenser

/-!
# The two extractors (Theorems 7.6 and 12.2)

The explicit components are put into the two reductions. With the size parameter `s` there are `s ^ 3` elections, the
events of their family have names of `L = s ^ c₂` bits, and the error is at most `16 · 2⁻ˢ`. Each extractor is first
analyzed for a fixed second input outside a small set, and then for a random one. `MostStrings` restates the first
analysis with the paper's parameters.
-/

noncomputable section

namespace TwoSource

variable {Ω : Type} {μ : Law Ω} {n n' s r k k' τ : ℕ}

/-- What the two proofs use about the length `L` of a name. -/
theorem Large.names (h : Large s) : Large (s ^ c₂) ∧ s ≤ s ^ c₂ ∧ 2 * (s * s ^ 3) ≤ s ^ c₂ := by
  have five := five_le_c₂
  refine ⟨h.pow c₂ (by omega), h.le_pow c₂ (by omega), ?_⟩
  rw [← pow_succ']
  exact (Nat.mul_le_mul_right _ (by norm_num)).trans (h.absorb 4 c₂ (by omega))

/-! ## The two-source extractor -/

/-- The extractor `Ext(x, Samp(y, Cond(x, y)))`, with `r` bits of output. -/
def twoExt (s r : ℕ) (x : BitString n) (y : BitString n') : BitString r :=
  seededExt ((s ^ c₂) ^ 2) r x (seededExt s ((s ^ c₂) ^ 6) y (condenser s x y))

/-- The extractor needs `s ^ c₃` bits of min-entropy beyond `17 / 16` of its output. -/
def c₃ : ℕ := c₂ * 8

/-- Theorem 7.6 in terms of the size parameter. For almost all `y`, the output is almost uniform over the randomness of
`X` alone. -/
theorem twoExt_fixed (h : Suits C₂ s n n') {X : Ω → BitString n} (source : μ.IsSource X (r + r / 16 + s ^ c₃)) :
    ∃ B : Finset (BitString n'), B.card ≤ 2 ^ s ^ c₃ ∧
      ∀ y ∉ B, μ.UniformGiven (fun ω => twoExt s r (X ω) y) (fun _ => ()) (15 * 2⁻¹ ^ s) := by
  have elections := isSimpleCondenser_condenser h.large h.first h.threshold_le h.le
  obtain ⟨large, hs, hL⟩ := h.large.names
  rw [c₃, pow_mul] at source ⊢
  unfold twoExt
  generalize s ^ c₂ = L at *
  have sizes := And.intro (large.absorb 1 2) <| And.intro (large.absorb 2 4) <| And.intro (large.absorb 4 6) <|
    And.intro (large.absorb 6 7) <| And.intro (large.absorb 7 8) <| And.intro (Nat.pow_le_pow_left hs 2) large.pos
  rw [pow_one] at sizes
  have menu : IsStrongExtractor (seededExt s (L ^ 6) : BitString n' → BitString (s ^ 3) → _) (L ^ 7 : ℕ) (2⁻¹ ^ s) :=
    isStrongExtractor_seededExt h.large h.second le_rfl (by omega)
  have final : IsStrongExtractor (seededExt (L ^ 2) r : BitString n → BitString (L ^ 6) → _)
      (r + r / 16 + L ^ 4 : ℕ) (2⁻¹ ^ L ^ 2) :=
    isStrongExtractor_seededExt (large.pow 2) (h.first.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (by rw [← pow_mul]) (by rw [← pow_mul])
  obtain ⟨B, small, uniform⟩ := elections.extracts h.large.pos hL menu (final.mono le_rfl (half_pow_le (by omega)))
    (source.mono (by omega))
  refine ⟨B, small.trans (two_pow_add_le (by omega) (by omega)), fun y hy => (uniform y hy).mono ?_⟩
  linarith only [half_pow_le hs, half_pow_le (h.large.le_pow 3), half_pow_pos s]

theorem isExtractor_twoExt (h : Suits C₂ s n n') (hk : r + r / 16 + s ^ c₃ ≤ k) (hk' : s ^ c₃ + s ≤ k') :
    IsExtractor (twoExt s r : BitString n → BitString n' → _) k k' (16 * 2⁻¹ ^ s) := fun X Y hX hY => by
  obtain ⟨B, small, uniform⟩ := twoExt_fixed h ((Law.isSource_id_iff.2 hX).mono hk)
  have rare : Y.pr (· ∈ B) ≤ 2⁻¹ ^ s := ((Law.isSource_id_iff.2 hY).mono hk').pr_mem_le small
  exact ((Law.uniformGiven_prod_of_bad (ν := Y) (A := twoExt s r) (Z := fun _ _ => ()) (· ∈ B) (by positivity)
    uniform).comp Prod.fst).mono (by linarith)

/-! ## The non-malleable extractor -/

/-- The non-malleable extractor `hCB(x, Samp(y, σ), (σ, hash_σ(y)))`, where `σ = Cond(x, y)`. -/
def nmExt (s r : ℕ) (x : BitString n) (y : BitString n') : BitString r :=
  outputFor (hCB ((s ^ c₂) ^ 2) r) (seededExt s (((s ^ c₂) ^ 2) ^ c₁)) hash x y (condenser s x y)

/-- The non-malleable extractor needs `s ^ c₄` bits of min-entropy beyond `τ + 2` times its output. -/
def c₄ : ℕ := c₂ * 2 * c₁ * 2

/-- Theorem 12.2 in terms of the size parameter. For almost all `y₀`, the output is almost uniform given the outputs on
`τ` other inputs, whose first parts `X 1, …, X τ` may depend on the source `X 0` in any way. -/
theorem nmExt_fixed (h : Suits C₂ s n n') (hτ : τ + 1 ≤ s) {X : Fin (τ + 1) → Ω → BitString n}
    (source : μ.IsSource (X 0) ((τ + 2) * r + s ^ c₄)) :
    Withstands (nmExt s r : BitString n → BitString n' → _) μ X (2 ^ s ^ c₄) (15 * 2⁻¹ ^ s) := by
  have elections := isSimpleCondenser_condenser h.large h.first h.threshold_le h.le
  obtain ⟨large, hs, hL⟩ := h.large.names
  rw [c₄, pow_mul, pow_mul, pow_mul] at source ⊢
  unfold nmExt
  generalize s ^ c₂ = L at *
  have advice : s ^ 3 ≤ s * s ^ 3 := Nat.le_mul_of_pos_left _ h.large.pos
  have square := large.absorb 1 2
  rw [pow_one] at square
  have final : MostSeedsGood (hCB (L ^ 2) r : BitString n → BitString ((L ^ 2) ^ c₁) → BitString (s ^ 3 + s ^ 3) → _)
      ((L ^ 2) ^ c₁ + (τ + 2) * r) τ (2⁻¹ ^ L ^ 2) :=
    mostSeedsGood_hCB r (large.pow 2) (h.first.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega) (by omega)
      le_rfl
  have hd := (large.pow 2).le_pow c₁ c₁_pos
  generalize (L ^ 2) ^ c₁ = d at *
  have sizes := And.intro (((large.pow 2).mono hd).absorb 1 2) <| And.intro (Nat.pow_le_pow_left hs 2) large.pos
  rw [pow_one] at sizes
  have menu : IsStrongExtractor (seededExt s d : BitString n' → BitString (s ^ 3) → _) (3 * d : ℕ) (2⁻¹ ^ s) :=
    isStrongExtractor_seededExt h.large h.second le_rfl (by omega)
  have distinct := nonMalleable_reduction elections hτ hL menu (final.mono (half_pow_le (by omega)))
    (half_pow_pos _).le fun y y' => pr_hash_eq_le h.large h.second (Nat.pow_le_pow_right h.large.pos (by norm_num))
  have pieces : s + (τ + 1) * (τ + 1 + L) ≤ 3 * d := by
    have : (τ + 1) * (τ + 1 + L) ≤ L * (L + L) := Nat.mul_le_mul (by omega) (by omega)
    rw [mul_add L, ← pow_two] at this
    omega
  refine (distinct.withstands (by omega) (by positivity) pieces (source.mono (by omega))).mono ?_ ?_
  · calc 2 ^ (3 * d) * (2 ^ L + 2 ^ (3 * d)) ≤ 2 ^ (3 * d) * 2 ^ (4 * d) :=
          Nat.mul_le_mul_left _ (two_pow_add_le (by omega) (by omega))
      _ ≤ 2 ^ d ^ 2 := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  · have collisions : τ * (2⁻¹ : ℝ) ^ (10 * s) ≤ 2⁻¹ ^ s :=
      mul_half_pow_le (a := s) (le_trans (by omega) s.lt_two_pow_self.le) (by omega)
    linarith only [collisions, half_pow_le hs, half_pow_le (h.large.le_pow 3), half_pow_pos s]

theorem isNonMalleable_nmExt (h : Suits C₂ s n n) (hτ : τ + 1 ≤ s) (hk : (τ + 2) * r + s ^ c₄ ≤ k)
    (hk' : s ^ c₄ + s ≤ k) : IsNonMalleable (nmExt s r : BitString n → _) τ k (16 * 2⁻¹ ^ s) := by
  intro X Y hX hY f g moved
  obtain ⟨B, small, uniform⟩ := nmExt_fixed (X := Fin.cons (fun x => x) f) h hτ ((Law.isSource_id_iff.2 hX).mono hk)
  have rare : Y.pr (· ∈ B) ≤ 2⁻¹ ^ s := ((Law.isSource_id_iff.2 hY).mono hk').pr_mem_le small
  have changed (j x y) : (f j x, g j y) ≠ (x, y) :=
    fun e => (moved j).elim (· x (Prod.mk.inj e).1) (· y (Prod.mk.inj e).2)
  refine (Law.uniformGiven_prod_of_bad (A := nmExt s r) (Z := fun x y j => nmExt s r (f j x) (g j y)) (· ∈ B)
    (by positivity) fun y hy => (uniform y hy (g · y)).of_determined fun x _ x' _ e => funext fun j => ?_).mono
    (by linarith)
  simpa only [tampered, Fin.cons_zero, Fin.cons_succ, changed, ite_false, Option.some.injEq] using congrFun e j

end TwoSource
