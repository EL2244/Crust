import SearchToDecision.LargeNorm.Cutoffs
import SearchToDecision.RareSets.Symmetrized

/-!
# From a small power saving to any power

Suppose that an invariant `Ψ ≥ 0` is below some inverse power of `V` on most equivalence classes. Cut off the other classes,
smooth, and take a high power, which removes the small values. What is left sits on the neighborhood of a rare set, so by Lemma
11.5 it is smaller by a further factor `V` on most classes. Repeating this gives any saving we like. This is part (d) of the
proof of Lemma 11.12, with powers in the place of the paper's thresholds.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- One link of the chain gains a factor `V`. -/
theorem cutoff_link (hq : 4 ≤ card F) (h j c : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∃ c' ≥ c, ∃ V₀ : ℕ, ∀ᶠ X in hard F A,
    ∀ (V : ℕ) (a : X.Mat → ℝ) (B B' : Finset X.Col), V₀ ≤ V → V ^ 2 ≤ X.N → B ⊆ B' → B'.card ≤ h →
      X.Invariant a B' (X.N ^ c * X.s) → (∀ Y, 0 ≤ a Y) → ℙ[Y, 1 / V ^ (j + 101) < sym B a Y] ≤ γ →
        ∃ ζ a' : X.Mat → ℝ, X.IsCutoff ζ B (X.N ^ c' * X.s) (2 * γ) ∧ X.Invariant a' B' (X.N ^ c' * X.s) ∧
          (∀ Y, a' Y = T 64 (fun Z => ζ Z * a Z) Y ^ (j + 53)) ∧ 𝔼 Y, a' Y ≤ 1 / V ^ (j + 1) ∧
            ℙ[Y, 1 / V ^ (j + 1 + 101) < sym B a' Y] ≤ γ := by
  obtain ⟨W₀, small⟩ := sym_is_small F A hq h (j + 50) hγ
  refine ⟨1 + ((j + 101) * 3 + c), by omega, W₀ + ⌈1 / γ⌉₊ + 3, ?_⟩
  filter_upwards [hard_resize small (1 + ((j + 101) * 3 + c)), of_large (large_one_le_s F A),
    of_large (large_le_length F A (2004 * (j + 53)))] with X small s1 long V a B B' hV VN sub few ha a0 rare
  have V3 : (3 : ℝ) ≤ V := mod_cast (by omega : 3 ≤ V)
  have VV : V ≤ V ^ 2 := Nat.le_self_pow two_ne_zero V
  have VleN : (V : ℝ) ≤ X.N := mod_cast VV.trans VN
  have N1 := X.one_le_length
  have anti {x y : ℕ} (le : x ≤ y) : 1 / (V : ℝ) ^ y ≤ 1 / (V : ℝ) ^ x := one_div_pow_le_one_div_pow_of_le (by linarith) le
  have belowγ : 1 / (V : ℝ) ^ 1 ≤ γ := by
    rw [pow_one, one_div_le (by positivity) hγ]
    exact Nat.ceil_le.1 (by omega)
  obtain ⟨ζ, hζ, mean⟩ := ha.exists_cutoff a0 (by positivity) ((anti (Nat.zero_le _)).trans_eq (by simp))
    ((anti (by omega)).trans belowγ) rare
  replace mean : 𝔼 Y, ζ Y * a Y ≤ 1 / (V : ℝ) ^ (j + 100) := calc
    _ ≤ V * (1 / (V : ℝ) ^ (j + 101)) := by grw [mean, V3]
    _ = _ := by field
  have b0 (Y) : 0 ≤ ζ Y * a Y := mul_nonneg (hζ.nonneg Y) (a0 Y)
  -- The costs, as multiples of `t`.
  obtain ⟨t, ht⟩ : ∃ t, t = ((X.N : ℝ) ^ (j + 101)) ^ 3 * (X.N ^ c * X.s) := ⟨_, rfl⟩
  rw [show (X.N : ℝ) ^ (1 + ((j + 101) * 3 + c)) * X.s = X.N * t by rw [ht]; ring] at small ⊢
  have cost_ge : 1 ≤ X.N ^ c * X.s := by grw [← s1, ← N1]; simp
  have cost_le : X.N ^ c * X.s ≤ t := ht ▸ le_mul_of_one_le_left (by positivity) (by bound)
  have t0 : 0 ≤ t := by linarith
  have room : (j + 53) * (2004 * t) ≤ X.N * t := by grw [← long]; linarith
  have less : 2004 * t ≤ X.N * t := by linarith [mul_nonneg j.cast_nonneg t0]
  have cheap : X.Invariant ζ B (2000 * t) := hζ.invariant.mono <| calc
    _ = 1000 * ((V : ℝ) ^ (j + 101)) ^ 3 * (X.N ^ c * X.s + 1) := by rw [one_div, inv_pow, div_inv_eq_mul]
    _ ≤ 1000 * ((X.N : ℝ) ^ (j + 101)) ^ 3 * (X.N ^ c * X.s + X.N ^ c * X.s) := by gcongr
    _ = _ := by rw [ht]; ring
  have hb := (cheap.mark sub).mul ha
  have power : X.Invariant (fun Y => T 64 (fun Z => ζ Z * a Z) Y ^ (j + 53)) B' (X.N * t) :=
    ((Machine.Invariant.prod fun _ : Fin (j + 53) => hb.T 64).congr fun Y => by simp).mono (by
      grw [← room, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
      gcongr
      linarith)
  refine ⟨ζ, _, ⟨cheap.mono (by linarith), hζ.nonneg, hζ.le_mean⟩, power, fun _ => rfl, ?_, ?_⟩
  · grw [← anti (by omega : j + 1 ≤ j + 100), ← mean, ← mean_T 64 fun Y => ζ Y * a Y]
    exact Law.ex_mono _ fun Y => pow_le_of_le_one (const_le_T 64 b0 Y) (le_of_abs_le ((hb.T 64).abs_le Y)) (by omega)
  -- Lemma 11.5, with the saving `V²`.
  have square (x : ℕ) : ((V ^ 2 : ℕ) : ℝ) ^ x = (V : ℝ) ^ (2 * x) := by rw [Nat.cast_pow, pow_mul]
  rw [show 1 / (V : ℝ) ^ (j + 1 + 101) = 1 / (V : ℝ) ^ (j + 100) / (V ^ 2 : ℕ) by rw [Nat.cast_pow, div_div, ← pow_add]]
  refine small (X.N * t) (by linarith) le_rfl (V ^ 2) _ _ _ B B' (by omega) VN ?_ ?_ power (hb.mono (by linarith)) sub few
    (fun Y => pow_nonneg (const_le_T 64 b0 Y) _) b0 mean fun Y low => ?_
  · rw [square (j + 50)]
    exact anti (by omega)
  · rw [square 50]
    exact anti (by omega)
  · refine (pow_le_pow_left₀ (const_le_T 64 b0 Y) low.le _).trans ?_
    rw [one_div_pow, square (j + 53), square 3, div_div, ← pow_add]
    exact anti (by omega)

/-- A chain of `j` cutoffs after which a power of `Ψ` lies below an invariant `a` of mean `V^(-j)`. The power depends only on
`j`. -/
theorem cutoff_chain (hq : 4 ≤ card F) (j : ℕ) : ∃ β > 0, ∀ (h c : ℕ) (γ : ℝ), 0 < γ → ∃ c' V₀ : ℕ, ∀ᶠ X in hard F A,
    ∀ (V : ℕ) (Ψ : X.Mat → ℝ) (B B' : Finset X.Col), V₀ ≤ V → V ^ 2 ≤ X.N → B ⊆ B' → B'.card ≤ h →
      X.Invariant Ψ B' (X.N ^ c * X.s) → (∀ Y, 0 ≤ Ψ Y) → ℙ[Y, 1 / V ^ 101 < sym B Ψ Y] ≤ γ →
        ∃ (ζs : List (X.Mat → ℝ)) (a : X.Mat → ℝ), ζs.length = j ∧ (∀ ζ ∈ ζs, X.IsCutoff ζ B (X.N ^ c' * X.s) (2 * γ)) ∧
          (∀ Y, cutOff 1 Ψ ζs Y ^ β ≤ a Y) ∧ 𝔼 Y, a Y ≤ 1 / V ^ j ∧
            X.Invariant a B' (X.N ^ c' * X.s) ∧ ℙ[Y, 1 / V ^ (j + 101) < sym B a Y] ≤ γ := by
  induction j with
  | zero =>
    refine ⟨1, one_pos, fun h c γ _ => ⟨c, 0, .of_forall fun X V Ψ B B' _ _ _ _ hΨ _ rare => ?_⟩⟩
    exact ⟨[], Ψ, rfl, by simp, fun Y => (pow_one _).le,
      Law.ex_le_const _ fun Y => by simpa using le_of_abs_le (hΨ.abs_le Y), hΨ, rare⟩
  | succ j ih =>
    obtain ⟨β, pos, ih⟩ := ih
    refine ⟨β * (j + 53), Nat.mul_pos pos (by omega), fun h c γ hγ => ?_⟩
    obtain ⟨c₁, V₁, chain⟩ := ih h c γ hγ
    obtain ⟨c₂, more, V₂, link⟩ := cutoff_link F A hq h j c₁ hγ
    refine ⟨c₂, V₁ + V₂, ?_⟩
    filter_upwards [chain, link, of_large (large_one_le_s F A), of_large (large_le_length F A 1)]
      with X chain link s1 N1 V Ψ B B' hV VN sub few hΨ Ψ0 rare
    obtain ⟨ζs, a, length, cutoffs, below, -, ha, rare⟩ := chain V Ψ B B' (by omega) VN sub few hΨ Ψ0 rare
    have cut0 := cutOff_nonneg cutoffs 1 Ψ0
    obtain ⟨ζ, a', hζ, ha', power, mean, rare'⟩ :=
      link V a B B' (by omega) VN sub few ha (fun Y => (pow_nonneg (cut0 Y) β).trans (below Y)) rare
    have cutoffs' : ∀ ζ' ∈ ζ :: ζs, X.IsCutoff ζ' B (X.N ^ c₂ * X.s) (2 * γ) := List.forall_mem_cons.2 ⟨hζ, fun ζ' mem =>
      { cutoffs ζ' mem with invariant := (cutoffs ζ' mem).invariant.mono (by gcongr) }⟩
    refine ⟨ζ :: ζs, a', congrArg (· + 1) length, cutoffs', fun Y => ?_, mean, ha', rare'⟩
    rw [power, pow_mul]
    refine pow_le_pow_left₀ (pow_nonneg (cutOff_nonneg cutoffs' 1 Ψ0 Y) β) ?_ _
    refine (pow_T_le 64 β (fun Z => mul_nonneg (pow_nonneg (hζ.nonneg Z) 1) (cut0 Z)) Y).trans (T_mono 64 (fun Z => ?_) Y)
    rw [pow_one, mul_pow]
    exact mul_le_mul (pow_le_of_le_one (hζ.nonneg Z) (hζ.le_one Z) pos.ne') (below Z) (pow_nonneg (cut0 Z) β) (hζ.nonneg Z)

end SearchToDecision
