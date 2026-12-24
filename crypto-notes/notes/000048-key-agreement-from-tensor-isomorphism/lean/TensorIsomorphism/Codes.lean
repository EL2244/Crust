import TensorIsomorphism.Codes.Feasible
import TensorIsomorphism.Codes.Subspaces
import TensorIsomorphism.Statements.Headline
import TensorIsomorphism.Statements.PartTwo
import TensorIsomorphism.Time.Asymptotics

/-! # Key agreement from code equivalence (Example 8.1) -/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Filter

/-- A bound that is polynomial in the field, `k`, `n` and λ is a power of `n + q + λ`, since `k < n`. -/
private theorem le_pow {w : (GF × ℕ × ℕ) × ℕ → ℕ} (h : PBound enc w) :
    ∀ᶠ c in atTop, ∀ F k n lam, k < n → w ((F, k, n), lam) ≤ (n + F.q + lam) ^ c := by
  obtain ⟨c, le⟩ := (((measures_field.prod (measures_nat.prod measures_nat)).prod measures_nat).le_pow h).exists
  filter_upwards [eventually_ge_atTop (2 * c)] with d large F k n lam lt
  have two := F.two_le
  have square : 2 * (n + F.q + lam) ≤ (n + F.q + lam) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  calc w ((F, k, n), lam)
    _ ≤ ((n + F.q + lam) ^ 2) ^ c := le _ _ (by omega) (by dsimp only; omega)
    _ ≤ (n + F.q + lam) ^ d := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) large

private theorem ptime_F : PTime enc fun p : GF × ℕ × ℕ => p.1 := by polytime
private theorem ptime_k : PTime enc fun p : GF × ℕ × ℕ => p.2.1 := by polytime
private theorem ptime_n : PTime enc fun p : GF × ℕ × ℕ => p.2.2 := by polytime

theorem codes_form_a_ladder : CodesFormALadder := by
  obtain ⟨size, small, sampling⟩ := (replaceColumn_feasible ptime_F ptime_k ptime_n).preimages
  obtain ⟨c, le⟩ := (le_pow (small.pull Prod.fst PTree.self.fst)).exists
  exact ⟨codeLadder_efficient ptime_F ptime_k ptime_n, c, fun F k n pos lt =>
    codeLadder_valid pos lt ((sampling (F, k, n)).mono le_rfl (le F k n 0 lt))⟩

theorem code_theorem : CodeTheorem := by
  obtain ⟨efficient, c₀, ladder⟩ := codes_form_a_ladder
  obtain ⟨W, small, secure⟩ := efficient.secure (sampler := fun p => (p.2.2 + p.1.q) ^ c₀) (by polytime)
  obtain ⟨c, le, large⟩ := ((le_pow small).and (eventually_ge_atTop 512)).exists
  refine ⟨efficient.runsInPolyTime, c, fun F k n lam pos lt _ => ?_⟩
  have valid := ladder F k n pos lt
  have two := F.two_le
  have hL : (codeLadder F k n).L ≤ n := show n - k + 1 ≤ n by omega
  have hD : (codeLadder F k n).D ≤ n * (n * (2 * F.q)) :=
    (codeLadder_children (by omega)).trans_le (Nat.mul_le_mul hL (Nat.mul_le_mul_left _ (by omega)))
  have hLD : n ≤ n * (n * (2 * F.q)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  refine ⟨rfl, fun bob alice => ?_, valid.error_le lam, fun 𝒜 S ε hide => ?_⟩
  · rw [Ladder.total_objects]
    calc _ ≤ 256 * lam * n ^ 2 * (n * (n * (2 * F.q))) := Ladder.objects_le hL hD hLD lam
      _ = 512 * lam * F.q * n ^ 4 := by ring
      _ ≤ c * lam * F.q * n ^ 4 := by gcongr
  · obtain ⟨nonneg, safe⟩ := secure (F, k, n) lam valid (Nat.add_le_add_left (le F k n lam lt) S) fun _ _ => hide
    refine safe.mono le_rfl ((Ladder.advantageBound_le hL hD hLD lam nonneg le_rfl (F.inv_pow_pos _).le).trans ?_)
    have rare : 0 ≤ lam * n / (F.q : ℝ) ^ (n - k) := by positivity
    calc _ = 96 * (lam * F.q * n ^ 3 * ε) + 16 * (lam * n / (F.q : ℝ) ^ (n - k)) := by push_cast; ring
      _ ≤ 96 * (lam * F.q * n ^ 3 * ε + lam * n / (F.q : ℝ) ^ (n - k)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 96 ≤ c)) (by positivity)

theorem matrices_and_codes : MatricesAndCodes := by
  obtain ⟨W, small, both⟩ := matrices_iff_codes ptime_F ptime_k ptime_n
  obtain ⟨c, le⟩ := (le_pow (small.pull Prod.fst PTree.self.fst)).exists
  refine ⟨c, fun 𝒜 F k n S ε lt => ?_⟩
  rw [← mul_one_div]
  exact both (F, k, n) lt (Nat.add_le_add_left (le F k n 0 lt) S)

theorem keys_from_codes : KeysFromCodes := by
  intro 𝒜 F k hF hk pos rare assumption
  have hF := hF.ptime
  have lt : ∀ᶠ n in atTop, k n < n := by
    filter_upwards [rare.abs_le_inv_pow 1, eventually_ge_atTop 2] with n small two
    by_contra ge
    rw [Nat.sub_eq_zero_of_le (not_lt.1 ge), pow_zero, div_one, abs_one, pow_one] at small
    exact small.not_gt ((div_lt_one (by positivity)).2 (by exact_mod_cast two))
  obtain ⟨-, c, ladder⟩ := codes_form_a_ladder
  obtain ⟨d, transfer⟩ := matrices_and_codes
  have polynomial : Ladder.IsPolynomial fun n => codeLadder (F n) (k n) n :=
    ⟨codeLadder_efficient hF hk.ptime .self, _, _, fun n => (n + (F n).q) ^ c, .zero, rare, by polytime,
      (pos.and lt).mono fun n h => ladder _ _ _ h.1 h.2⟩
  refine polynomial.keyAgreement (polynomially_of_loss assumption monotonic_cannotTell Ladder.monotonic_hides
    (W := fun n => (n + (F n).q) ^ d) (by polytime) (.const 3) rare ?_)
  filter_upwards [lt] with n lt S ε nonneg h _ _
  exact ((transfer 𝒜 (F n) (k n) n S ε lt).1 h).mono le_rfl (by rw [← mul_one_div 3]; push_cast; linarith)

end TensorIsomorphism
