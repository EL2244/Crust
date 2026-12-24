import SearchToDecision.FirstInvariant.Hybrid
import SearchToDecision.FirstInvariant.Amplify
import SearchToDecision.Labels.Exponential
import SearchToDecision.Rounds.Iteration

/-!
# Steps 1 to 3: a distinguisher gives a weak solver

Test the pairs of columns. Either this finds the permutation, or the acceptance probability of some test is an invariant that
varies (`solver_or_invariant`). Column operations make its variance noticeable (`amplify_variance`). But unless there is a weak
solver, all invariants are fragile (`all_fragile`), and then none has a noticeable variance (`no_noticeable_invariant`). An
exponentially small advantage is dealt with by guessing (`finds_by_guessing`).
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

/-- A weak solver whose cost and inverse success probability are at most `Z ^ c`. It works at the format `(k + y, N + 2y)`, for
some `y ≤ c`. -/
def Machine.WeaklySolves {F : Type} [Field F] [Fintype F] [Bits F] (M : Machine F) (k N c : ℕ) (Z : ℝ) : Prop :=
  ∃ y ≤ c, M.Finds (Fin (k + y)) (Fin (N + 2 * y)) (Z ^ c) (1 / Z ^ c) (1 / 8)

theorem Machine.WeaklySolves.mono {F : Type} [Field F] [Fintype F] [Bits F] {M : Machine F} {k N c c' : ℕ} {Z Z' : ℝ}
    (solves : M.WeaklySolves k N c Z) (pos : 0 < Z) (longer : c ≤ c') (larger : Z ^ c ≤ Z' ^ c') : M.WeaklySolves k N c' Z' :=
  solves.imp fun _ ⟨few, finds⟩ => ⟨few.trans longer, finds.mono larger (one_div_le_one_div_of_le (pow_pos pos c) larger) le_rfl⟩

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- If `Z` is exponentially large, guessing is within the bound. -/
theorem weaklySolves_by_guessing (b : ℕ) : ∃ c : ℕ, ∀ᶠ X in large F A,
    ∀ Z : ℝ, X.N ≤ Z → 2 ^ X.N ≤ Z ^ b → X.WeaklySolves X.k X.N c Z := by
  obtain ⟨c, guessing⟩ := finds_by_guessing F A
  refine ⟨b * c + c, guessing.mono fun X finds Z long huge => ?_⟩
  have one_le := X.one_le_length.trans long
  have cost : (X.N : ℝ) ^ c ≤ Z ^ (b * c + c) := by grw [long]; gcongr; omega
  have tries : (2 : ℝ) ^ (c * X.N) ≤ Z ^ (b * c + c) := by grw [pow_mul', huge, ← pow_mul]; gcongr; omega
  exact ⟨0, Nat.zero_le _, (finds.mono cost (by grw [tries]) le_rfl).reindex (by simp) (by simp)⟩

/-- An invariant with any variance `1/Z` gives a weak solver whose cost is polynomial in `Z`. -/
theorem weaklySolves_of_invariant (hq : 4 ≤ card F) (h : ℕ) : ∃ c : ℕ, ∀ᶠ X in large F A,
    ∀ (Z : ℝ) (y : X.Mat → ℝ) (B : Finset X.Col), X.N ≤ Z → X.s ≤ Z → X.Invariant y B X.s → B.card ≤ h → 1 / Z ≤ Var y →
      X.WeaklySolves X.k X.N c Z := by
  obtain ⟨d, c₁, amplify⟩ := amplify_variance F A
  obtain ⟨c₂, guessing⟩ := weaklySolves_by_guessing F A d
  obtain ⟨c₃, step3⟩ := eventually_hard_iff.1 (no_noticeable_invariant F A hq (all_fragile F A hq) h 4)
  refine ⟨c₃ + 2 * c₁ + 1 + c₂, ?_⟩
  filter_upwards [amplify, guessing, large_isLarge F A c₃] with X amplify guessing hX Z y B long cheap hy few varies
  have N_ge := X.one_le_length
  have Z_ge := N_ge.trans long
  have s_ge := hX.one_le_s
  rcases le_total (2 ^ X.N) (Z ^ d) with huge | moderate
  · exact (guessing Z long huge).mono (by positivity) (by omega) (by gcongr; omega)
  -- Column operations make the variance noticeable, at a higher cost. By Step 3 there is then a weak solver.
  obtain ⟨z, hz, noticeable⟩ := amplify y B Z hy Z_ge moderate varies
  have resized : Setting.IsLarge { X with s := (X.N * Z) ^ c₁ * X.s } A c₃ := hX.resize (by grw [← N_ge, ← Z_ge, ← s_ge]; simp)
  obtain ⟨e, short, finds⟩ : Setting.HasWeakSolver { X with s := (X.N * Z) ^ c₁ * X.s } c₃ :=
    by_contra fun none => (step3 _ resized none z B hz few).not_ge noticeable
  have cost : X.N ^ c₃ * ((X.N * Z) ^ c₁ * X.s) ≤ Z ^ (c₃ + 2 * c₁ + 1 + c₂) :=
    calc X.N ^ c₃ * ((X.N * Z) ^ c₁ * X.s) ≤ Z ^ c₃ * ((Z * Z) ^ c₁ * Z) := by gcongr
      _ = Z ^ (c₃ + 2 * c₁ + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ Z_ge (by omega)
  have chance : 1 / Z ^ (c₃ + 2 * c₁ + 1 + c₂) ≤ 1 / X.N ^ c₃ := by grw [long]; gcongr; omega
  exact ⟨e, by omega, finds.mono cost chance le_rfl⟩

/-- **Steps 1 to 3.** At rates between `1/A` and `1 - 1/A`, every distinguisher gives a weak solver, with a loss that is
polynomial in `n/ε`. -/
theorem weaklySolves_of_distinguisher (hq : 4 ≤ card F) : ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ A * k → A * k + n ≤ A * n →
    ∀ (M : Machine F) (D : Input F n k → Bool) (ε : ℝ), M.width = n ^ 3 → M.Computes D 1 → 0 < ε → ε ≤ advantage D →
      M.WeaklySolves k (n + 1) c (n / ε) := by
  obtain ⟨c₀, step1⟩ := solver_or_invariant
  obtain ⟨c₁, guessing⟩ := weaklySolves_by_guessing F (2 * A) (2 * A + 1)
  obtain ⟨c₂, fromInvariant⟩ := weaklySolves_of_invariant F (2 * A) hq 2
  obtain ⟨c₃, both⟩ := eventually_large_iff.1 (guessing.and fromInvariant)
  refine ⟨(c₀ + 2) * (c₁ + c₂ + 1), ?_⟩
  filter_upwards [eventually_ge_atTop (4 * c₃ + 100)] with n long k rate_ge rate_le M D ε width calls pos gap
  have n_ge : (100 : ℝ) ≤ n := by norm_cast; omega
  have ratio : (n : ℝ) ≤ n / ε := le_div_self (by positivity) pos (gap.trans (advantage_le_one D))
  -- Every loss is a constant power of `Z`.
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (n / ε) ^ (c₀ + 2) := ⟨_, rfl⟩
  have below {c : ℕ} (le : c ≤ c₀ + 2) : (n / ε) ^ c ≤ Z := hZ ▸ pow_le_pow_right₀ (by linarith) le
  have length_le : (n + 1 : ℝ) ≤ Z := by grw [← below (c := 2) (by omega), ← ratio]; nlinarith only [n_ge]
  suffices ∃ c ≤ c₁ + c₂ + 1, M.WeaklySolves k (n + 1) c Z by
    obtain ⟨c, le, solves⟩ := this
    exact solves.mono (by linarith) (le.trans (Nat.le_mul_of_pos_left _ (by omega)))
      (by rw [pow_mul, ← hZ]; exact pow_le_pow_right₀ (by linarith) le)
  -- The tests work on codes with one more column.
  obtain ⟨j, sum, redundant⟩ := exists_redundancy (by omega) rate_le
  have room {c : ℕ} (le : c ≤ n) : c * n ^ 2 ≤ M.width := by grw [le, width, ← pow_succ']
  have wide : n + 1 ≤ M.width := le_trans (by nlinarith only [long]) (room (c := 2) (by omega))
  have : M.Fits (Fin k) := ⟨by rw [Fintype.card_fin]; omega⟩
  have : M.Fits (Fin (n + 1)) := ⟨by rwa [Fintype.card_fin]⟩
  have hX : Setting.IsLarge { M with Row := Fin k, Col := Fin (n + 1), s := Z } (2 * A) c₃ := by
    constructor <;> simp only [Setting.N, Setting.k, Fintype.card_fin]
    · linarith
    · linarith
    · omega
    · grw [show n + 1 ≤ 2 * n by omega]
      linarith only [room (c := 4 * c₃) (by omega)]
    · linarith
  obtain ⟨guessing, fromInvariant⟩ := both _ hX
  simp only [Setting.N, Setting.k, Fintype.card_fin, Nat.cast_succ] at guessing fromInvariant
  rcases le_total ε (8 * (card F : ℝ) ^ k / (card F : ℝ) ^ n) with tiny | noticeable
  · -- The advantage is exponentially small, so we may guess.
    have huge : (card F : ℝ) ^ j ≤ Z := by
      grw [← below (c := 1) (by omega), pow_one, le_div_iff₀ pos, tiny]
      calc _ = (8 : ℝ) := by rw [sum, pow_add]; field_simp
        _ ≤ n := by linarith
    refine ⟨c₁, by omega, guessing Z length_le ?_⟩
    grw [← huge]
    exact two_pow_le_card_pow F (by linarith)
  -- Step 1 finds the permutation or an invariant.
  rcases step1 F M n k D ε (by omega) (room (by omega)) calls noticeable gap with finds | ⟨y, B, hy, few, varies⟩
  · exact ⟨1, by omega, 0, zero_le_one, finds.mono (by grw [pow_one, below (by omega)]) (by gcongr; linarith) le_rfl⟩
  · exact ⟨c₂, by omega, fromInvariant Z y B length_le le_rfl (hy.mono (by grw [ratio, below (by omega)])) few
      (by grw [← varies, below (by omega)])⟩

end SearchToDecision
