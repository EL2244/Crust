import EitherKEM.Numbers.SmallTerms
import EitherKEM.Programs.Classical
/-!
# An attacker's resources, in terms of key search

If key search with `T` classical steps, `g` gates and depth `D` succeeds with probability γ, then γ bounds the number
of queries that an attacker with the same resources can make, and the number of their rounds.
-/
noncomputable section
namespace EitherKEM.Numbers
open ShannonKEM.KEM
variable {L : Level} {T g D : ℕ}

local notation "γ" => L.shannon.keySearch T g D

/-! ## Key search -/

theorem keySearch_nonneg : 0 ≤ γ := add_nonneg (by positivity) (le_min (by positivity) (by positivity))

theorem keySearch_le_mul {c : ℝ} {T₀ g₀ D₀ : ℕ} (one : 1 ≤ c) (steps : T₀ ≤ c * T) (gates : g₀ ≤ g) (depth : D₀ ≤ D) :
    L.shannon.keySearch T₀ g₀ D₀ ≤ c * γ := by
  rw [QuantumLevel.keySearch, QuantumLevel.keySearch, mul_add, ← mul_div_assoc]
  exact add_le_add (by gcongr)
    (le_trans (min_le_min (by gcongr) (by gcongr)) (le_mul_of_one_le_left (le_min (by positivity) (by positivity)) one))

theorem steps_le : (T : ℝ) ≤ 2 ^ L.shannon.lam * γ :=
  (div_le_iff₀' (by positivity)).1 (le_add_of_nonneg_right (le_min (by positivity) (by positivity)))

theorem keySearch_le_sqrt (cheap : γ ≤ 1 / 4) : 2 ^ L.shannon.lam * γ ≤ 2 ^ L.shannon.lam * √γ := by
  have nonneg : 0 ≤ γ := keySearch_nonneg
  exact mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (by linarith [mul_le_mul_of_nonneg_left cheap nonneg])) (by positivity)

/-- Grover's search is limited by its depth or by its gates. -/
theorem limited (listed : L ∈ levels) (T g D : ℕ) :
    (g * D : ℝ) ≤ 2 ^ L.shannon.lam * 2 ^ 14 * L.shannon.keySearch T g D ∨
    (g : ℝ) ^ 2 ≤ 2 ^ L.shannon.lam * 2 ^ 25 * L.shannon.keySearch T g D := by
  have each {x p : ℝ} {a k : ℕ} (h : a ≤ L.shannon.lam + k) (nonneg : 0 ≤ p) (le : x / 2 ^ a ≤ p) :
      x ≤ 2 ^ L.shannon.lam * 2 ^ k * p := ((div_le_iff₀' (by positivity)).1 le).trans
    (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ one_le_two h).trans_eq (pow_add ..)) nonneg)
  exact (min_le_iff.1 (le_add_of_nonneg_left (by positivity) : _ ≤ L.shannon.keySearch T g D)).imp
    (each (grover L listed).1 keySearch_nonneg) (each (grover L listed).2.1 keySearch_nonneg)

theorem gates_le (listed : L ∈ levels) (deep : 2 ^ 40 ≤ D) (cheap : γ ≤ 1 / 4) :
    2 ^ 26 * (g : ℝ) ≤ 2 ^ L.shannon.lam * √γ := by
  have deep : (2 : ℝ) ^ 40 ≤ D := by exact_mod_cast deep
  have large : (2 : ℝ) ^ 77 ≤ 2 ^ L.shannon.lam :=
    pow_le_pow_right₀ one_le_two (le_trans (by decide) (grover L listed).2.2)
  rcases limited listed T g D with h | h
  · linarith [mul_le_mul_of_nonneg_left deep g.cast_nonneg, keySearch_le_sqrt cheap]
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt keySearch_nonneg]
    linarith [mul_le_mul_of_nonneg_right large (T.cast_nonneg.trans (steps_le : _ ≤ _ * γ))]

/-! ## Attackers -/

theorem accepts_eq {I : QuantumInterface} {In : Type} {M : QuantumProgram I In Unit}
    {E : ClassicalProgram I.toInterface In Unit} {_ : ∀ O x y, Decidable (E.run O x = y)}
    (same : ∀ O x y, M.prob O x y = if E.run O x = y then 1 else 0) : M.accepts = E.accepts := by
  funext O x
  simp only [QuantumProgram.accepts, ClassicalProgram.accepts, same, funext_iff, Unique.forall_iff]

/-- The cost `T` covers the classical queries and the fixed allowance. -/
def PaysForQueries (T : ℕ) (u : Usage) : Prop := 2 ^ 16 * (u.N + u.Nd) ≤ T ∧ 2 ^ 60 ≤ T

theorem paysForQueries (listed : L ∈ levels) {J : ℕ} (E : L.QuantumAttacker J) :
    PaysForQueries (L.T' E.classicalCost J) (usage E) := by
  rw [PaysForQueries, Level.T', classicalCost_eq E]
  generalize usage E = e
  rcases d_eq L listed with d | d | d <;> simp only [d, hashGates] <;> omega

variable {CT V In : Type} {d : ℕ} (E : QuantumProgram (queries L.code CT V hashGates d) In Unit)

theorem no_superpositions (noGates : E.gates = 0) : (usage E).Q = 0 ∧ (usage E).Δ = 0 := by
  obtain ⟨queries, rounds, -⟩ := usage_bounds E
  have : 150562 * (usage E).Q ≤ E.gates := queries
  omega

theorem fewQueries_classical (pays : PaysForQueries T (usage E)) (noGates : E.gates = 0) :
    FewQueries L (usage E) (T / 2 ^ L.shannon.lam) := by
  have cancel : (2 : ℝ) ^ L.shannon.lam * (T / 2 ^ L.shannon.lam) = T := by field_simp
  have none := (no_superpositions E noGates).1
  obtain ⟨queries, allowance⟩ := pays
  refine ⟨cancel.ge.trans' (by exact_mod_cast allowance), cancel.ge.trans' ?_, ?_⟩
  · exact_mod_cast (by omega : 2 ^ 15 * ((usage E).N + (usage E).Nd + (usage E).Q) ≤ T)
  · rw [none, Nat.cast_zero, mul_zero, mul_zero]
    positivity

theorem superpositions_le (gates : E.gates ≤ g) : (2 ^ 17 * (usage E).Q : ℝ) ≤ g := by
  exact_mod_cast ((Nat.mul_le_mul_right _ (by decide : 2 ^ 17 ≤ hashGates)).trans (usage_bounds E).1).trans gates

variable (listed : L ∈ levels) (gates : E.gates ≤ g) (depth : E.depth ≤ D)
include listed gates depth

/-- Equation (12.1). -/
theorem rounds_mul_gates_le : ((usage E).Δ * g : ℝ) ≤ 2 ^ 8 * (2 ^ L.shannon.lam * γ) := by
  obtain ⟨-, rounds, layers, -⟩ := usage_bounds E
  have deep : (2 ^ 6 * (usage E).Δ : ℝ) ≤ D := by
    exact_mod_cast ((Nat.mul_le_mul_right _ (by decide : 2 ^ 6 ≤ 194)).trans layers).trans depth
  have wide : (2 ^ 17 * (usage E).Δ : ℝ) ≤ g := le_trans (by gcongr) (superpositions_le E gates)
  rcases limited listed T g D with h | h
  · linarith [mul_le_mul_of_nonneg_right deep g.cast_nonneg]
  · linarith [mul_le_mul_of_nonneg_right wide g.cast_nonneg]

theorem fewQueries_quantum (pays : PaysForQueries T (usage E)) (deep : 2 ^ 40 ≤ D) (cheap : γ ≤ 1 / 4) :
    FewQueries L (usage E) √γ := by
  have work : (T : ℝ) ≤ 2 ^ L.shannon.lam * √γ := steps_le.trans (keySearch_le_sqrt cheap)
  have classical : (2 ^ 16 * ((usage E).N + (usage E).Nd) : ℝ) ≤ T := by exact_mod_cast pays.1
  have superposed := superpositions_le E gates
  refine ⟨work.trans' (by exact_mod_cast pays.2), ?_, ?_⟩
  · linarith [gates_le listed deep cheap, (g.cast_nonneg : (0 : ℝ) ≤ g)]
  · rw [Real.sq_sqrt keySearch_nonneg]
    linarith [mul_le_mul_of_nonneg_left superposed (usage E).Δ.cast_nonneg,
      rounds_mul_gates_le (T := T) E listed gates depth]

omit E gates depth in
/-- An attacker who cannot afford key search has a limited query depth. -/
theorem FewQueries.rounds_le {u : Usage} (few : FewQueries L u √γ) (rounds : u.Δ ≤ u.Q) (cheap : γ ≤ 1 / 4) :
    u.Δ ≤ maxRounds L := by
  have square : (2 : ℝ) ^ L.shannon.lam ≤ maxRounds L ^ 2 * 2 ^ 11 := by
    rw [maxRounds, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have product := few.rounds
  rw [Real.sq_sqrt keySearch_nonneg] at product
  refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith [le_maxRounds listed]) ?_
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.2 rounds : (_ : ℝ) ≤ _) u.Δ.cast_nonneg,
    mul_le_mul_of_nonneg_left cheap (by positivity : (0 : ℝ) ≤ 2 ^ L.shannon.lam)]

end EitherKEM.Numbers
