import LargeCoefficients.Separation
import LargeCoefficients.RealCircuits
import LargeCoefficients.Explicit
import Shared.Complexity.PolyTime.Search.Numbering
import Shared.Complexity.Boolean.Compose
/-!
# The theorems

The `i`-th member of each family comes from the standard game with `w = i + 2`. What remains is to number its variables,
and to express `w` and `k` by the size.
-/
namespace LargeCoefficients
open ProofSystems CuttingPlanes Complexity Filter Game

theorem eventually_shift {P : ℕ → Prop} (h : ∀ᶠ w in atTop, P w) : ∀ᶠ i in atTop, P (i + 2) :=
  (tendsto_add_atTop_nat 2).eventually h

theorem two_rpow_le {x : ℝ} {t n : ℕ} (hx : x ≤ t) (hn : 2 ^ t ≤ n) : (2 : ℝ) ^ x ≤ n :=
  (Real.rpow_le_rpow_of_exponent_le one_le_two hx).trans (by exact_mod_cast hn)

theorem le_two_rpow {x : ℝ} {t n : ℕ} (hx : t ≤ x) (hn : n ≤ 2 ^ t) : n ≤ (2 : ℝ) ^ x :=
  le_trans (by exact_mod_cast hn) (Real.rpow_le_rpow_of_exponent_le one_le_two hx)

theorem two_pow_sub_le (w : ℕ) : 2 ^ (w - 4) ≤ 2 ^ (w - 3) := Nat.pow_le_pow_right two_pos (by omega)

theorem uniform_family : Game.Uniform enc fun i : ℕ => standard (i + 2) := uniform_standard (by polytime)

/-! ## Cutting planes -/

/-- The formulas `Ψ_w`, with their variables numbered. -/
theorem exists_family :
    ∃ (n : ℕ → ℕ) (Φ : ∀ i, CNF (Fin (n i))), ExplicitCNFs Φ ∧ ∀ᶠ i in atTop, Separates (i + 2) (Φ i) := by
  have listed := uniform_family.variables
  have formula := uniform_family.formula
  obtain ⟨number, computed, -⟩ := listed.exists_equivFin
  refine ⟨_, fun i => rename (number i) (standard (i + 2)).formula, ⟨fun i => ?_, by polytime, ?_⟩,
    (eventually_shift standard_separates).mono fun i h => h.rename _⟩
  · have := (aboutTenthPower_m i).le.trans m_le_length
    rw [length_rename]; omega
  · exact (ptime_rename computed formula).polyTime

/-- **Theorem 1.1.** -/
theorem cutting_planes_separation : CuttingPlanesSeparation := by
  obtain ⟨n, Φ, explicit, separates⟩ := exists_family
  refine ⟨n, fun i => (standard (i + 2)).k, Φ, 10500, explicit, fun ε pos => ?_⟩
  filter_upwards [separates, eventually_shift (rpow_le_sub pos), eventually_shift (le_rpow 8 1 pos)] with i h lower upper
  obtain ⟨lines, valid, small, length⟩ := h.short
  have vars : n i ≤ 10500 * (Φ i).length := by have := h.vars; rw [Fintype.card_fin] at this; omega
  refine ⟨h.width, valid.sound, by exact_mod_cast vars, (lower _ h.size).trans ?_, le_trans ?_ (upper _ h.size),
    ⟨lines, valid, small.mono (pow_le_pow_right₀ one_le_two (by omega)), by exact_mod_cast length⟩,
    fun lines valid small => ?_⟩
  · exact Nat.cast_le.2 ((Nat.sub_le ..).trans (standard_w_le_k (w := i + 2) (by omega)))
  · exact Nat.cast_le.2 (standard_k.trans (by ring)).le
  · exact two_rpow_le (lower _ h.size) ((two_pow_sub_le _).trans (h.long lines (valid.elim (·.semantic) id) small).le)

/-- Coefficients below `2 ^ (w - 4)`, and so all polynomially bounded ones, are small enough for the lower bound. -/
theorem Separates.long_of_le {i n B : ℕ} {Φ : CNF (Fin n)} {lines} (h : Separates (i + 2) Φ)
    (valid : Refutation Φ lines ∨ SemanticRefutation Φ lines) (small : CoefficientsBelow lines B)
    (le : B ≤ 2 ^ (i + 2 - 4)) : 2 ^ (i + 2 - 4) < lines.length := by
  refine (two_pow_sub_le _).trans_lt (h.long lines (valid.elim (·.semantic) id) (small.mono (le_two_rpow ?_ le)))
  have := le_mul_lg (w := i + 2) (by omega)
  rw [le_div_iff₀ three_pos, standard_k]
  norm_cast; omega

/-- **The abstract, and Section 2.6.** -/
theorem polynomial_coefficients : PolynomialCoefficients := by
  obtain ⟨n, Φ, explicit, separates⟩ := exists_family
  refine ⟨n, Φ, 10500, explicit, fun d ε pos => ?_⟩
  -- The bound `(1500 m) ^ (75 k)` of `Separates.tight` is at most `2 ^ (1570 λ · 600 w λ)`.
  filter_upwards [separates, eventually_shift (rpow_le_sub pos), eventually_shift (le_rpow (1570 * 600) 2 pos),
    eventually_shift (poly_le_two_pow 1 d)] with i h lower upper poly
  have vars : n i ≤ 10500 * (Φ i).length := by have := h.vars; rw [Fintype.card_fin] at this; omega
  refine ⟨h.width, by exact_mod_cast vars, h.short.imp fun _ h => ⟨h.1, by exact_mod_cast h.2.2⟩, fun lines valid small => ?_,
    h.tight.imp fun _ ⟨valid, small, right, length⟩ =>
      ⟨valid, small, right.mono (by norm_cast; omega), le_two_rpow (upper _ h.size) ?_⟩⟩
  · exact two_rpow_le (lower _ h.size) (h.long_of_le valid (by simpa using small) (poly _ h.size)).le
  · grw [length, h.size.mul_le (by omega), ← pow_mul, standard_k]
    exact Nat.pow_le_pow_right two_pos (le_of_eq (by ring))

/-- **CP\* does not polynomially simulate cutting planes.** -/
theorem no_simulation : NoSimulation := by
  intro ⟨d, simulate⟩
  obtain ⟨n, Φ, -, separates⟩ := exists_family
  obtain ⟨i, h, poly⟩ := (separates.and (eventually_shift (poly_le_two_pow 11000 ((d + 2) * d)))).exists
  obtain ⟨lines, valid, numbers, length⟩ := h.short
  obtain ⟨small, valid, short, coefficients⟩ := simulate _ _ lines _ h.width valid numbers
  -- The simulation of the short refutation has polynomial length, hence polynomial coefficients, hence exponential length.
  have vars := h.vars
  have nonempty := h.size.le
  have bits : (standard (i + 2)).k ≤ 8 * (Φ i).length := standard_k.trans_le <| Nat.mul_le_mul_left 8 <|
    ((Nat.mul_le_mul_left _ (lg_le _)).trans_eq (sq _).symm).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h.size.lower)
  specialize poly _ h.size
  rw [Fintype.card_fin] at vars
  generalize hA : 11000 * (Φ i).length = A at poly
  generalize hS : n i + (Φ i).length + lines.length + 5 * (standard (i + 2)).k + 2 = size at short coefficients
  replace short : small.length ≤ A ^ d := short.trans (Nat.pow_le_pow_left (by omega) d)
  have total : size + small.length ≤ A ^ (d + 2) := calc
    _ ≤ A ^ 1 + A ^ d := by rw [pow_one]; omega
    _ ≤ A ^ (d + 1) + A ^ (d + 1) := by gcongr <;> omega
    _ ≤ _ := by rw [← mul_two, pow_succ _ (d + 1)]; gcongr; omega
  refine (h.long_of_le (B := (size + small.length) ^ d) valid (by exact_mod_cast coefficients) ?_).not_ge ?_
  · grw [total, ← pow_mul, poly]
  · grw [short, ← poly]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ (by omega))

/-! ## Monotone circuits -/

/-- **Proposition 5.6.** -/
theorem game_circuits : GameCircuits := by
  refine ⟨6, fun ε pos => ?_⟩
  filter_upwards [rpow_le_sub pos, poly_le_two_pow 2 1, eventually_ge_atTop 160] with w lower poly large
  obtain ⟨i, rfl⟩ : ∃ i, w = i + 2 := ⟨w - 2, by omega⟩
  have size := aboutTenthPower_m i
  have adm := standard_admissible large
  have values {r : ℕ} (h : r ≤ 2 ^ ((standard (i + 2)).k / 2)) := (Nat.cast_le.2 h).trans (standard_le_R large)
  refine ⟨exists_minMaxPlusCircuit _, fun wires circuit few => ?_, fun s circuit => two_rpow_le (lower _ size) ?_⟩
  · have many := large_circuit adm circuit fun g hg => values (few g hg)
    exact ⟨many, two_rpow_le (lower _ size) ((two_pow_sub_le _).trans many.le)⟩
  · have w_le_k : i + 2 ≤ (standard (i + 2)).k := standard_w_le_k (by omega)
    have many := large_boolean_circuit adm (values (r := 2) (Nat.le_self_pow (by omega) 2)) circuit
    have inputs := poly _ size
    have := size.le
    rw [standard_w, show i + 2 - 3 = i + 2 - 4 + 1 by omega, pow_succ] at many
    rw [pow_one] at inputs
    omega

/-- **The winner of the game is an explicit monotone function.** -/
theorem game_explicit : GameExplicit := by
  have listed := uniform_family.inputBits
  obtain ⟨order, computed⟩ := listed.exists_equiv (.fin (.natCard listed)) fun _ => (Nat.card_fin _).symm
  refine ⟨fun _ => win_monotone, order, PTime.polyTime computed, fun i => ?_, (PTime.natCard listed).polyTime, PTime.polyTime ?_⟩
  · exact (Nat.le_add_right i 2).trans (aboutTenthPower_m i).le
  · have game : Game.Uniform enc fun x : Σ i, Fin (standard (i + 2)).m → Bool => standard (x.1 + 2) :=
      uniform_standard (by polytime)
    have := game.inputBits
    have := (computed.pull (e' := enc) (fun x : Σ i, Fin (standard (i + 2)).m → Bool => x.1)
      (show PTime _ _ by polytime)).unlam
    exact game.win (by polytime)

/-- **Theorem 1.2.** -/
theorem circuit_separation : CircuitSeparation := by
  obtain ⟨-, order, -, explicit⟩ := game_explicit
  obtain ⟨C, circuits⟩ := game_circuits
  refine ⟨_, _, C + 1, explicit, fun ε pos => ?_⟩
  filter_upwards [eventually_shift (circuits ε pos), eventually_ge_atTop 1] with i ⟨⟨wires, circuit, size⟩, _, boolean⟩ one
  have real := circuit.monotoneReal.rename (order i)
  refine ⟨real.monotone, ⟨_, real, ?_⟩, fun s h => boolean s (by simpa using h.rename (order i).symm)⟩
  rw [List.length_map, List.length_cons, add_one_mul]
  exact add_le_add size (one.trans (explicit.1 i))

end LargeCoefficients
