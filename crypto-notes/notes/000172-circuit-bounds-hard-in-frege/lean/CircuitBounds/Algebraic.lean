import CircuitBounds.Algebraic.Decoys
import CircuitBounds.Algebraic.Logarithms
import CircuitBounds.Algebraic.SecondKey
import CircuitBounds.Seeded
/-!
# Sum-of-squares and polynomial calculus (Section 13)

The circuit computes an inner product `⟨a_α, x⟩` and hides the gates that depend on `x` among decoys. It has two keys.
Fixing the first kills the monomials of the refutation that touch many of these gates (`Algebraic/Decoys.lean`). The
second generates the vectors `a_α`, and is chosen to suit the monomials that survive (`Algebraic/SecondKey.lean`). These
cannot tell that the equations `⟨a_α, x⟩ = f(α)` have no solution (`Algebraic/LinearBluff.lean`).

The constants differ from the paper's, and resolution is treated directly instead of through its simulation.
-/
noncomputable section
namespace CircuitBounds
open ProofSystems Filter Algebraic

namespace Algebraic
variable {V : Type} {Φ : CNF V} {n w : ℕ}

/-- Any `S` monomials can be fooled by linear equations modulo `p`. -/
def CanBluff (p : ℕ) [Fact p.Prime] (Φ : CNF V) (S : ℕ) : Prop :=
  ∀ 𝓜 : Finset (Monomial V), 𝓜.card ≤ S → ∀ {K : Type} [Field K] {ψ : AddChar (ZMod p) K}, Separates ψ →
    ∃ N, Nonempty (LinearBluff ψ (Fin N) Φ 𝓜)

/-- Equations modulo 2 fool every system but polynomial calculus in characteristic 2, which is fooled modulo 3. -/
theorem needsAlgebraicSize_of_canBluff [DecidableEq V] {S : ℕ} (two : CanBluff 2 Φ (2 * S)) (three : CanBluff 3 Φ (2 * S)) :
    NeedsAlgebraicSize Φ S := by
  obtain ⟨_, real⟩ := exists_separates_real
  refine ⟨fun R => ?_, fun K _ lines refutation => ?_, fun lines refutation => ?_⟩ <;>
    refine Nat.cast_le.2 (not_lt.1 fun short => ?_)
  · obtain ⟨𝓜, few, impossible⟩ := no_pseudoExpectation R
    obtain ⟨_, ⟨bluff⟩⟩ := two 𝓜 (by omega) real
    exact impossible _ bluff.pseudoExpectation
  · obtain ⟨p, _, char, canBluff⟩ : ∃ (p : ℕ) (_ : Fact p.Prime), (p : K) ≠ 0 ∧ CanBluff p Φ (2 * S) := by
      by_cases char : (2 : K) = 0
      · exact ⟨3, inferInstance, fun e => one_ne_zero (α := K) (by linear_combination e - char), three⟩
      · exact ⟨2, inferInstance, char, two⟩
    obtain ⟨K', _, ι, _, separates⟩ := exists_separates_extension p char
    obtain ⟨𝓜, few, impossible⟩ := no_pseudoIdeal_of_polynomialCalculus ι refutation
    obtain ⟨_, ⟨bluff⟩⟩ := canBluff 𝓜 (by omega) separates
    exact impossible _ bluff.pseudoIdeal
  · obtain ⟨𝓜, few, impossible⟩ := no_pseudoIdeal_of_resolution (K := ℝ) refutation
    obtain ⟨_, ⟨bluff⟩⟩ := two 𝓜 (by omega) real
    exact impossible _ bluff.pseudoIdeal

/-- **Step 1** in the proof of Proposition 13.5. By a union bound, one value of the first key gives all monomials of a short
refutation a low degree. The number 44 is such that `(15/16) ^ 44 < 1/12`. -/
theorem exists_first_key {U U' : SeededCircuit n} {B : Finset (Fin U.size)} {f : Input n → Bool} {d : ℕ} (pos : 0 < w)
    {μ : Law (Projection U'.Var U.Var)} (reduces : ∀ ρ ∈ μ.support, Projection.Reduces ρ (U'.tau f) (U.tau f))
    (likely : ∀ m : Term U'.Var, (μ.pr fun ρ => ¬DegreeBelow U B d fun y => m.Holds (ρ.values y)) ≤ 3 * (15 / 16) ^ (44 * w))
    (embeds : (Constraints.ofCNF Φ).ReducesTo (U'.tau f)) {𝓜 : Finset (Monomial V)} (few : 𝓜.card ≤ 2 * 2 ^ w) :
    ∃ ρ : Projection V U.Var, ρ.Reduces (.ofCNF Φ) (U.tau f) ∧ ∀ m ∈ 𝓜, DegreeBelow U B d fun y => m.Holds (ρ.values y) := by
  obtain ⟨ρ₀, embeds⟩ := embeds
  let term (m : Monomial V) : Term U'.Var := m.toList.map fun l => (ρ₀ l.1).is l.2
  have holds (m y) : (term m).Holds y ↔ m.Holds (ρ₀.values y) := by
    simp only [term, Term.Holds, List.forall_mem_map, Finset.mem_toList, Atom.eval_is, beq_iff_eq]; rfl
  have union := μ.pr_exists_mem_le_card_mul 𝓜 fun m _ => likely (term m)
  obtain ⟨ρ, mem, low⟩ := μ.exists_not_of_pr_lt_one <| union.trans_lt <| calc
    (𝓜.card * (3 * (15 / 16) ^ (44 * w)) : ℝ) ≤ 2 * 2 ^ w * (3 * (15 / 16) ^ (44 * w)) := by gcongr; exact_mod_cast few
    _ = 6 * (2 * (15 / 16) ^ 44) ^ w := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ 6 * (2 * (15 / 16) ^ 44) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) (by norm_num) pos.ne') (by norm_num)
    _ < 1 := by norm_num
  refine ⟨ρ₀.trans ρ, embeds.trans (reduces ρ mem), fun m hm => ?_⟩
  simpa only [holds, Projection.values_trans] using not_not.1 fun high => low ⟨m, hm, high⟩

/-- **Proposition 13.5.** A circuit of size `O(w Λ(w))`, the same for every `f`, can bluff against `2 ^ (w + 1)`
monomials. -/
theorem exists_bluffing_circuit (p : ℕ) [Fact p.Prime] : ∃ C : ℝ, 0 < C ∧ ∀ n w : ℕ, 4 ≤ w → n ≤ w →
    ∃ U' : SeededCircuit n, U'.size ≤ C * (w * Λ w) ∧
      ∀ f {V : Type} {Φ : CNF V}, (Constraints.ofCNF Φ).ReducesTo (U'.tau f) → CanBluff p Φ (2 * 2 ^ w) := by
  obtain ⟨C₁, pos₁, generator⟩ := exists_small_bias p
  obtain ⟨C₂, pos₂, decoys⟩ := decoy_lemma
  let c := (2 * stageSize (ZMod p) + 1) * 34000
  refine ⟨C₂ * (C₁ + 2) * (c * (c + 2) ^ 3), by positivity, fun n w large inputs => ?_⟩
  -- The inner product has `N` stages, and the decoys need a generator with `N'` outputs.
  -- The degree will be below `12 * 44 w + 1`, and Step 2 needs a little over 32 times as many stages.
  let N := 17000 * w
  let N' := c * w
  have room : (2 * stageSize (ZMod p) + 1) * N * 2 = N' := by simp only [N, N', c]; ring
  have longer : N ≤ N' := Nat.mul_le_mul_right w (by omega)
  obtain ⟨Key, _, _, G, size, bias, small, built⟩ := generator n N (by omega) (by omega)
  obtain ⟨U, B, run, sizeU, sizeB, closed, circuit⟩ := exists_innerProduct G (by omega) built
  obtain ⟨U', sizeU', projection⟩ := decoys (N := N') (w := 44 * w) U B closed (by omega) (by omega) (by omega) (by omega)
  refine ⟨U', ?_, fun f V Φ embeds 𝓜 few K _ ψ separates => ?_⟩
  · have large' : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
    have le : (N : ℝ) ≤ N' := by exact_mod_cast longer
    have first : (N * Λ N : ℝ) ≤ N' * Λ N' :=
      mul_le_mul le (Λ_le_Λ large' le) (by linarith [one_le_Λ large']) (by positivity)
    have stages : (N' : ℝ) ≤ N' * Λ N' := le_mul_of_one_le_right (by positivity) (one_le_Λ (large'.trans le))
    have total : (U.size : ℝ) ≤ size + N' := by exact_mod_cast (by omega : U.size ≤ size + N')
    have scale := Λ_mul_le (c := c) (x := w) (by exact_mod_cast (by omega : 1 ≤ c)) (by exact_mod_cast large)
    calc (U'.size : ℝ) ≤ C₂ * ((C₁ + 2) * (N' * Λ N')) := sizeU'.trans (mul_le_mul_of_nonneg_left (by nlinarith) pos₂.le)
      _ ≤ C₂ * ((C₁ + 2) * (c * w * ((c + 2) ^ 3 * Λ w))) := by rw [Nat.cast_mul c w]; gcongr
      _ = _ := by ring
  · obtain ⟨μ, reduces, likely⟩ := projection f
    obtain ⟨ρ, reduces, low⟩ := exists_first_key (by omega) reduces likely embeds few
    refine ⟨N, exists_linearBluff separates bias circuit (by omega) reduces (few.trans_lt ?_) low⟩
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right one_lt_two (by omega)

end Algebraic

theorem NeedsAlgebraicSize.mono {V : Type} [DecidableEq V] {Φ : CNF V} {S S' : ℝ} (h : NeedsAlgebraicSize Φ S)
    (le : S' ≤ S) : NeedsAlgebraicSize Φ S' :=
  ⟨fun R => le.trans (h.sumOfSquares R), fun K _ lines R => le.trans (h.polynomialCalculus K lines R),
    fun lines R => le.trans (h.resolution lines R)⟩

/-- To rule out `C w Λ(w)` gates takes size `2 ^ w`. -/
theorem algebraic_size_of_encoding : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n s w : ℕ}, 4 ≤ w → n ≤ w → C * (w * Λ w) ≤ s →
    ∀ {f : Input n → Bool} {V : Type} [DecidableEq V] {Φ : CNF V}, IsEncoding Φ s f → NeedsAlgebraicSize Φ (2 ^ w) := by
  obtain ⟨C₂, pos₂, two⟩ := exists_bluffing_circuit 2
  obtain ⟨C₃, pos₃, three⟩ := exists_bluffing_circuit 3
  refine ⟨C₂ + C₃ + 1, by linarith, fun {n s w} large inputs fits f V _ Φ encoding => ?_⟩
  obtain ⟨U₂, size₂, bluff₂⟩ := two n w large inputs
  obtain ⟨U₃, size₃, bluff₃⟩ := three n w large inputs
  have : (0 : ℝ) ≤ w * Λ w := mul_nonneg w.cast_nonneg (zero_le_one.trans (one_le_Λ (by exact_mod_cast large)))
  have fits₂ : (U₂.size : ℝ) ≤ s := by nlinarith
  have fits₃ : (U₃.size : ℝ) ≤ s := by nlinarith
  exact_mod_cast needsAlgebraicSize_of_canBluff (bluff₂ f (encoding U₂ (Nat.cast_le.1 fits₂)))
    (bluff₃ f (encoding U₃ (Nat.cast_le.1 fits₃)))

/-- **Theorem 1.2, for every encoding.** -/
theorem algebraic_lower_bound_of_encoding : ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 4 ≤ n → C * n * Λ n ≤ s →
    ∀ (f : Input n → Bool) {V : Type} [DecidableEq V] {Φ : CNF V}, IsEncoding Φ s f →
      NeedsAlgebraicSize Φ (2 ^ (s / (C * Λ s))) := by
  obtain ⟨C, one_le, hard⟩ := algebraic_size_of_encoding
  refine ⟨2 * C, by linarith, fun n s large fits f V _ Φ encoding => ?_⟩
  have large' : (4 : ℝ) ≤ n := by exact_mod_cast large
  have base : (4 : ℝ) ≤ n * Λ n := by nlinarith [one_le_Λ large']
  have logs := one_le_Λ (x := s) (by nlinarith)
  set x := s / (2 * C * Λ s) with hx
  have solved : 2 * x * (C * Λ s) = s := by rw [hx]; field_simp
  -- Round the exponent up to an integer `w ≥ n`.
  obtain ⟨w, inputs, le, fits⟩ : ∃ w : ℕ, n ≤ w ∧ x ≤ w ∧ C * (w * Λ w) ≤ s := by
    obtain le | lt := le_or_gt x n
    · exact ⟨n, le_rfl, le, by nlinarith⟩
    have lower := Nat.le_ceil x
    have upper : ⌈x⌉₊ ≤ 2 * x := Nat.ceil_le_two_mul (by linarith)
    have : 2 * x ≤ s := (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le one_le logs)).trans solved.le
    have product : ⌈x⌉₊ * Λ ⌈x⌉₊ ≤ 2 * x * Λ s :=
      mul_le_mul upper (Λ_le_Λ (by linarith) (by linarith)) (zero_le_one.trans (one_le_Λ (by linarith))) (by linarith)
    exact ⟨⌈x⌉₊, Nat.cast_le.1 (lt.le.trans lower), lower,
      by linarith [mul_le_mul_of_nonneg_left product (by linarith : 0 ≤ C)]⟩
  refine (hard (large.trans inputs) inputs fits encoding).mono ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two le

/-- A lower bound of `n log³ n` gates has no short proof, in any encoding. Take `w = (k + 1) n`. -/
theorem no_short_algebraic_proofs_of_encoding (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, n * Real.logb 2 n ^ 3 ≤ s →
    ∀ (f : Input n → Bool) {V : Type} [DecidableEq V] {Φ : CNF V}, IsEncoding Φ s f →
      NeedsAlgebraicSize Φ ((2 ^ n) ^ k) := by
  obtain ⟨C, one_le, hard⟩ := algebraic_size_of_encoding
  have pos : 0 < C := by linarith
  filter_upwards [eventually_ge_atTop 4, eventually_mul_Λ_le (C * (k + 1) * (k + 1 + 2) ^ 3)]
    with n large slow s fits f V _ Φ encoding
  have inputs : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left n k.succ_pos
  refine (hard (large.trans inputs) inputs ?_ encoding).mono ?_
  · have scale := Λ_mul_le (c := k + 1) (x := n) (by simp) (by exact_mod_cast large)
    push_cast
    calc _ ≤ C * ((k + 1) * n * ((k + 1 + 2) ^ 3 * Λ n)) := by gcongr
      _ = n * (C * (k + 1) * (k + 1 + 2) ^ 3 * Λ n) := by ring
      _ ≤ s := (mul_le_mul_of_nonneg_left slow n.cast_nonneg).trans fits
  · rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by nlinarith)

end CircuitBounds
