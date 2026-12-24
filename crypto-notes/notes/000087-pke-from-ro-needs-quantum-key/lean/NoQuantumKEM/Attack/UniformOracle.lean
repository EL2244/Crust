import NoQuantumKEM.Attack.Exchange
import NoQuantumKEM.Attack.Parameters
import NoQuantumKEM.Background.Outputs
import NoQuantumKEM.Blocks
import NoQuantumKEM.Reading.Heavy
import NoQuantumKEM.Walk
import Shared.Probability.Part
import Shared.Quantum.Queries.Search

/-!
# The attack when the oracle is uniform

Step 2 of Section 10. Eve runs the walk, and decrypts with the key and the oracle at which it ends. Bob used the real
oracle, but he has so little weight on the invented blocks that this hardly matters.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped Kronecker

variable {X Y Witness Key Ciphertext : Register} {p : Parameters} {v : ℝ}

/-- The oracle at which the walk ends, given its blocks `I` and their invented values. -/
abbrev finalOracle {J : ℕ} (block : X → Fin J) (U : X → Y) (outcome : Finset (Fin J) × (X → Y)) : X → Y :=
  fun x => if block x ∈ outcome.1 then outcome.2 x else U x

/-- There are blocks such that Bob has little weight on any `3 ε J` of them, even if these depend on the oracle. -/
theorem exists_unnoticed_blocks {w : (X → Y) → X → ℝ} (weights : AreQueryWeights p.n w)
    (light : ∀ x, (unif (X → Y)).ex (w · x) ≤ p.θ) :
    ∃ block : X → Fin p.J, ∀ outcome : (X → Y) → Law (Finset (Fin p.J) × (X → Y)),
      (unif (X → Y)).ex (fun U => (outcome U).ex fun o => (o.1.card : ℝ)) ≤ 3 * p.ε * p.J →
      (unif (X → Y)).ex (fun U => (outcome U).ex fun o => changedWeight (w U) U (finalOracle block U o)) ≤
        16 * p.ε * p.n := by
  classical
  obtain ⟨block, rare⟩ := weights.exists_blocks p.one_le_n p.seven_le_J light
  refine ⟨block, fun outcome few => ?_⟩
  have := p.J_pos
  have rare := rare.trans ((div_le_iff₀' p.J_pos).2 p.one_le_J_mul_ε)
  have share : (0 : ℝ) ≤ 5 * (p.n / p.J) := by positivity
  refine ((unif (X → Y)).ex_mono fun U => (outcome U).ex_mono fun o => weights.changedWeight_le block share (I := o.1)
    (G := U) (G' := finalOracle block U o) fun x real => (ite_eq_right real).symm).trans ?_
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, ← Law.pr_eq]
  calc _ ≤ 5 * (p.n / p.J) * (3 * p.ε * p.J) + p.n * p.ε :=
        add_le_add (mul_le_mul_of_nonneg_left few share) (mul_le_mul_of_nonneg_left rare p.n_pos.le)
    _ = _ := by field_simp; ring

/-- Replacing some values of a uniform oracle by fresh ones leaves it uniform. -/
theorem ex_ex_splice (B : X → Prop) [DecidablePred B] (f : (X → Y) → ℝ) :
    (unif (X → Y)).ex (fun U => (unif (X → Y)).ex fun G => f fun x => if B x then G x else U x) =
      (unif (X → Y)).ex f := by
  simpa only [ex_unif_pair] using ex_unif_comp (law_piecewise (K := fun _ : X => Y) B) f

namespace Exchange
variable [AddCommGroup Y] (E : Exchange X Y Witness Key Ciphertext p.n)

/-- With the oracle `G`, some secret key decrypts with probability at least `v`. -/
def HasKey (v : ℝ) (G : X → Y) : Prop := ∃ τ, IsDensity τ ∧ v ≤ E.decrypts G G τ

/-- If a fraction `2⁻ᵏ` of the oracles have a key that decrypts with probability `v`, and Bob has no heavy point, then
Eve decrypts nearly that often for a uniform oracle. -/
theorem exists_decoder (short : Fintype.card Witness ≤ 2 ^ p.k) (light : ∀ x, (unif (X → Y)).ex (E.weight · x) ≤ p.θ)
    (keys : 1 / 2 ^ p.k ≤ (unif (X → Y)).pr (E.HasKey v)) :
    ∃ eve : (X → Y) → Op Ciphertext → Op Key,
      Costs eve p.quantumQueries ∧ v - 2 * p.δ ≤ (unif (X → Y)).ex fun U => agreement (E.bob U) (eve U) := by
  -- Run the walk with the test, on blocks that Bob does not notice.
  obtain ⟨test, test_queries, passes⟩ := E.exists_test
  obtain ⟨block, unnoticed⟩ := exists_unnoticed_blocks E.areQueryWeights light
  obtain ⟨A, queries, few, works⟩ := walk X Y Witness test p.n p.k p.J p.ε v block p.one_le_n test_queries
    p.one_le_k short p.ε_pos (by linarith [p.ε_le, p.δ_le_one]) p.le_J (by simp only [passes]; exact keys)
  -- Decrypt with its key and its oracle.
  refine ⟨fun U c => ∑ o, E.alice (finalOracle block U o) (stateWith A (standardOracle U) o ⊗ₖ c),
    (((stateCosts_run A).prepend.map (isChannel_submatrix (Equiv.prodAssoc _ _ _).symm)).bind
      fun o : Finset (Fin p.J) × (X → Y) => E.costs_alice.splice (block · ∈ o.1) o.2).mono
        (Nat.add_le_add_right queries _), ?_⟩
  -- Let `μ` be the distribution of the oracle and the walk's classical outcome, and `τ` the key given both.
  choose τ density scaled using fun U : X → Y => exists_stateWith_eq A (isUnitary_standardOracle U)
  let μ := (unif (X → Y)).bind fun U => (lawOf A (isUnitary_standardOracle U)).map (U, ·)
  have ex_μ (f) : μ.ex f =
      (unif (X → Y)).ex fun U => ∑ I, ∑ G, probOf A (standardOracle U) (I, G) * f (U, I, G) := by
    simp only [μ, Law.ex_bind, Law.ex_map, ex_lawOf, Fintype.sum_prod_type]
  have weight : μ.ex (fun ω => changedWeight (E.weight ω.1) ω.1 (finalOracle block ω.1 ω.2)) ≤ 16 * p.ε * p.n :=
    unnoticed (fun U => lawOf A (isUnitary_standardOracle U)) <| by
      simpa only [ex_lawOf, Fintype.sum_prod_type] using few
  have small : √(μ.ex fun ω => p.n * changedWeight (E.weight ω.1) ω.1 (finalOracle block ω.1 ω.2)) ≤ p.δ / 2 := by
    have := p.n_pos
    rw [Law.ex_const_mul, ← Real.sqrt_sq (half_pos p.δ_pos).le]
    exact Real.sqrt_le_sqrt <| (mul_le_mul_of_nonneg_left weight p.n_pos.le).trans_eq <| by
      rw [Parameters.ε]; field_simp; ring
  have hybrid := (abs_le.1 <| abs_ex_sub_le_mul_sqrt μ zero_le_two
    (fun ω => mul_nonneg p.n_pos.le (changedWeight_nonneg (E.areQueryWeights.nonneg ω.1) _ _))
    fun ω => E.abs_decrypts_sub_le (density ω.1 ω.2) ω.1 (finalOracle block ω.1 ω.2)).1
  simp only [ex_μ] at hybrid small
  simp only [passes, scaled, decrypts_smul] at works
  calc v - 2 * p.δ ≤ (unif (X → Y)).ex fun U =>
        ∑ o, E.decrypts U (finalOracle block U o) (stateWith A (standardOracle U) o) := by
        simp only [scaled, decrypts_smul, Fintype.sum_prod_type]
        linarith [p.ε_le, p.δ_pos]
    _ = _ := by simp only [agreement_sum, decrypts]

/-- **Step 2 of Section 10.** The same holds for a uniform extension of a table that contains all heavy points. -/
theorem exists_decoder_given (short : Fintype.card Witness ≤ 2 ^ p.k) {D : Table X Y} (light : IsLight E.weight p.θ D)
    (keys : 1 / 2 ^ p.k ≤ (unif (X → Y)).pr fun U => E.HasKey v (reprogram D U)) :
    ∃ eve : (X → Y) → Op Ciphertext → Op Key, Costs eve p.quantumQueries ∧
      v - 2 * p.δ ≤ (unif (X → Y)).ex fun U => agreement (E.bob (reprogram D U)) (eve (reprogram D U)) := by
  have light (x : X) : (unif (X → Y)).ex (E.freeWeight D · x) ≤ p.θ := by
    by_cases free : D x = none
    · simpa only [freeWeight, ite_eq_left free] using light x free
    · simpa only [freeWeight, ite_eq_right free, Law.ex_const] using p.θ_pos.le
  obtain ⟨eve, costs, success⟩ := (E.given D).exists_decoder short light keys
  -- This decoder expects uniform values at the points of `D` too, so Eve makes some up.
  refine ⟨_, Costs.mix (unif (X → Y)) fun G => costs.splice (fun x => (D x).isSome) G, success.trans_eq ?_⟩
  rw [← ex_ex_splice fun x => (D x).isSome]
  simp only [agreement_averageState]
  refine Law.ex_congr _ fun U => Law.ex_congr _ fun G => congrArg₂ (fun G G' => agreement (E.bob G) (eve G')) ?_ ?_ <;>
    exact funext fun x => by cases value : D x <;> simp [reprogram, value]

end Exchange

end NoQuantumKEM
