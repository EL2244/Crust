import EitherKEM.Combiner
import EitherKEM.Companions.Statements
import EitherKEM.Numbers.Resources
/-!
# From decoding

The combiner turns the attacker into one on ShannonKEM. Her allowance of `d` for each ciphertext pays for running the
LWE component, so ShannonKEM's theorems apply at almost the same cost.
-/
noncomputable section
namespace EitherKEM.Numbers
open ShannonKEM.KEM
variable {L : Level} (listed : L ∈ levels) {W : AssumedCosts} (assumed : W ∈ L.assumed) {exposed : Set Part}
  (X : L.Implementation) {J : ℕ} (few : J ≤ W.ciphertexts) (E : L.QuantumAttacker J)
include listed assumed few

/-- **From decoding, classical.** -/
theorem classical_from_decoding (shannonKEM : Companions.ClassicalBound) (noGates : E.gates = 0)
    (hard : L.decoding.IsHard (2 ^ W.decoding)) (secret : .shannon ∉ exposed) :
    X.advantage exposed E.accepts ≤ L.T' E.classicalCost J / 2 ^ L.shannon.lam := by
  have most := few.trans (assumed_le L listed W assumed).1
  obtain ⟨B, stages, combiner⟩ :=
    reduces_to_shannonKEM L listed X exposed secret J most E (2 ^ 14) (by decide) (L.d / 8)
  obtain ⟨C, cost, same⟩ := exists_classical_of_quantum B (Nat.le_zero.1 (stages.rest.2.2.2.1.trans noGates.le))
  have cheap : C.cost + 2 ^ 58 ≤ L.T' E.classicalCost J := by
    obtain ⟨steps, hashes, decapsulations, -⟩ := stages
    rw [classicalCost_eq B] at cost
    rw [Level.T', classicalCost_eq E]
    generalize usage B = b at *
    generalize usage E = e at *
    rcases d_eq L listed with d | d | d <;> simp only [d, hashGates] at steps hashes cost ⊢ <;> omega
  have component : X.shannon.advantage (h := 2 ^ 14) (d := L.d / 8) B.accepts ≤
      0.45 * (L.T' E.classicalCost J / 2 ^ L.shannon.lam) := by
    rw [accepts_eq same]
    exact (shannonKEM L listed W assumed hard X.shannon J few C).trans (by gcongr)
  have small := fewQueries_classical E (paysForQueries listed E) noGates
  linarith [small.combinerError_le listed most (δ₁_le listed), small.nonneg]

/-- **From decoding, quantum.** -/
theorem quantum_from_decoding (shannonKEM : Companions.QuantumBound) {D : ℕ} (deep : 2 ^ 40 ≤ D) (depth : E.depth ≤ D)
    (hard : W.codes.Assumption W.margin D) (secret : .shannon ∉ exposed) :
    let γ := L.shannon.keySearch (L.T' E.classicalCost J) E.gates D
    γ ≤ 1 / 4 → X.advantage exposed E.accepts ≤ 2.1 * √γ := by
  intro γ cheap
  have most := few.trans (assumed_le L listed W assumed).1
  obtain ⟨B, stages, combiner⟩ := reduces_to_shannonKEM L listed X exposed secret J most E hashGates le_rfl L.shannon.d
  obtain ⟨steps, hashes, decapsulations, -, -, gates, layers⟩ := stages
  have work : B.classicalCost + L.shannon.d * J ≤ E.classicalCost + L.d * J + 2 ^ 56 + 2 ^ 49 := by
    rw [classicalCost_eq E, classicalCost_eq B]
    generalize usage B = b at *
    generalize usage E = e at *
    rw [shannon_d_eq L listed]
    rcases d_eq L listed with d | d | d <;> simp only [d, hashGates] at steps ⊢ <;> omega
  have shallow : QuantumLevel.D' (L := L.shannon) B ≤ D := max_le (layers.trans depth) deep
  have search : QuantumLevel.γ' (L := L.shannon) B ≤ 1.07 * γ := keySearch_le_mul (by norm_num)
    (by
      have := (Nat.cast_le (α := ℝ)).2 work
      push_cast [QuantumLevel.T', Level.T'] at this ⊢
      linarith [(by positivity : (0 : ℝ) ≤ E.classicalCost + L.d * J)]) gates shallow
  have assumption : W.codes.Assumption W.margin (QuantumLevel.D' (L := L.shannon) B) :=
    fun p mem M within => hard p mem M (within.trans (by gcongr))
  have component := shannonKEM L listed W assumed X.shannon J few B assumption (by linarith)
  have root : √(QuantumLevel.γ' (L := L.shannon) B) ≤ 1.04 * √γ := Real.sqrt_le_iff.2
    ⟨by positivity, by linarith [Real.sq_sqrt (keySearch_nonneg : 0 ≤ γ), (keySearch_nonneg : 0 ≤ γ)]⟩
  have small := fewQueries_quantum E listed le_rfl depth (paysForQueries listed E) deep cheap
  exact combiner.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left (component.trans root) zero_le_two)
    (small.combinerError_le listed most (δ₁_le listed))) (by linarith [small.nonneg]))

end EitherKEM.Numbers
