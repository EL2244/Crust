import EitherKEM.Combiner
import EitherKEM.LWEComponent
import EitherKEM.Numbers.Resources
/-!
# From LWE

The combiner turns the attacker into one on the LWE component. One run of it costs the solver up to 533 times her own
work, mostly for ShannonKEM's message decoder. The assumed costs are chosen to absorb this factor and the loss Φ.
-/
noncomputable section
namespace EitherKEM.Numbers
open ShannonKEM.KEM
variable {L : Level} (listed : L ∈ levels) {J : ℕ}
include listed

/-- The cost of a run of the new attacker, and her classical queries. -/
theorem staged_costs {E : L.QuantumAttacker J} {b : Usage} (stages : b.Stages (usage E) J (514 * L.d) (L.d / 2 ^ 17)) :
    L.Trun b J ≤ 533 * L.T' E.classicalCost J + 2 ^ 42 * E.gates ∧ PaysForQueries (L.T' E.classicalCost J) b := by
  obtain ⟨steps, hashes, decapsulations, -, -, (gates : b.g ≤ E.gates), -⟩ := stages
  rw [PaysForQueries, Level.Trun, Level.T', classicalCost_eq E]
  generalize usage E = e at *
  generalize E.gates = g at *
  rcases d_eq L listed with d | d | d <;> simp only [d, hashGates] at steps hashes ⊢ <;> omega

variable {W : AssumedCosts} (assumed : W ∈ L.assumed) {exposed : Set Part} (X : L.Implementation)
  (few : J ≤ W.ciphertexts) (E : L.QuantumAttacker J)

/-- If the assumed cost `2 ^ W` covers `c` times the loss for key search, then `Φ T / 2 ^ W` is small. -/
private theorem solving_le {T a : ℝ} (c : ℝ) {W : ℕ} (covered : c * (2 ^ L.shannon.lam * L.Φ J) ≤ 2 ^ W)
    (run : T ≤ c * 2 ^ L.shannon.lam * a) (nonneg : 0 ≤ a) : L.Φ J * T / (2 ^ W : ℕ) ≤ a := by
  rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left run (Φ_nonneg (J := J) listed), mul_le_mul_of_nonneg_left covered nonneg]

include assumed few

/-- **From LWE, classical.** -/
theorem classical_from_lwe (noGates : E.gates = 0) (hard : L.LWEIsHard (2 ^ W.lwe)) (secret : .lwe ∉ exposed) :
    X.advantage exposed E.accepts ≤ L.T' E.classicalCost J / 2 ^ L.shannon.lam := by
  obtain ⟨million, range, -⟩ := assumed_le L listed W assumed
  have most := few.trans million
  obtain ⟨B, stages, combiner⟩ := reduces_to_lwe_component L listed X exposed secret J most E
  obtain ⟨run, queries⟩ := staged_costs listed stages
  have classical : B.gates = 0 := Nat.le_zero.1 (stages.rest.2.2.2.1.trans noGates.le)
  have component := lwe_component_is_secure L listed X J most B _ (Nat.two_pow_pos _) range (.inr ⟨classical, hard⟩)
  have smallE := fewQueries_classical E (paysForQueries listed E) noGates
  have smallB := fewQueries_classical B queries classical
  have solving := solving_le (T := L.Trun (usage B) J) (a := 533 / 1070 * (L.T' E.classicalCost J / 2 ^ L.shannon.lam))
    listed 1070 (assumed_costs listed assumed few).1
    ((Nat.cast_le.2 run).trans_eq (by rw [noGates]; push_cast; field_simp; ring)) (by positivity)
  have noRounds := (no_superpositions B classical).2
  have rest := smallB.lweBound_le listed most (2 ^ W.lwe)
  simp only [noRounds, Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero] at rest
  linarith [smallB.nonneg, smallB.notices_le_classical noRounds (δ₂_le listed),
    smallE.combinerError_le listed most ((δ₂_le listed).trans (by norm_num))]

/-- The two terms for solving LWE, against a quantum attacker. The main one is now `√(8 Δ) ω`. -/
theorem quantum_solving_le {T g D Δ Trun : ℕ} (deep : 2 ^ 40 ≤ D) :
    let γ := L.shannon.keySearch T g D
    let ω2 := L.Φ J * Trun / (2 ^ W.quantumLWE : ℕ)
    γ ≤ 1 / 4 → Trun ≤ 533 * T + 2 ^ 42 * g → Δ ≤ maxRounds L → (Δ * g : ℝ) ≤ 2 ^ 8 * (2 ^ L.shannon.lam * γ) →
      ω2 ≤ √γ / 100 ∧ √(8 * Δ * ω2) ≤ 0.9 * √γ := by
  intro γ ω2 cheap run rounds product
  have run : (Trun : ℝ) ≤ 533 * T + 2 ^ 42 * g := by exact_mod_cast run
  have covered := (assumed_costs listed assumed few).2
  have nonneg : 0 ≤ γ := keySearch_nonneg
  have steps : T ≤ 2 ^ L.shannon.lam * γ := steps_le
  have below : 2 ^ L.shannon.lam * γ ≤ 2 ^ L.shannon.lam * √γ := keySearch_le_sqrt cheap
  have gates : 2 ^ 26 * g ≤ 2 ^ L.shannon.lam * √γ := gates_le listed deep cheap
  have work := T.cast_nonneg.trans steps
  have main : L.Φ J * (Δ * Trun) / (2 ^ W.quantumLWE : ℕ) ≤ γ / 10 := solving_le listed _ covered
    (by linarith [mul_le_mul_of_nonneg_left run Δ.cast_nonneg, mul_le_mul_of_nonneg_left steps Δ.cast_nonneg,
      mul_le_mul_of_nonneg_right rounds work, mul_le_mul_of_nonneg_right (le_maxRounds listed) work]) (by positivity)
  rw [mul_left_comm, mul_div_assoc] at main
  exact ⟨solving_le listed _ covered
      (by linarith [mul_le_mul_of_nonneg_right (le_maxRounds listed) (work.trans below)]) (by positivity),
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith [Real.sq_sqrt nonneg, (main : Δ * ω2 ≤ _)]⟩⟩

/-- **From LWE, quantum.** -/
theorem quantum_from_lwe {D : ℕ} (deep : 2 ^ 40 ≤ D) (depth : E.depth ≤ D)
    (hard : L.LWEIsQuantumHard (2 ^ W.quantumLWE)) (secret : .lwe ∉ exposed) :
    let γ := L.shannon.keySearch (L.T' E.classicalCost J) E.gates D
    γ ≤ 1 / 4 → X.advantage exposed E.accepts ≤ 2.1 * √γ := by
  intro γ cheap
  obtain ⟨million, -, range⟩ := assumed_le L listed W assumed
  have most := few.trans million
  obtain ⟨B, stages, combiner⟩ := reduces_to_lwe_component L listed X exposed secret J most E
  obtain ⟨run, queries⟩ := staged_costs listed stages
  obtain ⟨-, -, -, gates, layers⟩ := stages.rest
  have component := lwe_component_is_secure L listed X J most B _ (Nat.two_pow_pos _) range (.inl hard)
  have smallE : FewQueries L _ √γ := fewQueries_quantum E listed le_rfl depth (paysForQueries listed E) deep cheap
  have smallB : FewQueries L _ √γ := fewQueries_quantum B listed gates (layers.trans depth) queries deep cheap
  obtain ⟨solving, main⟩ := quantum_solving_le listed assumed few deep cheap run
    (smallB.rounds_le listed (usage_bounds B).2.1 cheap) (rounds_mul_gates_le B listed gates (layers.trans depth))
  linarith [smallB.lweBound_le listed most (2 ^ W.quantumLWE), smallB.nonneg, smallB.notices_le _ (δ₂_le listed),
    smallE.combinerError_le listed most ((δ₂_le listed).trans (by norm_num))]

end EitherKEM.Numbers
