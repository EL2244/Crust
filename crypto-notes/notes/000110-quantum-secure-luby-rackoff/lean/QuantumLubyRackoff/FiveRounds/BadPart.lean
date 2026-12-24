import QuantumLubyRackoff.Method.Hybrid
import QuantumLubyRackoff.FiveRounds.Averages

/-! # The bad part of the ideal state grows slowly

This is Step 2 of Proposition 11.8. Neither the attacker's operations nor reading an answer changes the database, so only
decompressing and compressing can make it bad. -/

namespace QuantumLubyRackoff.Five
open Matrix Finset Shared.Quantum
variable {X Y Work K M Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Work]
  [DecidableEq Work] [Fintype M] [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {O : Ω → X → Y}
  {S : DatabaseOracle X Y M} {W : Translation O S} {keys : Law K} {Bad : K → M → Prop} {q t : ℕ} {δ : ℝ} {η : ℕ → ℝ}

theorem bad_part_le (hW : W.IsEmbedding q δ) (start : ∀ k, ¬Bad k S.empty) (nonneg : ∀ t, 0 ≤ η t)
    (decompress : ∀ t ≤ q, ∀ x ψ, DegreeLE O t ψ → |(rms keys fun k => proj (Bad k) *ᵥ S.decompress x *ᵥ W.map *ᵥ ψ) -
      rms keys fun k => proj (Bad k) *ᵥ W.map *ᵥ ψ| ≤ η t * ‖W.map *ᵥ ψ‖₂)
    {ζ : Ket (Joint X Y Work Ω)} (reachable : Reachable O t ζ) (le : t ≤ q) :
    (rms keys fun k => onMemory (proj (Bad k) * W.map) *ᵥ ζ) ≤ totalError (fun t => η t + δ) t := by
  -- It makes little difference whether the bad part is measured after W or after W_x.
  have close {t} {ζ : Ket (Joint X Y Work Ω)} (reachable : Reachable O t ζ) (le : t ≤ q) :
      |(rms keys fun k => atQuery (fun x => proj (Bad k) * W.mapAt x) *ᵥ ζ) -
        rms keys fun k => onMemory (proj (Bad k) * W.map) *ᵥ ζ| ≤ η t + δ := by
    refine (abs_rms_controlled_sub_le (add_nonneg (nonneg t) hW.nonneg) fun w => ?_).trans_eq
      (by rw [reachable.isState.norm₂_eq, mul_one])
    have degree := reachable.degreeLE w
    simp only [← mulVec_mulVec]
    rw [add_mul, add_comm]
    refine (abs_sub_le _ _ _).trans (add_le_add ((abs_rms_sub_le _ _).trans (rms_le_of_forall fun k => ?_))
      ((decompress t le w.1.1 _ degree).trans_eq (by rw [hW.isIsometry.norm₂_mulVec])))
    rw [norm₂_sub_comm, ← mulVec_sub, mulVec_mulVec, ← sub_mulVec]
    exact (norm₂_proj_mulVec_le _ _).trans (hW.error_le _ _ (degree.mono le))
  induction reachable with
  | @start ψ _ =>
    refine rms_le_of_forall fun k => ?_
    have good : proj (Bad k) *ᵥ ket S.empty = (0 : ℂ) • ket S.empty := by
      classical
      ext D
      rw [proj_mulVec]
      by_cases empty : D = S.empty <;> simp [empty, start, ket_apply]
    rw [onMemory, atQuery, controlled_const, kronecker_mulVec_tensor, ← mulVec_mulVec, W.map_start, good, tensor_smul_right]
    simp [totalError]
  | @query t ζ reachable earlier =>
    have reading (k : K) : ‖atQuery (fun x => proj (Bad k) * W.mapAt x) *ᵥ answer O *ᵥ ζ‖₂ =
        ‖atQuery (fun x => proj (Bad k) * W.mapAt x) *ᵥ ζ‖₂ := by
      rw [← answer_atQuery (read' := fun D x => (S.lookup D x).getD 0), (isUnitary_answer _).norm₂_mulVec]
      intro x D ω ne
      rw [proj, diagonal_mul] at ne
      rw [W.lookup_mapAt x D ω (right_ne_zero_of_mul ne), Option.getD_some]
    have before := (abs_le.1 (close reachable (by omega))).2
    have after := (abs_le.1 (close reachable.query le)).1
    rw [rms_congr reading] at after
    unfold totalError at earlier ⊢
    rw [sum_range_succ]
    linarith [earlier (by omega)]
  | unitary hU _ earlier =>
    refine (rms_congr fun k => ?_).trans_le (earlier le)
    rw [← onAttacker_onMemory, (isUnitary_onAttacker hU).norm₂_mulVec]

end QuantumLubyRackoff.Five
