import QuantumLubyRackoff.Method.Hybrid
import QuantumLubyRackoff.Method.Measurement

/-! # The method common to the three proofs (Section 3)

An embedding W writes the state of the ideal world in terms of databases, and for each key `k` a map Ψ turns these into
databases of the real world. Their composite is the *translation* `Γ k`. (The two Feistel proofs discard a small part of the
state in between.) The real world has an embedding `R k` into the same databases, so the two worlds can be compared there.
The advantage is small if

1. `Γ k` nearly commutes with one query, on average over a key that is drawn after the state is fixed (`ErrorAtMost`), and
2. `Γ k` does not increase norms, so that no branches interfere in the real world unless they do in the ideal one.

The first condition makes the final states close. The second takes a different form in each of the three proofs. -/

noncomputable section
namespace QuantumLubyRackoff
open Matrix Shared.Quantum
variable {X Y K M Ω Ω' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype M] [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype Ω'] [DecidableEq Ω'] [Nonempty Ω']
  {A : Attacker X Y} {keys : Law K} {real : K → Ω' → X → Y} {ideal : Ω → X → Y} {S : K → DatabaseOracle X Y M}
  {R : ∀ k, Translation (real k) (S k)} {Γ : ∀ k, Translation ideal (S k)} {δ : ℝ} {η : ℕ → ℝ}
  (embedding : ∀ k, (R k).IsEmbedding A.queries δ) (error : ErrorAtMost keys Γ A.queries η)
include embedding error

omit [Nonempty Ω] in
/-- The final real state is close to the translation of the final ideal state. -/
theorem final_states_close :
    (rms keys fun k => onMemory (R k).map *ᵥ purified A (real k) A.queries - onMemory (Γ k).map *ᵥ purified A ideal A.queries) ≤
      2 * A.queries * δ + totalError η A.queries :=
  (rms_triangle fun k => (S k).run A A.queries).trans <| add_le_add
    (rms_le_of_forall fun k => (norm₂_sub_comm _ _).trans_le ((embedding k).run_close A)) (error.run_close A _ le_rfl)

/-- If every `Γ k` is a contraction, the advantage is at most twice the total error, even when the key is revealed at the end.
This is the form for Even–Mansour. -/
theorem advantage_le_of_contraction (contraction : ∀ k, (Γ k).map.opNorm ≤ 1) {E} (effect : ∀ k, IsEffect (E k)) :
    advantageGivenKey A E keys (fun k => law (real k)) (law ideal) ≤ 2 * (2 * A.queries * δ + totalError η A.queries) := by
  choose yes no square total using fun k => exists_outcomes (effect k)
  rw [funext square]
  exact (advantageGivenKey_le_of_close total (fun k => (embedding k).isIsometry)
    (fun _ _ => rms_mono fun k => norm₂_onMemory_le (contraction k) _) (final_states_close embedding error)).1

/-- The factor 2 can be traded for a bound on the norm that the contraction loses. This is the form for five rounds. -/
theorem advantage_le_of_small_loss (contraction : ∀ k, (Γ k).map.opNorm ≤ 1) {loss : ℝ}
    (kept : 1 - loss ^ 2 ≤ (rms keys fun k => onMemory (Γ k).map *ᵥ purified A ideal A.queries) ^ 2)
    {E} (effect : ∀ k, IsEffect (E k)) :
    advantageGivenKey A E keys (fun k => law (real k)) (law ideal) ≤
      √((2 * A.queries * δ + totalError η A.queries) ^ 2 + loss ^ 2) := by
  choose yes no square total using fun k => exists_outcomes (effect k)
  rw [funext square]
  exact (advantageGivenKey_le_of_close total (fun k => (embedding k).isIsometry)
    (fun _ _ => rms_mono fun k => norm₂_onMemory_le (contraction k) _) (final_states_close embedding error)).2.trans
    (Real.sqrt_le_sqrt (by linarith))

/-- If the key stays secret, it is enough that `Γ k` does not increase norms on average. This is the form for four rounds. -/
theorem advantage_le_of_mean_contraction (contraction : ∀ ψ, (rms keys fun k => (Γ k).map *ᵥ ψ) ≤ ‖ψ‖₂) :
    advantage A (keys.bind fun k => law (real k)) (law ideal) ≤ 2 * (2 * A.queries * δ + totalError η A.queries) := by
  obtain ⟨E, effect, same⟩ := exists_effect (K := K) A
  obtain ⟨yes, no, rfl, total⟩ := exists_outcomes effect
  have joint (ζ : Ket (Joint X Y A.Work Ω)) : (rms keys fun k => onMemory (Γ k).map *ᵥ ζ) ≤ rms keys fun _ => ζ :=
    (rms_controlled_le zero_le_one fun _ => (contraction _).trans_eq (one_mul _).symm).trans_eq (by simp)
  rw [same]
  exact (advantageGivenKey_le_of_close (yes := fun _ => yes) (no := fun _ => no) (fun _ => total)
    (fun k => (embedding k).isIsometry) (by simp only [List.forall_mem_cons, joint]; simp) (final_states_close embedding error)).1

end QuantumLubyRackoff
