import QuantumMerkle.Security.Executions
import Shared.Probability.Part
import Shared.Quantum.Algorithms.Oracles
import Shared.Quantum.Algorithms.Realization

/-! # Formats do not matter

Writing the queries and messages of a protocol in another format changes neither its error nor its security. The new oracle has
points that the parties never use, and Eve could have drawn its values there herself. -/

noncomputable section
namespace QuantumMerkle.Protocol
open Cryptography Shared.Quantum
variable {X M₁ Mem M₂ X' M₁' Mem' M₂' : Type} [Fintype X] [Fintype X'] {b T : ℕ} {ε ε' : ℝ} {P : Protocol X b M₁ Mem M₂}
  (query : Format X X') (first : Format M₁ M₁') (memory : Format Mem Mem') (second : Format M₂ M₂')

private theorem law_restrict_oracle : (law fun (H : X' → Str b) x => H (query.write x)) = unif (X → Str b) :=
  law_restrict (Function.LeftInverse.injective query.read_write)

theorem error_written : (P.written query first memory second).error = P.error := by
  rw [error, error, ← ex_unif_comp (law_restrict_oracle query)]
  simp only [KEM.error, written, Law.ex_map, Law.pr_map, Format.read_write]

variable [DecidableEq X] [DecidableEq X']

theorem Secure.mono (secure : P.Secure T ε) (le : ε ≤ ε') : P.Secure T ε' := fun Eve queries => (secure Eve queries).trans le

theorem Secure.of_le {T' : ℕ} (secure : P.Secure T ε) (le : T' ≤ T) : P.Secure T' ε :=
  fun Eve queries => secure Eve fun _ _ => (queries _ _).trans le

theorem secure_one : P.Secure T 1 := fun Eve _ => by
  have nonneg (A : QueryAlgorithm (X × Str b) Bool) (H : X → Str b) : 0 ≤ A.acceptance (standardOracle H) := A.prob_nonneg _ _
  have le_one (A : QueryAlgorithm (X × Str b) Bool) (H : X → Str b) : A.acceptance (standardOracle H) ≤ 1 :=
    A.prob_le_one (isUnitary_standardOracle H) _
  rw [advantage_eq]
  exact Law.abs_ex_le_const _ fun e => abs_sub_le_of_nonneg_of_le (nonneg _ _) (le_one _ _)
    (Law.ex_nonneg _ _ fun _ => nonneg _ _) (Law.ex_le_const _ fun _ => le_one _ _)

variable [Nonempty X]

theorem Secure.written (secure : P.Secure T ε) : (P.written query first memory second).Secure T ε := by
  intro Eve queries
  let extend (G : X' → Str b) (H : X → Str b) (x : X') := if query.write (query.read x) ≠ x then G x else H (query.read x)
  have uniform (φ : (X' → Str b) → ℝ) : (unif _).ex φ = (unif _).ex fun G => (unif _).ex fun H => φ (extend G H) := by
    conv_lhs => rw [unif_pi, ← Law.pi_resample _ fun x => query.write (query.read x) = x, ← unif_pi]
    simp only [Law.ex_bind, Law.ex_map, ← ex_unif_comp (law_restrict_oracle query)]
    refine Law.ex_congr _ fun G => Law.ex_congr _ fun H => congrArg φ (funext fun x => ?_)
    by_cases used : query.write (query.read x) = x <;> simp [extend, used]
  choose simulated count same using fun G (m : M₁ × M₂) challenge =>
    (Eve (first.write m.1, second.write m.2) challenge).exists_substitute
      ((QueryImplements.reprogram (fun (H : X → Str b) x => H (query.read x))
        (fun x => query.write (query.read x) ≠ x) G).substitute (.restrict (fun H => H) query.read))
  rw [advantage, randomOracle, uniform]
  refine Law.abs_ex_le_const _ fun G => le_of_eq_of_le ?_ (secure (simulated G) fun _ _ => by simpa [count] using queries _ _)
  have restrict (H) : (fun x => extend G H (query.write x)) = H := by simp [extend, Format.read_write]
  simp only [advantage, KEM.session, Protocol.written, restrict, Law.ex_bind, Law.ex_map, Format.read_write,
    QueryAlgorithm.acceptance, same]
  rfl

/-- A single copy of a protocol is that protocol in another format. -/
theorem Secure.of_one_copy (secure : (P.copies 1).Secure T ε) : P.Secure T ε := by
  let only (α : Type) : Format (Fin 1 → α) α :=
    ⟨(· 0), fun a _ => a, fun f => funext fun _ => congrArg f (Subsingleton.elim ..)⟩
  intro Eve queries
  refine le_of_eq_of_le ?_
    (secure.written ⟨Prod.snd, (0, ·), fun _ => Prod.ext (Subsingleton.elim ..) rfl⟩ (only M₁) (only Mem) (only M₂) Eve queries)
  have one {α : Type} (μ : Law α) : Law.pi (fun _ : Fin 1 => μ) = μ.map fun a _ => a := by
    conv_rhs => rw [← Law.pi_map_apply (fun _ : Fin 1 => μ) 0, Law.map_map, Law.map_congr _ (only α).read_write]
    rfl
  simp only [advantage, KEM.session, Protocol.written, copies, only, one, Law.ex_bind, Law.ex_map, Fin.sum_univ_one]

end QuantumMerkle.Protocol
