import Shared.Quantum.Queries.Inversion
import Shared.Quantum.Algorithms.Classical
import OneQuantumParty.Separation.Splicing

/-!
# An adversary with few queries does not help to invert

A random table is one-way against quantum queries. That is Lemma 11.3, which `Shared` has as `randomFunction_oneWay`.
A reduction could simulate an adversary who makes few queries to the table, so it gains little from asking one.
-/

noncomputable section
namespace OneQuantumParty.Separation
open Shared.Quantum Cryptography
variable {P : ProtocolFamily} (R : P.Reduction) {ℓ m T : ℕ}

theorem inverts_nonneg (f : LengthPreserving) (A : P.Adversary) (ℓ : ℕ) : 0 ≤ R.inverts f A ℓ :=
  Law.ex_nonneg _ _ fun _ => QueryAlgorithm.prob_nonneg _ _ _

variable {f : Table m → LengthPreserving} {A : Table m → P.Adversary} (cheap_f : ∀ k x, HasQueries (f · k x) T)
  (cheap_A : ∀ κ t, HasQueries (A · κ t) T)
include cheap_f cheap_A

/-- If each value of the function and of the adversary takes `T` classical queries to the table, then a quantum query to
them takes `2 T`. -/
theorem simulate_answer (s : ℕ) : QueryImplements (fun H : Table m => standardOracle H)
    (fun H => standardOracle (P.answer (f H) (A H) s)) (2 * T) := by
  have cheap : ∀ q, HasQueries (fun H => P.answer (f H) (A H) s q) T
    | .inl x => (cheap_f x.1 x.2).map (resize s)
    | .inr ⟨κ, t⟩ => (cheap_A κ (List.ofFn t)).map (resize s)
  choose tree few correct using cheap
  simpa only [correct] using QueryImplements.standardOracle_run (fun H : Table m => H) few

/-- So the reduction rarely inverts at a length where the function applies the random table to a prefix. -/
theorem ex_inverts_le (long : m ≤ ℓ) (prefixed : ∀ H x, f H ℓ x = resize ℓ (H (resize m x))) :
    ((unif (Table m)).ex fun H => R.inverts (f H) (A H) ℓ) ≤ 2 * (4 * T * R.size ℓ + 1) ^ 2 / 2 ^ m := by
  choose B queries same using fun y : Str m =>
    (R.algorithm ℓ (resize ℓ y)).exists_substitute (simulate_answer cheap_f cheap_A (R.size ℓ))
  -- The first `m` bits of a preimage under the function are a preimage under the table.
  let inverter (y : Str m) : QueryAlgorithm (Str m × Str m) (Str m) := { B y with output := resize m ∘ (B y).output }
  have prefix_inverts (H : Table m) : R.inverts (f H) (A H) ℓ ≤
      (unif (Str m)).ex fun x => (inverter (H x)).prob (standardOracle H) (H · = H x) := by
    rw [← ex_unif_comp (law_resize long)]
    refine Law.ex_mono _ fun x => ?_
    simp only [prefixed, ← same]
    exact (B _).prob_mono _ (F := fun z => H (resize m z) = H (resize m x)) fun z hz => by
      simpa only [resize_resize long] using congrArg (resize m) hz
  have hard := randomFunction_oneWay inverter (q := 2 * T * R.size ℓ) fun y =>
    (queries y).trans_le (Nat.mul_le_mul_left _ (R.queries_le _ _))
  refine (Law.ex_mono _ prefix_inverts).trans (hard.trans_eq ?_)
  simp
  ring

end OneQuantumParty.Separation
