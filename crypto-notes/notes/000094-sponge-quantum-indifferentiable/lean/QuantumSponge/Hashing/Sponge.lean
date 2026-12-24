import QuantumSponge.Hashing.Transfer
import QuantumSponge.Hashing.SpongeScheme
import QuantumSponge.Statements
import Shared.Quantum.Permutation.Kim

/-! # The padded sponge (Theorem 10.4) -/

noncomputable section
namespace QuantumSponge
open Shared.Quantum
variable {Msg : Type} [DecidableEq Msg] {b r c : ℕ} {pad : Msg → List (Word r)}

/-- Lemma 10.2 for the sponge, with Kim's embedding. -/
theorem Scheme.sponge_simulates (wide : 8 ≤ r) (fits : r + c ≤ b) (iv : Word b) (compliant : SpongeCompliant pad) (rate : Msg → ℕ)
    (hrate : ∀ m, 0 < rate m ∧ rate m ≤ r) (length : Msg → ℕ∞) :
    letI C := Scheme.sponge fits iv (.permutation _) affine_id compliant rate hrate length
    Simulates bothWays C.mode (C.simulator (C.three_queries affine_id)) c 3 := by
  obtain ⟨e, close, -⟩ := IdealOracle.exists_permutation_embedding (Word b)
  exact Scheme.simulates (.sponge fits iv (.permutation _) affine_id compliant rate hrate length) (by simp) (by omega) e close
    (shown := id) _

@[reducible] def spongeSimulator (pos : 0 < r) (iv : Word (r + c)) (compliant : SpongeCompliant pad) (d : ℕ∞) :
    Simulator ((Bool × Word (r + c)) × Word (r + c)) (permutationSponge iv pad d).length :=
  (Scheme.permutationSponge pos iv compliant d).simulator (Scheme.three_queries _ affine_id)

theorem spongeSimulator_simulates (wide : 8 ≤ r) (iv : Word (r + c)) (compliant : SpongeCompliant pad) (d : ℕ∞) :
    Simulates bothWays (permutationSponge iv pad d) (spongeSimulator (by omega) iv compliant d) (capacity := c) (queries := 3) :=
  (Scheme.sponge_simulates wide le_rfl iv compliant (fun _ => r) (fun _ => by omega) fun _ => d).map id (fun _ => rfl)
    (hash := (permutationSponge iv pad d).hash) (evaluations := (permutationSponge iv pad d).evaluations)
    (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ => by simp [sponge]

theorem sponge_is_indifferentiable : SpongeIsIndifferentiable :=
  fun _ _ iv _ d wide compliant => ⟨_, spongeSimulator_simulates wide iv compliant d⟩

end QuantumSponge
