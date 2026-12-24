import Shared.Cryptography.Approximate.Permutations

/-! # Drawing secrets with fair coins

The paper ignores the exponentially small error in drawing a secret. Here the secrets come from an exact sampler, and a
secret that comes out too heavy is replaced by zero, so that the scheme still never errs. -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography

theorem exists_secrets {α : Type} {e : α → Tree} {J t k : α → ℕ} (hJ : PTime e J) (ht : PTime e t) (hk : PTime e k)
    (le : ∀ a, t a ≤ J a) : ∃ secret : ∀ a, Law (Str (J a)), PSample e secret ∧
      (∀ a, ∀ z ∈ (secret a).support, hammingNorm z ≤ t a) ∧
      ∀ a, Close (1 / 2 ^ k a) (secret a) (fixedWeight (J a) (t a)) := by
  obtain ⟨ρ, hρ, close⟩ := (PApprox.fixedWeight hJ ht).exists_sample hk
  refine ⟨fun a => (ρ a).map fun z => if hammingNorm z ≤ t a then z else 0, by ptime, fun a z mem => ?_, fun a => ?_⟩
  · obtain ⟨z, -, rfl⟩ := Law.mem_support_map.1 mem
    split_ifs with light
    exacts [light, by simp]
  · have close := (close a).map fun z => if hammingNorm z ≤ t a then z else 0
    rwa [(fixedWeight (J a) (t a)).map_congr_support (g := fun z => z) fun z mem =>
      ite_eq_left ((mem_support_fixedWeight (le a)).1 mem).le, Law.map_id] at close

end PlantedXor
