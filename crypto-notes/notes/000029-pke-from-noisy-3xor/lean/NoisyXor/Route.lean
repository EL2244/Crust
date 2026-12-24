import NoisyXor.Parities
import NoisyXor.Generator
import NoisyXor.Generator.FromParities
import NoisyXor.Shallow
import NoisyXor.Pads
import NoisyXor.Circular
import NoisyXor.ThreeXors.Construction
import LpnObfuscation.General.Hypothesis

/-! # The route from a hard predicate to public keys (Figure 2)

    hard predicate ─§9→ parities → noisy generator ─§6→ noisy lookup matrices ─§8→ pads ───────────┐
                           │                                     └───────────§7→ shallow cipher ─┼→ public keys
                           └────────────────────────────§10→ circular security ──────────────────┘ -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter
open LpnObfuscation (Quoted.HintIsHard Quoted.Hypothesis hint_of_circular_security)

variable {G : GateSet} {V : Attackers} {hardness : Hardness} {k d : ℕ} {μ : ℝ}

/-- **Proposition 8.1.** A noisy local generator gives pads and a shallow cipher. With a hard hint problem, that is the whole
hypothesis of Three XORs, in some setting `(W, j)`. -/
theorem hypothesis_of_generator {κ : ℕ} (hκ : 0 < κ) (c₀ k : ℕ) (hd : 0 < d) (nonneg : 0 ≤ μ) (rate : μ < 1 / 2) :
    ∃ W j, Generic.Setting c₀ W j ∧ ∃ e > 0, ∀ G (hardness : Hardness), hardness.Allows (NoisyGenerator G k μ d e) →
      hardness.Allows (Quoted.HintIsHard G) → hardness.Allows (Quoted.Hypothesis G κ W j) := by
  obtain ⟨x, toMatrices⟩ := matrices_of_generator k hd nonneg rate
  obtain ⟨c, toShallow⟩ := shallow_of_matrices x
  obtain ⟨j, setting, toPads⟩ := ((eventually_setting c₀ c (Generic.E κ)).and (pads_of_matrices hκ x)).exists
  replace toShallow := toShallow (j * Generic.E κ) _ (Nat.le_add_right _ 1)
  rw [pow_mul] at toShallow
  obtain ⟨e, he, toMatrices⟩ := toMatrices (8 * Generic.U κ j)
  refine ⟨_, j, setting, e, he, fun G hardness generator hint => ?_⟩
  have matrices := generator.step (toMatrices G)
  have pads := matrices.step (toPads G)
  have shallow := matrices.step (toShallow G)
  exact pads.and (shallow.and (hint.step (.rescale (Nat.succ_pos _))))

/-- **Proposition 10.3.** Hard parities make the hint problem hard. -/
theorem hint_of_parities (hk : 0 < k) (hd : 0 < d) (nonneg : 0 ≤ μ) (rate : μ < 1 / 2)
    (parities : hardness.Allows (HardParities G k μ d)) : hardness.Allows (Quoted.HintIsHard G) :=
  (parities.step (circular_of_parities hk hd nonneg rate G)).imp fun _ _ => hint_of_circular_security

namespace ConstructionWorks

/-- **Theorem 5.7.** A noisy local generator and a hard hint problem give public keys. -/
theorem of_generator (works : ConstructionWorks G V) (k : ℕ) (hd : 0 < d) (nonneg : 0 ≤ μ) (rate : μ < 1 / 2) :
    ∃ e > 0, ∀ hardness : Hardness,
      hardness.Allows (NoisyGenerator G k μ d e) → hardness.Allows (Quoted.HintIsHard G) → V.PublicKeysExist hardness :=
  let ⟨_, c₀, hκ, construction⟩ := works
  let ⟨W, j, setting, e, he, hypothesis⟩ := hypothesis_of_generator hκ c₀ k hd nonneg rate
  ⟨e, he, fun hardness generator hint => construction W j setting hardness (hypothesis G hardness generator hint)⟩

/-- **Theorem 5.1.** A hard predicate gives public keys. -/
theorem of_predicate (works : ConstructionWorks G V) {model : Positions} {P : Predicate k} (hd : 0 < d)
    (varies : ∃ z z', P z ≠ P z') (hard : hardness.Allows (HardPredicate G model P d)) : V.PublicKeysExist hardness := by
  obtain ⟨κ, μ, hκ, nonneg, rate, toParities⟩ := parities_of_predicate P varies hd
  obtain ⟨e, he, publicKeys⟩ := works.of_generator κ (d := 2 * (2 * d)) (by omega) nonneg rate
  have parities := hard.step (toParities G model)
  have generator := parities.step (generator_of_parities (by omega) he)
  have hint := hint_of_parities hκ (by omega) nonneg rate parities
  exact publicKeys hardness generator hint

end ConstructionWorks

end NoisyXor
