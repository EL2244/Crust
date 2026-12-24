import TwoSource.Condenser.Definition
import TwoSource.Condenser.Admissible
import TwoSource.Condenser.Family
import TwoSource.NorCircuits

/-!
# The elections are fair and simple (the proof of Proposition 7.5)

Both properties are Theorem 8.2, applied to the elections cut off at the bad labels.
-/

noncomputable section

namespace TwoSource.Elections.Guarantees

variable {Ω ι α Label Seed Advice β : Type} [Fintype Seed] [Nonempty Seed] [Fintype Advice] [Fintype β] [Nonempty β]
  {E : Elections α Label Seed Advice β} {m u L : ℕ} (G : E.Guarantees m u L) {μ : Law Ω} {X : ι → Ω → α}

/-- Unless the second input is a bad label, no result is more than twice as likely as it should be. -/
theorem fair {y : Label} (valid : y ∈ G.labels E.h) (good : ¬G.BadLabel (G.BadSeed μ X) E.h y) (i : ι)
    (σ : BitString m) : (μ.pr fun ω => E.result m (X i ω) y = σ) ≤ 2 * 2⁻¹ ^ m := by
  have circuit : (G.circuit (G.BadSeed μ X) X {y}).Admissible μ G.parameters := admissible G.u_pos (by simpa)
  have roots (r : Fin m) : ⟨i, r, y⟩ ∈ (G.circuit (G.BadSeed μ X) X {y}).good (2 * E.h + 1) :=
    root_good i r (Finset.mem_singleton_self y)
  have fair := circuit.fair (fun r : Fin m => ⟨i, r, y⟩) (σ · = 1)
    ((Fintype.card_fin m).trans_le (Nat.le_mul_of_pos_left m G.u_pos)) roots
    (fun _ _ same => Fin.ext (congrArg Node.pos same)) fun r _ => clean_below_root (roots r) good
  rw [Fintype.card_fin] at fair
  exact (μ.pr_congr fun _ => result_eq_iff).trans_le fair

/-- The expansion has at most `2 ^ L` terms. -/
theorem terms_le : 2 ^ (u * m) * E.W ^ (2 * G.t) ≤ 2 ^ L := by
  have t_le : G.t ≤ E.W * G.t := Nat.le_mul_of_pos_left _ G.W_pos
  have κ_ge : E.W * G.t ≤ G.κ * (E.W * G.t) := Nat.le_mul_of_pos_left _ G.κ_pos
  calc 2 ^ (u * m) * E.W ^ (2 * G.t) ≤ 2 ^ (u * m) * (2 ^ E.W) ^ (2 * G.t) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (u * m + E.W * (2 * G.t)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ L := Nat.pow_le_pow_right Nat.two_pos (by linarith [G.outputs_le, G.L_ge, Nat.zero_le (E.W * G.t)])

/-- A joint result on up to `u` inputs is close to a signed sum of short conjunctions of literals. -/
theorem simple {𝓕 : Set (Ω → Prop)}
    (family : ∀ Y, conjunctions ((G.circuit (G.BadSeed μ X) X Y).literals (2 * E.h + 1)) (E.W * G.t) ⊆ 𝓕)
    {J : Type} [Fintype J] (few : Fintype.card J ≤ u) (i : J → ι) {y : J → Label} (valid : ∀ j, y j ∈ G.labels E.h)
    (σ : J → BitString m) :
    Approximated μ 𝓕 (indicator fun ω => ∀ j, E.result m (X (i j) ω) (y j) = σ j) (2 ^ L) (2⁻¹ ^ (2 * (u * m))) := by
  classical
  have circuit : (G.circuit (G.BadSeed μ X) X (Finset.univ.image y)).Admissible μ G.parameters :=
    admissible (Finset.card_image_le.trans few) (by simpa)
  have simple := circuit.simple (fun r : J × Fin m => ⟨i r.1, r.2, y r.1⟩) (fun r => σ r.1 r.2 = 1)
    (by simpa using Nat.mul_le_mul_right m few) fun r => root_good _ r.2 (by simp)
  simp only [Prod.forall] at simple
  simp only [result_eq_iff]
  exact simple.mono (family _) G.terms_le le_rfl

/-- **Proposition 7.5**, for any components with the guarantees, and any way to write the second input as a label. -/
theorem isSimpleCondenser {Input : Type} {root : Input → Label} (injective : Function.Injective root)
    (valid : ∀ y, root y ∈ G.labels E.h) : IsSimpleCondenser (fun x y => E.result m x (root y)) u L := by
  intro Ω ι _ μ X few sources distinct
  have rare := G.badSeed_rare few sources distinct
  obtain ⟨B, card_bad, mem_bad⟩ :=
    ((G.badLabels_named rare le_rfl).of_injOn root (fun _ => id) injective.injOn).exists_finset
  obtain ⟨𝓕, card_family, family⟩ := exists_family (X := X) few rare
  have κ_le : G.κ ≤ L := by
    have := Nat.mul_pos G.W_pos (G.parameters.M_pos.trans_le G.outputs_le)
    nlinarith [G.L_ge, Nat.zero_le G.κ]
  exact ⟨B, 𝓕, {
    card_bad := card_bad.trans (Nat.pow_le_pow_right Nat.two_pos κ_le)
    card_family
    fair := fun i y hy => G.fair (valid y) (mt (mem_bad y).1 hy) i
    simple := fun J _ i y σ few => G.simple family few i (fun j => valid (y j)) σ }⟩

end TwoSource.Elections.Guarantees
