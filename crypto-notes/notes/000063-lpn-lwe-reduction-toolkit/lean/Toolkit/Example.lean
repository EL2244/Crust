import Toolkit.StandardForms
import Toolkit.ErrorDistributions
import Toolkit.Statements.Example
/-!
# Chaining reductions

A public key with a cut sampler, short secrets and eight columns is three changes away from LWE. Each change is one theorem
of the paper, and the target of each is the source of the next.
-/
namespace Toolkit

/-- The chain of Section 1. -/
theorem public_key_example : PublicKeyExample := by
  intro B _ ψ source cut short isGaussian coins inverts draws
  have res : LocalWithResidue (ZMod (2 ^ 16)) 2 := residue_zmod Nat.prime_two 15 rfl
  -- Cut the tails, for 18 more unknowns.
  have cutTails := (cheap_sampler_sized B ψ isGaussian coins).1
  -- Exchange the secret for the errors of 1042 samples. With ten spare samples, this loses a factor below 1.001.
  have shortSecret := (normal_form B _ 2 1042 10 996 64 cut res (by decide) inverts).round (g := fun ε => 1.001 * ε) le_rfl
    (div_le_mul (by norm_num) (le_trans (by norm_num) (le_fullRank res.two_le 1042 10)))
  -- Use the matrix for eight secrets.
  have vector (k : ℕ) : Draws B (cut.iid (Fin k)) (k * 65) := (Program.pi fun _ => draws).le (by simp)
  have eightSecrets := (many_secrets B _ 1042 996 8 _ _ _ _ (by decide) (vector 1042) (vector 996)).1
  -- Compose them, and round up the steps and the bounds.
  have twoRows := (cutTails.then shortSecret).decision
  have threeRows := twoRows.then eightSecrets
  exact ⟨twoRows.round (by decide) (Decision.adv_nonneg _) (by decide) fun ε _ => by norm_num; linarith,
    threeRows.round (by decide) (Decision.adv_nonneg _) (by decide) fun ε _ => by norm_num; linarith⟩

end Toolkit
