import EitherKEM.LWE.Guessing
import EitherKEM.LWE.Puncturing
import EitherKEM.LWE.Tests
import EitherKEM.Programs.HybridArgument
/-!
# Security of the LWE component (Theorem 11.5)

The game can be staged without the secret key (`game_can_be_staged`). There the attacker's advantage is small unless she
makes a query about the message of a challenge (`advantage_needs_a_stop`). With uniform syndromes she could only guess
the message, and if LWE is hard, real syndromes do not help her much (`rarely_stops`).
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM
set_option exponentiation.threshold 400

namespace LWE
variable {L : Level} [L.Listed] (X : L.Implementation) {J W : ℕ} (B : L.LWEAttacker J) (few : J ≤ 2 ^ 20)
include few

/-- **Steps 0 to 3.** -/
theorem game_can_be_staged (real : Bool) :
    |game X B real - (unif Seed).ex fun ζ => (unif Seed).ex fun seed =>
      (L.lwe.sample.iid (Fin L.ℓA)).ex fun e => staged X B real ⟨seed, e, ζ⟩| ≤
    2 * (usage B).notices L.δ₂ + 3 * (usage B).notices (1 / 2 ^ 300) + 1 / 2 ^ 278 := by
  have tags := (unif Seed).abs_ex_sub_le_const fun ζ => (unif Seed).abs_ex_sub_le_const fun seed =>
    ((L.lwe.sample.iid (Fin L.ℓA)).abs_ex_sub_le fun _ => le_rfl).trans <| Law.ex_le_const_support _ fun e drawn =>
      without_secret_key X B (sk := ⟨seed, e, ζ⟩)
        (fun i => (OneInstance.sampler.1 _ L.lwe_listed _ (Law.mem_support_pi.1 drawn i)).1) few real
  refine ((abs_sub_le ..).trans <| add_le_add (preKeys_in_place_of_keys X B few real) <|
    (abs_sub_le ..).trans (add_le_add (independent_key X B real) tags)).trans ?_
  linarith

/-- **Steps 5 and 6.** The hybrid argument of the companion paper (note 000059; Lemma 11.4 here) bounds the chance of a stop by a term for
guessing a message and one for solving LWE. -/
theorem rarely_stops (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W)) (seed ζ : Seed) (measured : Bool) :
    √(stopChance X B seed ζ measured) ≤
      √(4 * L.lwe.ρ ^ L.lwe.ℓ * J / 2 ^ L.lwe.m) * √((usage B).checked measured) +
        √(L.Φ J * L.Trun (usage B) J / W) := by
  refine (hybrid_argument Level.Listed.mem positive small hard (T := L.Trun (usage B) J - 2 ^ 50)
    (Trun := L.Trun (usage B) J)
    (experiment X B seed ζ measured) (fun c stopped => c ∈ stopped) (uniform_rarely_stops X B seed ζ measured)
    (fun i => by simpa only [true_and] using keyTest_computed X B few seed ζ measured (fun _ => True) i)
    (fun c j => by simpa only [exists_eq_left] using challengeTest_computed X B few seed ζ measured (· = c) c j)
    (Nat.sub_add_cancel (le_add_left (by decide))).le).trans_eq ?_
  have ties := pow_nonneg L.lwe.ρ_nonneg L.lwe.ℓ
  rw [← Real.sqrt_mul (by positivity)]
  congr 2
  ring

end LWE

open LWE in
/-- **Theorem 11.5.** -/
theorem lwe_component_is_secure : LWEComponentIsSecure := by
  intro L listed X J few B W positive small hard
  have : L.Listed := ⟨listed⟩
  have staged := (unif Seed).abs_ex_sub_le_const fun ζ => (unif Seed).abs_ex_sub_le_const fun seed =>
    (advantage_needs_a_stop X B seed ζ).le (rarely_stops X B few positive small hard seed ζ)
  refine ((abs_sub_le ..).trans <| add_le_add (game_can_be_staged X B few true) <| (abs_sub_le ..).trans <|
    add_le_add staged ((abs_sub_comm ..).trans_le (game_can_be_staged X B few false))).trans ?_
  simp only [Level.lweBound, Usage.checked, ite_true, Bool.false_eq_true, ite_false]
  linarith

end EitherKEM
