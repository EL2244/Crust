import LossyFunctions.Hashing.Shortening
import LossyFunctions.Search.Security
import LossyFunctions.Main

/-!
# Collision-resistant hashing

The hash function is a lossy key that keeps about `√n` bits, followed by a random linear map. Either kind of worst-case
hardness makes that key collision resistant.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter

theorem kept_half_le {n : ℕ} (large : 9 ≤ n) : kept (1 / 2) n ≤ n / 3 := by
  have large : (9 : ℝ) ≤ n := by exact_mod_cast large
  have root : (kept (1 / 2) n : ℝ) ≤ √n := by simpa [Real.sqrt_eq_rpow] using kept_le (1 / 2) n
  have third : √n ≤ n / 3 := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have : (kept (1 / 2) n : ℝ) * 3 ≤ n := by linarith
  exact (Nat.le_div_iff_mul_le (by decide)).2 (by exact_mod_cast this)

theorem hashing : Hashing := by
  intro assumption hard
  obtain ⟨O, P, hO, hP⟩ := assumption.ingredients
  have allowed : MayKeep (kept (1 / 2)) := mayKeep_kept (by norm_num) (by norm_num)
  have resists : ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d →
      ∀ few : Compiled S (keeping P (kept (1 / 2))), ResistsCollisions O few := by
    rcases hard with regular | szk
    -- A collision of the key would give one of any regular circuit that has collisions, by Theorem 11.1.
    · filter_upwards [keeping_resistsCollisions assumption.2 hO hP regular] with d resists S exceeds
      exact resists S exceeds _ (by norm_num) (by norm_num)
    -- A collision would give away that the key is lossy, contrary to Theorem 1.1.
    · obtain ⟨d₀, secure⟩ := main assumption.2 O P hO hP
      filter_upwards [keeping_compiles P, eventually_ge_atTop d₀] with d compiled large S exceeds few
      obtain ⟨all⟩ := compiled S exceeds (fun n => n) (by efficient)
      exact ((secure S (exceeds.mono large) _ allowed all few).1.2 szk).collisionResistant
  obtain ⟨d, resists, compiled, fits⟩ :=
    (resists.and ((keeping_compiles P).and (Sizes.eventually_le (f := fun p => 2 * p.1) (by ptime)))).exists
  obtain ⟨S, exceeds⟩ := Sizes.exists_exceed d
  obtain ⟨few⟩ := compiled S exceeds _ allowed.1
  refine hashExists_of_few_values (resists S exceeds few) ?_ (O.samplable_publish few) (O.efficient_eval S)
  filter_upwards [eventually_ge_atTop 9] with n large key mem
  exact (O.few_values few (fits S exceeds n n le_rfl) mem).trans (Nat.pow_le_pow_right two_pos (kept_half_le large))

end LossyFunctions
