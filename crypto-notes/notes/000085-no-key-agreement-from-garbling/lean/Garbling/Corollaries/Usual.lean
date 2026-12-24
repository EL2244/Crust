import Garbling.Corollaries.Definitions
import Garbling.Separation.Strings
import Shared.Cryptography.Ideal.Simulation
import Shared.Cryptography.Levels
import Shared.LinearAlgebra.Growth

/-!
# A construction in the usual sense meets Definition 7.2

Usually the key has to look random, and the reduction has to work for every distinguisher with non-negligible advantage.
This asks more than `Construction` does, because a function that finds the key gives such a distinguisher. The same
holds if the key only has to be unpredictable.
-/

noncomputable section
namespace Garbling
open Cryptography Classical Filter Shared

/-- The distinguisher that compares the candidate with Eve's guess accepts a random string only by chance. -/
theorem le_keyAdvantage {T : Type} (run : Law (T × List Bool × List Bool)) (m : ℕ) (eve : T → List Bool) :
    (run.pr fun (tr, _, kB) => eve tr = kB) - 1 / 2 ^ m ≤ keyAdvantage run m fun seen => [eve seen.1 == seen.2] := by
  refine sub_le_sub (run.pr_mono fun _ found => by simpa using found) (run.ex_le_const fun o => ?_)
  refine Separation.pr_word_le (E := fun w : Word m => [eve o.1 == List.ofFn w] = [true]) le_rfl fun v w hv hw => ?_
  simp only [List.cons.injEq, beq_iff_eq, and_true] at hv hw
  exact List.ofFn_injective (hv.symm.trans hw)

/-- Answer a call to the distinguisher by calling Eve. -/
def compareWithGuess {Q : Type} :
    Q ⊕ ℕ × List (List Bool) × List Bool → QueryAlg (Q ⊕ ℕ × List (List Bool)) (List Bool) (List Bool)
  | .inl call => .query (.inl call)
  | .inr (κ, tr, candidate) => .ask (.inr (κ, tr)) fun guess => .ret [guess == candidate]

theorem not_negligible_of_le {ε : ℕ → ℝ} {d : ℕ} (h : ∀ᶠ κ : ℕ in atTop, 1 / (κ + 2 : ℝ) ^ d ≤ ε κ) :
    ¬Negligible ε := by
  intro negligible
  obtain ⟨c, above⟩ := (polyBounded_iff_eventually (f := fun κ => (κ + 2) ^ d + 1)).1 (by fun_prop)
  obtain ⟨κ, large, small, above⟩ := (h.and ((negligible.abs_le_inv_pow c).and above)).exists
  have : 1 / (κ : ℝ) ^ c < 1 / (κ + 2 : ℝ) ^ d :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_of_succ_le above)
  linarith [le_abs_self (ε κ)]

theorem two_mul_one_div_le (κ d : ℕ) : 2 * (1 / (κ + 2 : ℝ) ^ (d + 1)) ≤ 1 / (κ + 2 : ℝ) ^ d := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left κ.cast_nonneg) (by positivity)

/-- The remark after Definition 7.2, for keys that are indistinguishable from random. -/
def UsualConstruction.toConstruction {X : Primitive} (C : UsualConstruction X) : Construction X where
  degree := C.degree + 1
  protocol := C.protocol
  protocol_cost κ O a ha b hb := (C.protocol_cost κ O a ha b hb).trans (Nat.pow_le_pow_right (by omega) (by omega))
  messages_le κ := (C.messages_le κ).trans (Nat.pow_le_pow_right (by omega) (by omega))
  reduction game advice challenge := (C.reduction game advice challenge).map (QueryAlg.subst compareWithGuess)
  reduction_cost game advice challenge _ mem := by
    obtain ⟨alg, possible, rfl⟩ := Law.mem_support_map.1 mem
    refine ((C.reduction_cost _ _ _ alg possible).subst ?_).mono (Nat.pow_le_pow_right (by omega) (by omega))
    rintro (call | ⟨κ, tr, candidate⟩) <;> exact ⟨le_rfl, fun _ => trivial⟩
  secure P correct eve finds := by
    let D (call : ℕ × List (List Bool) × List Bool) := [eve call.1 call.2.1 == call.2.2]
    have same : (fun call => (compareWithGuess call).run (Sum.elim P (Function.uncurry eve))) = Sum.elim P D :=
      funext fun call => by cases call <;> rfl
    simp only [Law.map_map, QueryAlg.run_subst, same]
    refine C.secure P correct D (not_negligible_of_le (d := C.degree + 1) ?_)
    filter_upwards [finds, C.agree P correct] with κ found agree
    have half := two_mul_one_div_le κ C.degree
    refine le_trans ?_ (le_keyAdvantage _ _ (eve κ))
    refine le_sub_iff_add_le.2 (le_trans ?_ found)
    exact le_sub_iff_add_le.2 (le_trans (by linarith) agree)

/-- The remark after Definition 7.2, for keys that cannot be predicted. -/
def UnpredictableConstruction.toConstruction {X : Primitive} (C : UnpredictableConstruction X) : Construction X where
  degree := C.degree + 1
  protocol := C.protocol
  protocol_cost κ O a ha b hb := (C.protocol_cost κ O a ha b hb).trans (Nat.pow_le_pow_right (by omega) (by omega))
  messages_le κ := (C.messages_le κ).trans (Nat.pow_le_pow_right (by omega) (by omega))
  reduction := C.reduction
  reduction_cost game advice challenge alg mem :=
    (C.reduction_cost _ _ _ alg mem).mono (Nat.pow_le_pow_right (by omega) (by omega))
  secure P correct eve finds := by
    refine C.secure P correct eve (not_negligible_of_le (d := C.degree + 1) ?_)
    filter_upwards [finds, C.agree P correct] with κ found agree
    have half := two_mul_one_div_le κ C.degree
    refine le_trans ?_ found
    exact le_sub_iff_add_le.2 (le_trans (by linarith) agree)

end Garbling
