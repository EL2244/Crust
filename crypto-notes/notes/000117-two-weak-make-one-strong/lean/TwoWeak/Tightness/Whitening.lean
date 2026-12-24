import TwoWeak.Programs.Constructions
import TwoWeak.Tightness.Spoiling
import TwoWeak.Uniform.ClassicalQueries
import Shared.Probability.Birthday

/-!
# The bounds with whitening keys are tight

Whitening keys hide neither the zero function nor the identity. The first is still zero at `n` given points, and the second
still preserves the difference of two given blocks.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Equiv

namespace Tightness
variable {n ℓ : ℕ}

/-- Accepts if `f` is zero at the `n` unit vectors. -/
def looksZero (f : Block n → Block ℓ) : ℝ := if ∀ i : Fin n, f (fun j => j = i) = 0 then 1 else 0

theorem isClassicalTest_looksZero {n ℓ : ℕ → ℕ} (hn : PolyTime n) (hℓ : PolyTime ℓ) : IsClassicalTest n ℓ fun _ => looksZero :=
  ⟨fun κ => List.ofFn fun i j : Fin (n κ) => j = i, fun _ answers => answers.all fun y => y = fun _ => false, by polytime,
    efficient_iff.2 (by polytime), fun κ f => if_congr (by simp [List.mem_ofFn]; rfl) rfl rfl⟩

theorem ex_looksZero_le (pos : 1 ≤ ℓ) : (unif (Block n → Block ℓ)).ex looksZero ≤ 1 / 2 ^ n := by
  have distinct : Function.Injective fun i j : Fin n => decide (j = i) := fun i _ same => by simpa using congrFun same i
  refine ((Law.pr_eq _ _).symm.trans (pr_fun_forall_eq distinct fun _ => (0 : Block ℓ))).trans_le ?_
  have two : (2 : ℝ) ≤ Fintype.card (Block ℓ) := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) pos
  rw [Fintype.card_fin]
  gcongr

/-- Accepts if `f` maps the blocks 00…0 and 11…1 to complementary blocks. -/
def keepsDifference (f : Block n → Block n) : ℝ := if f (fun _ => true) = fun i => !f (fun _ => false) i then 1 else 0

theorem isClassicalTest_keepsDifference {n : ℕ → ℕ} (hn : PolyTime n) : IsClassicalTest n n fun _ => keepsDifference :=
  ⟨fun _ => [fun _ => true, fun _ => false], fun _ answers => answers[0]? = answers[1]?.map fun y i => !y i, by polytime,
    efficient_iff.2 (by polytime), fun κ f => if_congr (by simp) rfl rfl⟩

theorem ex_keepsDifference_le (pos : 1 ≤ n) : ((unif (Perm (Block n))).ex fun π => keepsDifference π) ≤ 2 * (1 / 2 ^ n) := by
  have distinct : Function.Injective fun (b : Bool) (_ : Fin n) => b := fun _ _ same => congrFun same ⟨0, pos⟩
  have independent : ((unif (Bool → Block n)).pr fun y => y true = fun i => !y false i) = 1 / 2 ^ n := by
    rw [Law.pr_eq, ← ex_unif_equiv (boolArrowEquivProd _).symm, ex_unif_pair]
    simp [ex_unif]
  refine (Law.pr_eq _ _).ge.trans (((close_perm_comp distinct).pr_le fun y => y true = fun i => !y false i).trans ?_)
  rw [independent]
  simp [two_mul]

end Tightness

open Tightness

theorem whitened_xor_is_tight : WhitenedXorIsTight := by
  rintro setting n ℓ m ε params digits hℓ pos ⟨f, strong⟩
  obtain ⟨B⟩ := nonempty_badBlocks params digits
  have hn := params.blockLength.polyTime
  have classical := isClassicalTest_looksZero hn hℓ
  refine ⟨B.spoil 0 f, ⟨strong.efficient.or_zero hn hℓ B.efficient, ?_⟩, _, classical,
    (classical.uniform_functions hn hℓ).of_uniform setting, B.pow_le_advantage params (fun κ => ?_) ?_⟩
  · exact B.spoil_secure (G := fun κ => FunctionGroup (n κ) (ℓ κ)) 1 (fun _ => isLawful_functionGroupAccess ..) strong
  · refine (Law.const_le_ex _ fun u => ?_).trans (ex_unif_pair _).ge
    exact B.share_pow_le 0 f κ (m κ) (f := fun f => looksZero (withOffset u (∑ j, f j))) (fun _ => ite_nonneg zero_le_one le_rfl)
      (by simp [looksZero, withOffset])
  · exact ⟨_, params.blockLength.negligible, fun κ => (ex_looksZero_le (pos κ)).trans (zero_add _).ge⟩

theorem whitened_cascade_is_tight : WhitenedCascadeIsTight := by
  rintro setting sides n m ε params digits ⟨π, strong⟩
  obtain ⟨B⟩ := nonempty_badBlocks params digits
  have hn := params.blockLength.polyTime
  have classical := isClassicalTest_keepsDifference hn
  have efficient := strong.efficient.or_one (Programs.isUniformAccess_permutation sides hn)
    (Programs.simulatesProducts_permutation sides hn) hn B.efficient
  refine ⟨B.spoil 1 π, ⟨efficient, B.spoil_secure 1 (fun κ => isLawful_permutationAccess sides (n κ)) strong⟩, _, classical,
    (classical.uniform_ciphers hn sides).of_uniform setting, B.pow_le_advantage params (fun κ => ?_) ?_⟩
  · refine (Law.const_le_ex _ fun u => ?_).trans (ex_unif_pair _).ge
    exact B.share_pow_le 1 π κ (m κ) (f := fun π => keepsDifference (withOffsets u.1 u.2 (List.ofFn π).prod))
      (fun _ => ite_nonneg zero_le_one le_rfl) (ite_eq_left (funext fun i => by simp [withOffsets, Bool.add_eq_xor]))
  · refine .of_eventually_le_add (params.blockLength.negligible.poly_mul (.const 2)) ?_
    filter_upwards [params.blockLength.eventually_ge 1] with κ pos
    simpa [permutationAccess_mean] using ex_keepsDifference_le pos

end TwoWeak
