import QuantumIdealCipher.MerkleDamgard.Circuits
import QuantumIdealCipher.MerkleDamgard.Distinguishers
import QuantumIdealCipher.MerkleDamgard.SmallFunctions
import QuantumSponge.Unpadded
import Shared.Quantum.Permutation.Functions

/-! # A random oracle from a random permutation

The permutation gives a small random function, and the chopped Merkle–Damgård construction extends its domain. The
function reads the whole state and one bit of the message, and only the outer part of the last state is output. That
such an iteration is indifferentiable is Theorem 11.2 of our paper on the sponge (note 000094), imported from its project.

The proof of Corollary 15.1 uses the sponge itself, on the permutation. Its simulator then draws from the values not yet
used, which Hadamard and Toffoli gates can only approximate. On a function the same simulator is exact in these gates.

| Files | What they show |
|-|-|
| `SmallFunctions` | A permutation gives a small function. |
| `Tree`, `Distinguishers` | Our iteration and our distinguishers are of the kind that the imported theorem treats. |
| `SparseTables`, `Cells`, `OneCell`, `Calls` | A call of its simulator is a query to one cell of a small table. |
| `Compression`, `Circuits` | So the simulator has uniform circuits. | -/

noncomputable section
namespace QuantumIdealCipher
open Shared Shared.Quantum Complexity Cryptography IdealModel Filter
open scoped Kronecker
set_option synthInstance.maxSize 2048

namespace MerkleDamgard

section
variable {ℓ o c : ℕ}

/-- The hash of a message. -/
def hash (F : Word (o + c + 1) → Word (o + c)) (w : Word ℓ) : Word o := outerPart ((setting ℓ o c).walk F (numeral w))

theorem length_numeral (w : Word ℓ) : (numeral w).length ≤ ℓ + 1 := by
  obtain zero | ⟨_, one, _⟩ := numeral_cases w <;> grind

/-- The imported theorem, for our distinguishers. -/
theorem advantage_le {q : ℕ} (wide : 8 ≤ o)
    (D : QueryAlgorithm (Word (o + c + 1) × Word (o + c) ⊕ Word ℓ × Word o) Bool) (few : D.queries ≤ q) :
    |(unif _).ex (fun F => measuredAcceptance D (memoryless (standardOracle F)) (standardOracle (hash F))) -
      (unif ((setting ℓ o c).paths → Word (o + c))).ex
        fun f => measuredAcceptance D (simulator f) (standardOracle (hashOf f))| ≤
      15 * QuantumSponge.theta c (q * (ℓ + 1)) := by
  obtain ⟨T, cost, accepts⟩ := exists_tree D
  obtain ⟨embedding, exact⟩ := IdealOracle.exists_function_embedding (Word (o + c + 1)) (Word (o + c))
  have bounds := (setting ℓ o c).withinBounds (c := c) (q := q * (ℓ + 1)) (U := fun _ : Unit => Word ℓ)
    (B := fun _ => Word o) (by simp) (by simpa [pow_add] using Nat.pow_le_pow_right two_pos wide) embedding
    (fun t _ z ψ h => (exact t z ψ h).trans
      (mul_le_mul_of_nonneg_right (div_nonneg zero_le_two (Real.sqrt_nonneg _)) (norm₂_nonneg _)))
    id ZModModule.add_self (fun _ => ZModModule.add_self) (fun _ w f => outerPart (f (numeral w))) (fun _ => ℓ + 1)
    (fun _ w _ => ⟨numeral w, length_numeral w, .inr (numeral_mem w), fun f f' same => by
      simpa [QuantumSponge.Iteration.stateAt] using congrArg (fun s => outerPart (s 0)) (same _ (List.prefix_refl _))⟩)
    T ((cost ℓ).trans (Nat.mul_le_mul_right _ few))
  refine le_of_eq_of_le (congrArg₂ (|· - ·|) (Law.ex_congr _ fun F => ?_) (Law.ex_congr _ fun f => ?_)) bounds.2
  · exact (accepts ⟨(), fun F _ => standardOracle F ⊗ₖ 1, F, standardOracle (hash F)⟩).symm
  · exact (accepts
      ⟨_, fun f _ => QuantumSponge.Reading.query ((setting ℓ o c).reading id f), f, standardOracle (hashOf f)⟩).symm

/-- The outer parts of a uniformly random table of states are a uniformly random hash function. -/
theorem ex_hashOf (φ : (Word ℓ → Word o) → ℝ) :
    (unif ((setting ℓ o c).paths → Word (o + c))).ex (fun f => φ (hashOf f)) = (unif _).ex φ := by
  have value (f : (setting ℓ o c).paths → _) (w) : hashOf f w = outerPart (f ⟨_, numeral_mem w⟩) :=
    congrArg outerPart (dite_eq_left _)
  refine ex_unif_comp (law_of_surjective (.mk' hashOf fun f f' => funext fun w => ?_) fun H => ?_) φ
  · simp only [Pi.add_apply, value]
    rfl
  · exact ⟨fun p => Fin.append (H (ofNumeral _ p)) 0, funext fun w => by simp [value]⟩

end

variable {ℓ o c : ℕ → ℕ}

theorem negligible_theta {q : ℕ → ℕ} (poly : PolyBounded q) (capacity : ∀ᶠ n in atTop, n ≤ c n * 4) :
    Negligible fun n => 15 * QuantumSponge.theta (c n) (q n) := by
  refine negligible_def.2 fun k => ?_
  have small := Negligible.inv_two_pow.poly_mul (m := fun n => (15 * q n) ^ 8 * (q n + 4) ^ 4) (by fun_prop)
  filter_upwards [small.abs_le_inv_pow (k * 8), capacity] with n small capacity
  refine le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity) ?_
  rw [div_pow, one_pow, ← pow_mul]
  refine le_trans ?_ ((le_abs_self _).trans small)
  rw [QuantumSponge.theta, abs_of_nonneg (by positivity), ← mul_assoc, mul_pow, pow_mul (√_) 2 4,
    Real.sq_sqrt (by positivity), div_pow, ← pow_mul, div_eq_mul_one_div, ← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two capacity))
    (by positivity)

variable (hℓ : PolyTime ℓ) (ho : PolyTime o) (hc : PolyTime c)
include hℓ ho hc

theorem computed_hash :
    (functionModel (fun n => o n + c n + 1) fun n => o n + c n).Computed (functionModel ℓ o) fun _ => hash := by
  have := plain_functionModel (fun n => o n + c n + 1) fun n => o n + c n
  have := plain_functionModel ℓ o
  -- The state after `i` bits, if the numeral is followed by zeros.
  let state (n) (F : Word (o n + c n + 1) → Word (o n + c n)) (w : Word (ℓ n)) (i : ℕ) :=
    (setting (ℓ n) (o n) (c n)).walk F ((List.range i).map ((numeral w).getD · 0))
  have start (n F w) : state n F w 0 = fun _ => 0 := funext (Fin.addCases (Fin.append_left 0 0) (Fin.append_right 0 0))
  have step (n F w i) : state n F w (i + 1) = F (Fin.cons ((numeral w).getD i 0) (state n F w i)) := by
    simp only [state, List.range_succ, List.map_append]
    exact List.foldl_append
  have states := Evaluates.adaptive (A := functionModel (fun n => o n + c n + 1) fun n => o n + c n)
    (Z := fun n => Word (ℓ n)) (t := fun n => ℓ n + 1)
    (fun _ w i earlier => Fin.cons ((numeral w).getD i 0) (((fun _ => 0) :: List.ofFn earlier).getD i fun _ => 0))
    (fun n F w i => state n F w (i + 1)) fun n F w i => by
      rw [step]
      induction i using Fin.cases <;> simp [-List.ofFn_succ, start, initialPart, List.getElem?_ofFn]
  have last := states.map fun n w states => outerPart (o := o n) ((List.ofFn states).getD ((numeral w).length - 1) 0)
  refine Evaluates.computed (B := functionModel ℓ o) (last.congr fun n F w => congrArg outerPart ?_)
  have short := length_numeral w
  have pos := List.length_pos_iff.2 (numeral_ne_nil w)
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some]
  exact congrArg ((setting (ℓ n) (o n) (c n)).walk F) (List.ext_getElem (by simp; omega) (by simp +contextual))

/-- Iteration extends the domain of a random function to any polynomial length. -/
theorem function_yields_longer (even : ∀ n, o n % 2 = 0 ∧ c n % 2 = 0) (large : ∀ᶠ n in atTop, 8 ≤ o n ∧ n ≤ c n * 4) :
    (functionModel (fun n => o n + c n + 1) fun n => o n + c n).Yields (functionModel ℓ o) := by
  have := plain_functionModel (fun n => o n + c n + 1) fun n => o n + c n
  have := plain_functionModel ℓ o
  have poly : PolyBounded ℓ := polyBounded_of_pbound hℓ.ptime.pbound
  obtain ⟨S, generated, same⟩ := exists_circuits hℓ ho hc even
  refine ⟨_, computed_hash hℓ ho hc, .of_alike generated fun q polyq => ?_⟩
  refine ⟨_, negligible_theta (q := fun n => q n * (ℓ n + 1)) (by fun_prop) (large.mono fun _ => And.right), ?_⟩
  filter_upwards [large] with n large D few
  refine le_of_eq_of_le (congrArg (|_ - ·|) ?_) (advantage_le large.1 D few)
  exact (ex_hashOf (c := c n) _).symm.trans (Law.ex_congr _ fun f => same n f _ _ _ D le_rfl)

end MerkleDamgard

/-- **A random permutation gives a random oracle,** with inputs of any polynomial length. The state has about `n` outer
bits and `n / 2` inner bits, and both numbers are even. -/
theorem permutation_yields_oracle (ℓ : Polynomial ℕ) : permutationModel.Yields (oracleModel ℓ) := by
  have hℓ : PolyTime fun n => ℓ.eval n := by polytime
  have := plain_functionModel (fun n => n + n % 2 + n / 4 * 2 + 1) fun n => n + n % 2 + n / 4 * 2
  have := plain_functionModel (fun n => ℓ.eval n) fun n => n + n % 2
  have room (n) (large : 32 ≤ n) : Pairs.Room n (n + n % 2 + n / 4 * 2 + 1) (n + n % 2 + n / 4 * 2) := by
    have := Nat.lt_two_pow_self (n := n / 4)
    exact ⟨by omega, le_trans (b := 2 ^ (n / 4 + 4)) (by grind) (Nat.pow_le_pow_right two_pos (by omega))⟩
  have small := permutation_yields_function (by polytime) (by polytime) (eventually_atTop.2 ⟨32, room⟩)
  have long := MerkleDamgard.function_yields_longer (o := fun n => n + n % 2) (c := fun n => n / 4 * 2) hℓ (by polytime)
    (by polytime) (fun n => by omega) (eventually_atTop.2 ⟨8, fun n _ => by omega⟩)
  have trimmed := function_yields_shorter (spare := fun n => n % 2) hℓ (by polytime) fun n => Nat.mod_le n 2
  exact small.trans (long.trans (C := oracleModel ℓ) trimmed)

end QuantumIdealCipher
