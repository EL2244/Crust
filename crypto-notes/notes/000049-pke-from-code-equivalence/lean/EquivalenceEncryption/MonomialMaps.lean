import EquivalenceEncryption.Computers
import EquivalenceEncryption.Implementation.Parameters
import EquivalenceEncryption.MonomialMaps.Reduction
import EquivalenceEncryption.Rigidity

/-! # Monomial maps (Proposition 9.8)

For self-dual codes, the problem is no harder for monomial matrices than for signed permutations.

The paper gives three reductions. Here one reduction serves for all three (`MonomialMaps/Reduction`): it rescales the second code
so that the secret becomes a signed permutation, and then applies a uniform element of the target group, where the paper applies
only a diagonal one. It runs in strict polynomial time, and its sampling error fits within the paper's loss of `2⁻ⁿ`. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Filter
variable {G G' : Symmetry}

/-- At `B = 1`, the rigidity theorem leaves room for a sampling error. -/
theorem pr_not_one_rigid_le {p : OddPrime} {n : ℕ} (four : 4 ∣ n) (long : 2 ^ 11 ≤ n) (large : 20 ^ 4 ≤ p.val) :
    (uniformSelfDual p n).pr (¬Rigid 1 ·) ≤ 1 / 2 ^ n / 2 := by
  have bound := (most_codes_are_rigid p n 1 four (by omega) le_rfl large).1
  have room := rigidity_bound_le (B := 2) long (by omega)
  have nonneg : (0 : ℝ) ≤ n ^ 7 * (√3 / 4) ^ n := by positivity
  push_cast at bound room
  generalize (√3 / 4) ^ n = decay at bound room nonneg
  linarith

open ChangeOfGroup in
/-- **Each of the three problems reduces to SPCE and to LCE.** -/
theorem reducesTo (G : Symmetry) (hG' : G' ≠ .permutation) : ReducesTo G G' := by
  obtain ⟨machine, fast, close⟩ := (papprox_ask (e := ext enc fun a : OddPrime × ℕ => Instance a.1 a.2) (I := fun x => x.2) G'
    (by polytime) (by polytime) .var).exists_sample (k := fun x => x.1.2 + 1) (by polytime)
  refine ⟨fun p n I => machine ⟨(p, n), I⟩, fun _ _ => answer, ppt_iff.2 fast, efficient_answer, fun p n four long large A => ?_⟩
  have ideal := success_le G hG' four (by omega) A
  have rigid := pr_not_one_rigid_le four long large
  have sampled := success_le_of_close G (δ := 1 / 2 ^ (n + 1)) (fun I => (close ⟨(p, n), I⟩).symm) A
  rw [pow_succ, ← div_div] at sampled
  change _ ≤ success G (solver (fun I => machine ⟨(p, n), I⟩) A)
  linarith

theorem reductions_among_the_problems : ReductionsAmongTheProblems :=
  ⟨reducesTo _ nofun, reducesTo _ nofun, reducesTo _ nofun⟩

variable {𝓜 : Model} {p : ℕ → OddPrime}

/-- An efficient algorithm stays efficient, with the same advice, when classical machines run before and after it. -/
theorem Model.HasAlgorithm.subroutine {X X' K Y Z : ℕ → Type} [∀ k, Coded (X k)] [∀ k, Coded (X' k)] [∀ k, Coded (K k)]
    [∀ k, Coded (Y k)] [∀ k, Coded (Z k)] {A : ∀ k, X' k → Law (Y k)} {before : ∀ k, X k → Law (X' k × K k)}
    {after : ∀ k, K k × Y k → Z k} (h : 𝓜.HasAlgorithm A) (fastBefore : PPT before) (fastAfter : Efficient after) :
    𝓜.HasAlgorithm fun k x => (before k x).bind fun (x', kept) => (A k x').map fun y => after k (kept, y) := by
  obtain ⟨advice, machine, allowed, fast, computes⟩ := h
  have prepare : 𝓜.computer.Samples fun a : Σ k, List Bool × X k => before a.1 a.2.2 :=
    .of_samplable (by efficient [fastBefore.call])
  have call := fast.comp (fun b : Σ a : Σ k, List Bool × X k, X' a.1 × K a.1 => ⟨b.1.1, b.1.2.1, b.2.1⟩) (by polytime)
  have finish := call.map (g := fun b y => after b.1.1 (b.2.2, y)) (by efficient [fastAfter.call])
  exact ⟨advice, _, allowed, prepare.bind (f := fun a q => (machine ⟨a.1, a.2.1, q.1⟩).map fun y => after a.1 (q.2, y)) finish,
    fun k x => by simp only [computes]⟩

/-- Hardness passes along a reduction, in each of the four models. -/
theorem ReducesTo.hard (reduces : ReducesTo G G') (hard : Hard 𝓜 G p) (hp : LargePrimes p) : Hard 𝓜 G' p := by
  obtain ⟨ask, answer, fastAsk, fastAnswer, loss⟩ := reduces
  intro A fast
  have sizes : PTime enc fun k => (p k, 4 * k) := hp.computable.ptime.pair (by polytime)
  have negligible := hard _ <| fast.subroutine (before := fun k => ask (p k) (4 * k)) (after := fun k => answer (p k) (4 * k))
    (ppt_iff.2 (fastAsk.call sizes.weaken .var)) (efficient_iff.2 (fastAnswer.call sizes.weaken .var))
  refine (negligible.add .inv_two_pow).of_le ?_
  filter_upwards [hp.four_le_entryBound, eventually_ge_atTop (2 ^ 11)] with k wide long
  have large : 20 ^ 4 ≤ (p k).val := (Nat.pow_le_pow_left (by omega) 4).trans (entryBound_spec (n := 4 * k) (by omega))
  have tiny : (1 : ℝ) / 2 ^ (4 * k) ≤ 1 / 2 ^ k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  rw [abs_of_nonneg (success_nonneg ..)]
  linarith [loss (p k) (4 * k) (dvd_mul_right 4 k) (by omega) large (A k)]

/-- If any one of the three problems is hard, then so is the problem with signed permutations. -/
theorem Hard.signed (h : Hard 𝓜 G p) (hp : LargePrimes p) : Hard 𝓜 .signed p :=
  (reducesTo (G' := .signed) G nofun).hard h hp

end EquivalenceEncryption
