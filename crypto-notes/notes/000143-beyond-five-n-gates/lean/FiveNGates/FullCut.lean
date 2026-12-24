import FiveNGates.Gates.AddingUp
import FiveNGates.Gates.FewWires
import FiveNGates.Gates.Luck
import FiveNGates.Gates.ReadOnce
import FiveNGates.Kernel

/-!
# The cut with shares and compression (Sections 3 and 9)

Unless there is a bottleneck, the circuit has a cubic kernel (`Kernel`). We may pretend that no AND gate lies inside an
edge of the kernel (`Gates/ReadOnce`). It remains to find two regions with no AND gate in common, in which both parties
have hidden bits. There are three cases.

1. Few arguments of AND gates are fresh. Then the parties announce them all (`Gates/Fresh`).
2. Few wires lead into the AND gates. Then each party holds everything but half of these gates (`Gates/FewWires`).
3. Otherwise the wires of the AND gates can be compressed (`Gates/Saving`). We take the random cut, with clusters of XOR
   gates and forks moved (`Moves`), and add up (`Gates/AddingUp`).

Throughout, `k` is the number of vertices that one variable of a random cut can affect, and `√n` is much larger.
-/

namespace FiveNGates

open Finset Real Classical

variable {n : ℕ} {k : ℝ} {D : Drawing n} {K : Snipping D} {C : Circuit D} {μ : Law (BitString n)}

theorem sqrt_add_four_le (hk : 1 ≤ k) (large : 10 ^ 14 * k ≤ √n) : √n + 4 ≤ n / 10 ^ 9 := by
  linarith [mul_le_mul_of_nonneg_right (by linarith : 10 ^ 14 ≤ √n) (sqrt_nonneg n), mul_self_sqrt n.cast_nonneg]

namespace Snipping

/-- The drawing has at most `5.23 n` gates, and nearly all its inputs are snipped off. -/
structure IsSmall (K : Snipping D) : Prop where
  size : D.size ≤ 5.23 * (n : ℝ)
  leaves : Fintype.card K.Leaf ≤ (n : ℝ) / 10 ^ 7

theorem IsSmall.wires (small : K.IsSmall) : Fintype.card D.Wire ≤ 15 * (n : ℝ) := by
  linarith [small.size, small.leaves, D.card_wire, K.card_leaf, (#K.inputsᶜ).cast_nonneg (α := ℝ),
    n.cast_nonneg (α := ℝ)]

/-- **Case 1.** Both parties hold everything but the AND gates. -/
theorem IsModified.hasGoodRegions_of_few_fresh (modified : K.IsModified C) (few : C.freshCount ≤ n - n / 10 ^ 6) :
    K.HasGoodRegions C μ :=
  ⟨fun _ => {v | ¬C.IsAnd v}, fun _ => modified.shared_subset, fun _ and => ⟨true, not_not.2 and⟩,
    fun _ => C.isTerse_of_few_fresh few μ⟩

/-- **Case 2.** The random cut divides the AND gates, both parties hold everything else, and nothing is compressed. -/
theorem IsModified.hasGoodRegions_of_few_wires (modified : K.IsModified C) (small : K.IsSmall)
    (cuts : HasRandomCuts cutRate 0.00001 k) (hk : 1 ≤ k) (large : 10 ^ 14 * k ≤ √n)
    (few : 0.50001 * C.externalCount + cutRate / 2 * C.childCount ≤ 0.9999 * n) : K.HasGoodRegions C μ := by
  obtain ⟨X, cut⟩ := cuts _ _ K.kernel K.cubic
  refine K.hasGoodRegions_of_random X hk large small.wires modified.shared_subset (fun _ => id)
    (fun R hR v _ => cut.disjoint R hR _) (Typical := fun _ => True) ?_ fun ς => ⟨.plain C, fun t _ => ?_⟩
  · exact (μ.pr_eq_zero (by simp)).trans_le (by positivity)
  · exact ⟨by norm_num, le_trans (by linarith [n.cast_nonneg (α := ℝ)]) (modified.le_ex_hiddenBits_of_isCut cut ς)⟩

/-- **Case 3.** The parties hold the moved regions, and compress the wires of the AND gates. -/
theorem IsModified.hasGoodRegions_of_compression (modified : K.IsModified C) (small : K.IsSmall)
    (moves : HasMovedRegions k) (hk : 1 ≤ k) (large : 10 ^ 14 * k ≤ √n)
    (dense : ∀ A, μ.pr A ≤ 2 ^ (n / 10 ^ 9 : ℝ) * (unif (BitString n)).pr A) (fresh : n - n / 10 ^ 6 ≤ C.freshCount)
    (wires : 0.9999 * n ≤ 0.50001 * C.externalCount + cutRate / 2 * C.childCount) : K.HasGoodRegions C μ := by
  have pos : (0 : ℝ) < n := sqrt_pos.1 (by linarith)
  -- The code achieves its saving on almost all inputs, even though they are not quite uniform.
  let Saves (t : BitString n) := 0.126 * n + 0.0496 * (C.externalCount - 2 * n) ≤ ∑ w, (1 - C.code.bits t w)
  have typical : μ.pr (¬Saves ·) ≤ 2 ^ (-√n) / 16 := by
    simp only [Saves, not_le]
    calc
      _ ≤ exp (n / 10 ^ 9) * exp (-(3 * n / 10 ^ 9)) := (dense _).trans (mul_le_mul (two_rpow_le_exp (by positivity))
        (C.pr_saving_lt (Nat.cast_pos.1 pos) small.size fresh) (Law.pr_nonneg ..) (exp_pos _).le)
      _ ≤ exp (-(n / 10 ^ 9)) := by rw [← exp_add, exp_le_exp]; linarith
      _ ≤ _ := exp_neg_le_error (sqrt_add_four_le hk large)
  -- On these inputs, both parties expect to have hidden bits in their moved regions.
  obtain ⟨X, disjoint, moved⟩ := moves _ _ K.kernel K.cubic (C.kind ·)
  refine K.hasGoodRegions_of_random X hk large small.wires (fun _ => id) modified.shared_subset
    (fun R hR v and => disjoint R hR _ (modified.kind_home and)) typical fun ς => ?_
  obtain ⟨ρ, c, moved⟩ := moved ς
  exact ⟨partyCode X ς c C.code, fun t saves => ⟨bits_partyCode_mem C.isModest_code t,
    modified.expects_hiddenBits C.isModest_code moved small.size small.leaves wires saves⟩⟩

end Snipping

/-- **Theorem 5.2**, for any source of random cuts and moved regions. -/
theorem full_cut (cuts : HasRandomCuts cutRate 0.00001 k) (moves : HasMovedRegions k) (hk : 1 ≤ k)
    (large : 10 ^ 14 * k ≤ √n) {f : BitString n → F2} (h : HasCirc f ⌊5.23 * (n : ℝ)⌋₊) :
    HasSumsetDecomposition f (1 / 10 ^ 9) := by
  have root := sqrt_add_four_le hk large
  obtain bottleneck | ⟨D, C, K, size, computes, few⟩ :=
    decomposition_or_kernel (ε := 1 / 10 ^ 9) h (by norm_num) (by linarith)
  · exact bottleneck.hasSumsetDecomposition
  have small : K.IsSmall := ⟨(Nat.cast_le.2 size).trans (Nat.floor_le (by positivity)),
    by linarith [K.card_leaf, K.card_sink_le, sqrt_nonneg n]⟩
  refine K.hasSumsetDecomposition_of_goodRegions computes (by linarith) ?_
  have modified := K.isModified C
  generalize K.modified C = C' at modified ⊢
  obtain few_fresh | many_fresh := le_total C'.freshCount (n - n / 10 ^ 6)
  · exact modified.hasGoodRegions_of_few_fresh few_fresh
  obtain few_wires | many_wires := le_total (0.50001 * C'.externalCount + cutRate / 2 * C'.childCount) (0.9999 * n)
  · exact modified.hasGoodRegions_of_few_wires small cuts hk large few_wires
  · exact modified.hasGoodRegions_of_compression small moves hk large (K.pr_modifiedInput_le C) many_fresh many_wires

end FiveNGates
