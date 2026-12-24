import StatisticalDifference.Oracle.Completeness
import StatisticalDifference.Oracle.Machines
import StatisticalDifference.Oracle.Planting

/-!
# From a black-box lower bound to an oracle

A zero-knowledge proof of any design yields two samplers whose entropy gap decides the problem. Run on the circuits that look
up a planted pair of functions, they would be a black-box reduction with polynomially many queries. If there is no such
reduction, then some pair makes them err, and it is enough to fix that pair and all that the samplers read.

The paper does this in stages, for one pair of machines after another. That construction is Baire's theorem, in the compact space
of oracles: those with which two given samplers are right are nowhere dense, and there are countably many samplers.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Shared Topology

variable {α β : ℕ → ℝ}

/-- No polynomial `q` bounds the cost of black-box reductions at the thresholds `α n` and `β n`, even for functions on so few
bits `m` that a given polynomial `p m` is at most `n`. -/
def NeedsManyQueries (α β : ℕ → ℝ) : Prop :=
  ∀ p q : ℕ → ℕ, PolyBounded p → PolyBounded q → ∃ n m, p m ≤ n ∧ ¬ HasBlackBoxReduction (α n) (β n) m (q n) (q n)

/-- Narrowing the gap only adds instances. -/
theorem NeedsManyQueries.mono {α' β' : ℕ → ℝ} (h : NeedsManyQueries α β) (far : ∀ n, α' n ≤ α n) (near : ∀ n, β n ≤ β' n) :
    NeedsManyQueries α' β' := fun p q hp hq =>
  let ⟨n, m, fits, impossible⟩ := h p q hp hq
  ⟨n, m, fits, fun ⟨X, Y, right⟩ =>
    impossible ⟨X, Y, fun C => ⟨fun yes => (right C).1 ((far n).trans yes), fun no => (right C).2 (no.trans (near n))⟩⟩⟩

/-- With the oracle `O`, the two samplers reduce the problem to Entropy Difference. -/
def Sampler.Decide {ι : Type} [Coded ι] (X Y : Sampler ι) (O : Oracle) (A : PromiseProblem ι) : Prop :=
  (∀ x ∈ A.yes, 1 ≤ (X.output O x).entropy - (Y.output O x).entropy) ∧
    ∀ x ∈ A.no, (X.output O x).entropy - (Y.output O x).entropy ≤ -1

/-- One stage: whichever finite part of the oracle has been fixed, a larger one makes two given samplers err. -/
theorem NeedsManyQueries.isNowhereDense (h : NeedsManyQueries α β) (gap : ∀ n, β n < α n)
    (X Y : Sampler (OracleCircuitPair × ℕ)) : IsNowhereDense {O | X.Decide Y O (statisticalDifferenceRelativeTo O α β gap)} := by
  refine Set.eq_empty_of_forall_notMem fun O inside => ?_
  obtain ⟨L, -, right⟩ := (hasBasis_nhds_oracle O).mem_iff.1 (mem_interior_iff_mem_nhds.1 inside)
  obtain ⟨qX, hqX, drawnX⟩ := X.exists_query_bound
  obtain ⟨qY, hqY, drawnY⟩ := Y.exists_query_bound
  obtain ⟨n, m, fits, impossible⟩ := h _ (fun n => qX (2 * n + 2) + qY (2 * n + 2)) (polyBounded_codeLength_lookup L)
    ((hqX.comp (by fun_prop)).add (hqY.comp (by fun_prop)))
  -- The instance is the pair of lookup circuits, padded to the length `n`.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le fits
  have short : codeLength (lookup L m, k) ≤ 2 * (codeLength (lookup L m) + k) + 2 := by
    rw [codeLength_eq, codeLength_eq, show (enc (lookup L m, k)).size = (enc (lookup L m)).size + (enc k).size + 1 from rfl,
      size_enc_nat]
    omega
  refine impossible (DrawnWithQueries.hasBlackBoxReduction
    ((drawnX (planted O L) _ (hasQueries_planted O L) short).mono (Nat.le_add_right ..))
    ((drawnY (planted O L) _ (hasQueries_planted O L) short).mono (Nat.le_add_left ..)) fun C => ?_)
  -- Plant `C` and fix all that the samplers read. They are right with some oracle that keeps this much, and hence on `C`.
  have finite (S : Sampler (OracleCircuitPair × ℕ)) := S.eventually_output_eq (planted O L C) (lookup L m, k)
  obtain ⟨O', ⟨sameX, sameY, agree⟩, yes, no⟩ := mem_closure_iff_nhds.1 (right (agreeBelow_planted O L C)) _
    ((finite X).and ((finite Y).and ((hasBasis_nhds_oracle _).mem_of_mem (i := L + 3 * m) trivial)))
  rw [← sameX, ← sameY, ← distance_lookup agree]
  exact ⟨yes (lookup L m, k), no (lookup L m, k)⟩

/-- If black-box reductions need more than polynomially many queries, then relative to some oracle the problem is not in SZK. -/
theorem NeedsManyQueries.exists_oracle (h : NeedsManyQueries α β) (gap : ∀ n, β n < α n) :
    ∃ O, ¬ InSZKWith O (statisticalDifferenceRelativeTo O α β gap) := by
  have meagre := isMeagre_iUnion fun S : Sampler _ × Sampler _ => (h.isNowhereDense gap S.1 S.2).isMeagre
  obtain ⟨O, errs⟩ := (dense_of_mem_residual meagre).nonempty
  refine ⟨O, fun inSZK => ?_⟩
  obtain ⟨μ, ν, hμ, hν, decides⟩ := inSZKWith_iff_entropy_gap.1 inSZK
  obtain ⟨X, rfl⟩ := hμ.exists_sampler
  obtain ⟨Y, rfl⟩ := hν.exists_sampler
  exact errs (Set.mem_iUnion_of_mem (X, Y) decides)

end StatisticalDifference
