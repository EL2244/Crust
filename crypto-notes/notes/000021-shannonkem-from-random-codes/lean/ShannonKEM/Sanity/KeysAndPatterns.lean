import ShannonKEM.Bridge.Sampler
import ShannonKEM.Correctness.Exchange
import ShannonKEM.Correctness.Levels
/-!
# Generated keys, and test patterns
-/
namespace ShannonKEM.KEM.Sanity
open Params Correctness

/-- Every key that KeyGen returns meets the premises of `EveryKeyRarelyFails`. -/
theorem generated_keys_qualify : ∀ P ∈ [shannonKEM1, shannonKEM3, shannonKEM5],
    ∀ (H : P.Hash) s₀ sk, keyGen H s₀ = some sk →
      (∀ i, P.HasWeight (sk.vectors i)) ∧ Slots.PassesOverlapTest P.overlap sk.vectors := by
  intro P specified H s₀ sk generated
  have room : P.t ≤ P.k + P.k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at specified
    rcases specified with rfl | rfl | rfl <;> decide
  obtain ⟨vectors, found, rfl⟩ := Option.map_eq_some_iff.1 generated
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
  exact ⟨fun i => Bridge.hasWeight_iff.2 (Slots.words8 room _ i).2,
    by simpa using List.find?_some found⟩

/-- KeyGen runs out of its 100 candidates with probability at most 2^-384. -/
theorem keyGen_rarely_runs_out : ∀ P ∈ [shannonKEM1, shannonKEM3, shannonKEM5], ∀ s₀,
    (unif P.Hash).pr (keyGen · s₀ = none) ≤ 1 / 2 ^ 384 := by
  have each {P : Params} {δ δ' : ℝ} (fits : Fits P) (rates : KeyRates P δ δ') (s₀) :
      (unif P.Hash).pr (keyGen · s₀ = none) ≤ 1 / 2 ^ 384 := by
    classical
    refine le_of_eq_of_le ?_ rates.rejection
    rw [Law.pr_eq, Law.pr_eq, ← ex_keyVectors fits s₀ fun e =>
      if ¬ Slots.PassesOverlapTest P.overlap e then 1 else 0]
    exact Law.ex_congr _ fun H => by rw [keyGen_eq]; split_ifs <;> simp_all
  simp only [List.forall_mem_cons]
  exact ⟨each fits1 rates1, each fits3 rates3, each fits5 rates5, nofun⟩

/-- A pattern for the first polynomial of ShannonKEM-1 that keeps the blocks `a` and `b` of 13, with the
ranks `r` and 0. -/
def twoBlocks (a b : Fin 13) (r : ℕ) : ReedSolomon.TestPattern 13 :=
  fun i => if i = a then some r else if i = b then some 0 else none

/-- The limits of the decoder bite. Rank 31 is tried in the second block and rank 32 is not. If the
unaltered block comes after two altered ones, rank 15 is tried and rank 16 is not. -/
theorem patterns_at_the_limit :
    code1.first.Allows (·.1) (twoBlocks 1 0 31) ∧ ¬ code1.first.Allows (·.1) (twoBlocks 1 0 32) ∧
    code1.first.Allows (·.1) (twoBlocks 0 2 15) ∧ ¬ code1.first.Allows (·.1) (twoBlocks 0 2 16) := by
  unfold ReedSolomon.Level.Allows
  decide +kernel

end ShannonKEM.KEM.Sanity
