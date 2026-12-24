import LinearLength.Background.Scaling
import Shared.Cryptography.Indist

/-!
# Reductions that act on each block separately

A block has a constant number of bits. So any randomized map on it can be drawn in advance as a table of constant size,
and applying such maps to all the blocks takes `O(M)` gates.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography

variable {K ι α β : Type} [Field K] [Finite K] [Fintype ι] [Bits α] [Bits β] {k S : ℕ} {η ε : ℝ}

/-- The equations of one block, each divided by its first coefficient. The secret has the values `x` in the block. -/
def blockEquations (pattern : ι → Fin 3 → Fin k) (η : ℝ) (x : Fin k → K) : Law (ι → K × K × K) :=
  Law.pi fun l => monicEquation η (x ∘ pattern l)

variable (α β) in
/-- The number of gates with which a circuit can look up any map from `α` to `β`. -/
def tableSize : ℕ := Nat.card α * (len α + 2 * len β)

/-- Applying a randomized map to each entry costs a constant number of gates for each entry. -/
theorem indist_blockwise {E : Type} [Fintype E] [Finite α] [Faithful α] {μ ν : Law (E → α)}
    (alike : μ ≈[S + Fintype.card E * tableSize α β, ε] ν) (f : E → α → Law β) :
    (μ.bind fun a => Law.pi fun e => f e (a e)) ≈[S, ε] ν.bind fun a => Law.pi fun e => f e (a e) := by
  have := Fintype.ofFinite α
  let tables : Law (E → α → β) := Law.pi fun e => Law.pi (f e)
  have look_up (a : E → α) : Law.pi (fun e => f e (a e)) = tables.map fun table e => table e (a e) := by
    simpa only [Law.pi_map_apply] using Law.pi_map (fun e => Law.pi (f e)) fun e table => table (a e)
  have in_advance (μ : Law (E → α)) :
      (μ.bind fun a => Law.pi fun e => f e (a e)) = tables.bind fun table => μ.map fun a e => table e (a e) := by
    simp only [look_up]
    exact Law.bind_comm ..
  rw [in_advance, in_advance]
  rw [tableSize, Nat.card_eq_fintype_card] at alike
  exact .bind _ fun table => alike.map (.pi_const fun e => (HasCirc.table (table e)).comp_proj (by fun_prop)) le_rfl

/-- If 3LIN looks random on a list with some triples from every block, then the noise rate of their equations can be
raised to `1` unnoticed, whatever is done with each block afterwards. -/
theorem LooksRandom.blockwise [Bits K] [Faithful K] {H : Hypergraph k} {pattern : ι → Fin 3 → Fin k} {distinct} {c : ℕ}
    (hard : LooksRandom (H.triples pattern distinct) (nonzero K) η (S + c * H.M) ε)
    (enough : tableSize (ι → Equation K) β ≤ c) (f : H.Edge → (ι → K × K × K) → Law β) :
    let experiment η := (unif (H.Unknown → K)).bind fun x =>
      Law.pi fun e => (blockEquations pattern η (x ∘ H.unknown e)).bind (f e)
    experiment η ≈[S, ε] experiment 1 := by
  intro experiment
  have reduction (η : ℝ) : experiment η =
      ((noisyEquations (H.triples pattern distinct) (nonzero K) η).map fun y e l => y (e, l)).bind fun y =>
        Law.pi fun e => f e fun l => divided (y e l) := by
    simp only [experiment, blockEquations, ← noisyEquation_map_divided, Law.pi_map, Law.map_bind, Law.pi_bind]
    simp only [noisyEquations, Law.pi_uncurry]
    rfl
  rw [reduction, reduction, noisyEquations_one]
  refine indist_blockwise (.map_proj (Indist.mono hard ?_ le_rfl) ?_) fun e (y : ι → _) => f e fun l => divided (y l)
  · exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ enough).trans_eq (mul_comm ..)) S
  · fun_prop

end LinearLength
