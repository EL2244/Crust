import PermutedCodes.Binary.Images
import PermutedCodes.Counterexample
import PermutedCodes.Explicit
import PermutedCodes.FewEntries
import Shared.Algebra.Fields.Defs

/-!
# A binary counterexample (Corollary 8.2)

Write the codes of Theorem 1.3 in bits. They stay explicit, their dual distance does not drop, and Theorem 8.1(b)
recognizes them.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset Filter Module

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {N b : ℕ}

/-- Any `d` bits belong to at most `d` symbols, on which the code takes all values. -/
theorem lt_dualDistance_binaryImage (B : Fin N → Basis (Fin b) (ZMod 2) K) {C : LinearCode K (Fin N)} {d : ℕ}
    (h : d < dualDistance C) : d < dualDistance (binaryImage B C) := lt_dualDistance_iff.2 fun S few y => by
  obtain ⟨c, hc, agree⟩ := lt_dualDistance_iff.1 h (S.image fun p => (finProdFinEquiv.symm p).1) (card_image_le.trans few)
    fun i => (B i).equivFun.symm fun u => y (finProdFinEquiv (i, u))
  refine ⟨toBits B c, Submodule.mem_map_of_mem hc, fun p hp => ?_⟩
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective p
  rw [toBits_apply, agree _ (mem_image.2 ⟨_, hp, by rw [Equiv.symm_apply_apply]⟩), LinearEquiv.apply_symm_apply]

/-- The multiples of the rows of a generator matrix, written in bits, span the binary image. -/
theorem CodeFamily.Explicit.inBits [Fintype K] [Coded K] [NeZero b] {C : CodeFamily K} (h : C.Explicit)
    (B : Basis (Fin b) (ZMod 2) K) : (C.inBits B).Explicit := by
  obtain ⟨hN, G, hG, spans⟩ := h
  replace hN := hN.ptime
  replace hG := hG.ptime
  refine CodeFamily.explicit_of_spanning (C.inBits B) (ι := fun n => K × Fin (C.code n).dim) (by dsimp only; polytime)
    (v := fun n p => toBits (fun _ => B) (p.1 • G n p.2)) ?_ fun n => le_antisymm ?_ (Submodule.span_le.2 ?_)
  · have rows := hG.rows.listed
    have bit {α : Type} {e : α → Tree} {a : α → K} (ha : PTime e a) : PTime e fun x => B.equivFun (a x) :=
      ha.finiteCases (f := fun _ a => B.equivFun a) fun _ => .const _
    show PTime enc fun n (p : K × Fin (C.code n).dim) (i : Fin (C.N n * b)) =>
      B.equivFun (p.1 * G n p.2 (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
    polytime
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 ((spans n).le hc)
    rw [map_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨(a j, j), rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact Submodule.mem_map_of_mem ((C.code n).smul_mem p.1 ((spans n).ge (Submodule.subset_span ⟨p.2, rfl⟩)))

/-- **Corollary 8.2.** -/
theorem binary_counterexample : BinaryCounterexample := by
  obtain ⟨K, _, _, _, card, rank⟩ : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K),
      Fintype.card K = 2 ^ 6 ∧ finrank (ZMod 2) K = 6 :=
    ⟨GaloisField 2 6, _, _, _, GaloisField.fintype_card 2 6 (by norm_num), GaloisField.finrank 2 (by norm_num)⟩
  let _ : Coded K := .comap (Fintype.equivFin K) (Equiv.injective _)
  have B := finBasisOfFinrankEq (ZMod 2) K rank
  obtain ⟨C, explicit, parameters, tower⟩ := F64.exists_codes card
  obtain ⟨η, pos, k, c, A, fast, recognizes⟩ := all_binary_images K 6 card (17 / 56) (by norm_num)
  have algebraic (n) := F64.isAGCode (tower n)
  refine ⟨C.inBits B, A, explicit.inBits B, fast, ⟨K, _, _, B, C, rfl, algebraic⟩, fun n hn => ?_, η, pos, k, fun Q hQ => ?_⟩
  · obtain ⟨lower, upper, distance⟩ := parameters n hn
    dsimp only
    exact ⟨by omega, by omega, lt_dualDistance_binaryImage _ ((show C.N n / 56 = C.N n * 6 / 336 by omega) ▸ distance)⟩
  have long := tendsto_length (by norm_num) fun n hn => (parameters n hn).1
  have log : Tendsto (fun N : ℕ => Real.logb 2 N) atTop atTop := by growth
  refine tendsto_adv ((tendsto_const_nhds (x := c)).div_atTop (log.comp long)) ?_
  filter_upwards [hQ, long.eventually_ge_atTop 2] with n hQ hN
  exact (recognizes _ hN (C.code n) _ (algebraic n) η ⟨pos.le, le_rfl⟩ _ hQ).1

end PermutedCodes
