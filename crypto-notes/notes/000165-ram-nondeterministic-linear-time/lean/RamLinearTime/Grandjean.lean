import RamLinearTime.Separation
import RamLinearTime.Grandjean.OnWordRAM
import RamLinearTime.Grandjean.OnAdditionRAM

/-!
# Grandjean's classes (Section 8)

A word RAM can follow an addition RAM step by step, and an addition RAM that may guess can follow a word RAM (Lemma 8.2). So the hard
language of Theorem 1.1 is in `NLIN`, and neither it nor any language to which it reduces is easy.
-/

namespace RamLinearTime

open Complexity.WordRAM

variable {L L' : Language}

/-- **Section 8.** -/
theorem modelsCompared : ModelsCompared := ⟨DLIN_subset_DTIME, NLIN_subset_NTIME.antisymm NTIME_subset_NLIN⟩

theorem WordReduces.eventuallyEasy (h : WordReduces L L') (easy : Easy L') : EventuallyEasy L := by
  obtain ⟨M', F, decides, small⟩ := easy
  obtain ⟨f, reduces, ⟨K, short⟩, listed⟩ := h
  obtain ⟨G, small, covers⟩ := Small.stretch small K
  obtain ⟨M, C, outputs⟩ := (decided_of_outputs (T := fun x => G x.length) (fun x => decides (f x))
    (listed.mono (.of_le fun x => (covers _).1)) (.of_le fun x => (covers _).2 _ (short x))).exists_machine
  refine ⟨M, fun n => C * 3 * G n, 0, small.const_mul _, fun x _ => ?_⟩
  rw [reduces x]
  refine (outputs x).mono ((Nat.mul_le_mul_left C ?_).trans_eq (mul_assoc ..).symm)
  rw [x.scale_eq]
  linarith [(covers x.length).1, x.length.log2_le_self, show 2 ≤ x.length from x.two_le]

/-- **Corollary 1.2.** -/
theorem grandjeanSeparation : GrandjeanSeparation := by
  obtain ⟨L, mem, hard⟩ := exists_hard
  replace mem : L ∈ NLIN := NTIME_subset_NLIN mem
  exact ⟨⟨DLIN_subset_DTIME.trans (DTIME_subset_NTIME.trans NTIME_subset_NLIN),
      fun all => hard (easy_of_mem_DTIME (DLIN_subset_DTIME (all mem))).eventuallyEasy⟩,
    fun L' reduces easy => hard ((reduces L mem).wordReduces.eventuallyEasy easy)⟩

end RamLinearTime
