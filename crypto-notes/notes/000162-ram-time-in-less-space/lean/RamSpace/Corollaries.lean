import RamSpace.LowerBound
import RamSpace.Programs

/-! # The theorems for the textbook word RAM

A program is a word RAM with longer words (`programs_are_rams`), and the constant factor does not affect the bounds. -/

namespace RamSpace

open Complexity

theorem program_simulation : ProgramSimulation := by
  intro p format w K t constructible decides
  obtain ⟨c, ram⟩ := programs_are_rams p format
  obtain ⟨R, longer, same⟩ := ram w K t decides
  exact R.simulation_of_longer longer (fun n => (decides.1 n).2) constructible same

theorem scale_bits (x : List Bool) : WordRAM.scale (x.map Bool.toNat) = x.length := by
  suffices ∀ n, x.length ≤ n → (x.map Bool.toNat).foldr max n = n by simpa [WordRAM.scale] using this _ le_rfl
  induction x with
  | nil => exact fun _ _ => rfl
  | cons b x ih =>
    intro n (le : x.length + 1 ≤ n)
    have := b.toNat_lt
    rw [List.map_cons, List.foldr_cons, ih n (by omega)]
    omega

theorem program_logarithmic_words : ProgramLogarithmicWords := by
  intro M K t long outputs
  obtain ⟨k, le⟩ := spaceBound_of_log (M.factor + 1)
  have decides : ProgramDecides M.program .bitwise (fun n => (M.factor + 1) * (n.log2 + 1)) K t :=
    ⟨fun n => ⟨Nat.mul_pos M.factor.succ_pos n.log2.succ_pos,
      Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ M.factor.succ_pos))⟩,
    fun x => by simpa only [WordRAM.Machine.Outputs, WordRAM.Machine.wordLength, scale_bits, InputFormat.words] using outputs x⟩
  exact mem_DSPACE_of_le (program_simulation _ _ _ K t (spaceConstructible_log _) decides) k fun n =>
    le _ _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (long n))))

theorem program_lower_bound : ProgramLowerBound := by
  obtain ⟨K, linear, hard⟩ := lower_bound
  refine ⟨K, linear, fun p format w t ε hε short fast decides => ?_⟩
  obtain ⟨c, ram⟩ := programs_are_rams p format
  obtain ⟨R, longer, same⟩ := ram w K t decides
  exact hard R t ε hε (funext longer ▸ short.const_mul c) fast same

end RamSpace
