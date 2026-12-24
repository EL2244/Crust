import WhiteBox.Ideal
import WhiteBox.Statements.Sanity

/-! # The hypothesis of the main theorem can be met -/

namespace WhiteBox
open Complexity Cryptography Filter

/-- `t + 1` tables of two one-bit entries, in a wide block. -/
def manyTables (t : ℕ) : Params where
  n := 4 * t + 2
  L := t + 1
  a := 1
  b := 1
  n' := 0
  op _ := .xor 1
  positive := by omega
  fits := by omega

theorem manyTables_isEfficient : Params.IsEfficient manyTables :=
  have xor : PTime (ext enc fun t : ℕ => Fin (t + 1) × Str 1 × Str 1)
      fun x => (x.2.2.1 + x.2.2.2, x.2.2.1 - x.2.2.2, x.2.2.2 - x.2.2.1) := by ptime
  ⟨PTime.polyTime (by simp only [manyTables]; ptime), efficient_iff.2 xor⟩

/-- Their number is more than logarithmic. -/
theorem manyTables_many : Tendsto (fun t : ℕ => (manyTables t).L / Real.log t) atTop atTop := by
  refine ((Real.tendsto_mul_exp_add_div_pow_atTop 1 1 1 one_pos).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t pos
  simp [manyTables, Real.exp_log, pos]

theorem the_hypothesis_can_be_met : TheHypothesisCanBeMet := by
  obtain ⟨O, G, ⟨params, sizes, key, pub, round, inverse, program⟩, ⟨correct, pseudorandom, d, unbreakable⟩, -, compiler, -⟩ :=
    ideal_compilers_exist manyTables manyTables_isEfficient manyTables_many (fun t => by simp only [manyTables]; omega)
      fun _ => false
  exact ⟨O, _, G, ⟨params, sizes, key, pub, round, inverse, program⟩,
    ⟨correct, fun D hD => pseudorandom D (hD.of_join_self _), d, fun A hA => unbreakable A (hA.of_join_self _)⟩,
    fun t => ⟨(compiler t).1, fun _ => rfl, rfl, rfl⟩⟩

end WhiteBox
