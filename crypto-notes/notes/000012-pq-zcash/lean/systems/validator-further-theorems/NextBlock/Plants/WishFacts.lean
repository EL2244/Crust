import NextBlock.Plants.GuardedWish
import Planted.ChainFacts
/-! The facts of GuardedWish, checked by the kernel. -/
set_option Elab.async false
set_option synthInstance.maxSize 2000
namespace ByteValidator.PlantedCases
open Kernel
attribute [local instance] Option.decidableExistsMem
theorem Fct.of {bs o l m} (h : ∃ ch ∈ parse c0 bs, Small c0 ch ∧ ch.len < 2 ^ 25 ∧ ch.txs.length = m ∧ (wish o l).Guard c0 ch [zero 32] e1 ∧
    spread (pubs c0 ch [] ++ under c0 o ++ tried c0 (wish o l) ch) (o.kx c0 ++ c0.pid) (wd (o.cm c0) 0) = true) : Fct (bs, wish o l) m :=
  h.imp fun _ ⟨a, b, c, d, e, h⟩ => ⟨a, b, c, d, e, spread_ok h fun _ m =>
    (List.mem_append.1 m).elim (fun m => (pubs_one m).imp_left (List.mem_append_left _)) fun m => .inl (List.mem_append_right _ m)⟩
fast tried wish tA tB A1 n2 Note.kx
theorem fctA : Fct tA 0 := .of (by delta Wish.Guard; fast_decide)
theorem fctB : Fct tB 1 := .of (by delta Wish.Guard; fast_decide)
/-- Control: once the note's name is filed, the wish to spend it is outside the guard. -/
theorem spent : ¬ ∃ ch ∈ parse c0 tB.1, tA.2.Guard c0 ch [zero 32] e1 := by delta Wish.Guard; fast_decide
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.fctB
#print axioms ByteValidator.PlantedCases.spent
