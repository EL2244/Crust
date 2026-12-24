import UnconditionalEncryption.GoodSystems.Solutions
import Shared.Probability.Uniform

/-!
# The flags are rare

On a uniform table, the rows and the column of hidden bits are uniform, and two given puzzles have the same identifier with
probability `2⁻ᴸ`. A union bound gives (11.3).
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset

/-- A linear map onto a group takes a uniform element to a uniform element. -/
theorem pr_comp_of_surjective {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B] {f : A → B}
    (linear : ∀ x y, f (x + y) = f x + f y) (onto : Function.Surjective f) (E : B → Prop) :
    ((unif A).pr fun x => E (f x)) = (unif B).pr E :=
  pr_unif_comp (law_of_surjective (AddMonoidHom.mk' f linear) onto) E

namespace PuzzleSystem
variable {H L : ℕ} {S : PuzzleSystem H L}

theorem Good.pr_same_identifier (good : S.Good) {a a' : S.Puzzle} (ne : a' ≠ a) :
    ((unif (S.Place → F2)).pr fun b => identifier (S.solution b a) = identifier (S.solution b a')) = 1 / 2 ^ L := by
  let difference (b : S.Place → F2) : Str L := identifier (S.solution b a) - identifier (S.solution b a')
  have linear (b b' : S.Place → F2) : difference (b + b') = difference b + difference b' := by
    simp only [difference, solution_add]
    exact add_sub_add_comm (identifier (S.solution b a)) (identifier (S.solution b' a)) _ _
  have onto : Function.Surjective difference := fun y => by
    obtain ⟨b, hb⟩ := good.solution_surjective fun c => withHidden (if c = a then y else 0) 0
    exact ⟨b, by simp [difference, hb, ne]⟩
  calc _ = (unif (S.Place → F2)).pr fun b => difference b = 0 := Law.pr_congr _ fun b => sub_eq_zero.symm
    _ = 1 / 2 ^ L := by rw [pr_comp_of_surjective linear onto (· = 0), pr_unif_eq]; simp

/-- The identifier of a given puzzle is rarely ambiguous. -/
theorem Good.pr_ambiguous (good : S.Good) (a : S.Puzzle) :
    ((unif (S.Place → F2)).pr fun b => S.Ambiguous b (identifier (S.solution b a))) ≤ 2 ^ S.m / 2 ^ L :=
  calc _ ≤ (unif (S.Place → F2)).pr fun b =>
          ∃ a' ∈ univ.erase a, identifier (S.solution b a) = identifier (S.solution b a') := by
        refine Law.pr_mono _ fun b ⟨c, c', ne, same, same'⟩ => ?_
        by_cases first : c = a
        · exact ⟨c', mem_erase.2 ⟨first ▸ ne.symm, mem_univ _⟩, same'.symm⟩
        · exact ⟨c, mem_erase.2 ⟨first, mem_univ _⟩, same.symm⟩
    _ ≤ #(univ.erase a) * (1 / 2 ^ L) :=
        Law.pr_exists_mem_le_card_mul _ _ fun a' mem => (good.pr_same_identifier (ne_of_mem_erase mem)).le
    _ ≤ Fintype.card S.Puzzle * (1 / 2 ^ L) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (by positivity)
    _ = 2 ^ S.m / 2 ^ L := by simp [div_eq_mul_inv]

theorem Good.pr_hasClash (good : S.Good) : (unif (S.Place → F2)).pr S.HasClash ≤ 2 ^ S.m * (2 ^ S.m / 2 ^ L) :=
  calc _ ≤ (unif (S.Place → F2)).pr fun b => ∃ a, S.Ambiguous b (identifier (S.solution b a)) :=
        Law.pr_mono _ fun _ ⟨a, a', ne, same⟩ => ⟨a, a, a', ne, rfl, same.symm⟩
    _ ≤ Fintype.card S.Puzzle * (2 ^ S.m / 2 ^ L) := Law.pr_exists_le_card_mul_const _ good.pr_ambiguous
    _ = 2 ^ S.m * (2 ^ S.m / 2 ^ L) := by simp

end PuzzleSystem

namespace Protocol
variable (P : Protocol)

/-- Unless this happens, neither party sets a flag. -/
def Unlucky (b : P.Table) (α : P.AliceCoins) : Prop :=
  (∃ u, P.inner.Ambiguous (row b u) ((P.aliceMessage b α).1 u)) ∨ P.outer.HasClash (P.hiddenBits b α)

variable {P}

theorem pr_unlucky_le (outer : P.outer.Good) (inner : P.inner.Good) (α : P.AliceCoins) :
    ((unif P.Table).pr fun b => P.Unlucky b α) ≤
      Fintype.card P.Row * (2 ^ P.inner.m / 2 ^ P.L) + 2 ^ P.outer.m * (2 ^ P.outer.m / 2 ^ P.L) := by
  refine (Law.pr_or_le _ _ _).trans (add_le_add (Law.pr_exists_le_card_mul_const _ fun u => ?row) ?column)
  case row =>
    exact (pr_comp_of_surjective (f := fun b : P.Table => row b u) (fun _ _ => rfl) (fun c => ⟨fun p => c p.2, rfl⟩)
      fun c => P.inner.Ambiguous c (identifier (P.inner.solution c (α u)))).trans_le (inner.pr_ambiguous (α u))
  case column =>
    refine (pr_comp_of_surjective (f := fun b => P.hiddenBits b α) (fun b b' => ?_) (fun η => ?_) _).trans_le
      outer.pr_hasClash
    · exact funext fun u => congrArg hiddenBit (P.inner.solution_add (row b u) (row b' u) (α u))
    · choose b hb using fun u => inner.solution_surjective fun _ _ => η u
      exact ⟨fun c => b c.1 c.2, funext fun u => congrArg hiddenBit (congrFun (hb u) (α u))⟩

/-- Inequality (11.3). -/
theorem IsStandard.pr_unlucky_le {h : ℕ} (std : P.IsStandard h) (α : P.AliceCoins) :
    ((unif P.Table).pr fun b => P.Unlucky b α) ≤ 1 / 200 := by
  have rows : (Fintype.card P.Row : ℝ) * 2 ^ P.inner.m * 256 = 2 ^ P.L := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, std.outer_blocks, std.outer_m, std.inner_m, std.H_eq, std.L_eq]
    push_cast
    ring
  have column : (2 : ℝ) ^ P.outer.m * 2 ^ P.outer.m * 2 ^ 10 ≤ 2 ^ P.L := by
    rw [← pow_add, ← pow_add, std.outer_m, std.L_eq]
    exact pow_le_pow_right₀ one_le_two (by omega)
  refine (Protocol.pr_unlucky_le std.outer_good std.inner_good α).trans ?_
  have pos : (0 : ℝ) < 2 ^ P.L := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ pos]
  linarith

end Protocol
end UnconditionalEncryption
