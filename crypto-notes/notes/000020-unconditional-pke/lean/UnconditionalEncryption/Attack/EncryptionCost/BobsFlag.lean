import UnconditionalEncryption.GoodSystems.Solutions

/-!
# Bob's flag depends on a constant fraction of the table

By (Weight), the outer puzzles between them select 1/16 of the rows, and the inner identifiers between them involve 1/16 of a
row. By (Independence), flipping such a cell can make two identifiers collide. At least half of these cells lie outside a given puzzle of
Alice's, so that her message stays the same.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Matrix

namespace PuzzleSystem
variable {H L : ℕ} {S : PuzzleSystem H L}

/-- At 1/16 of the places, the string enters bit number `i` of some solution. -/
theorem Good.exists_places (good : S.Good) (many : H ≤ 2 ^ S.m) (i : Fin (L + 1)) :
    ∃ s : Finset S.Place, S.blocks * H ≤ 16 * #s ∧ ∀ p ∈ s, ∃ a, S.pos a p.1 = p.2 ∧ S.vec a p.1 i ≠ 0 := by
  refine ⟨_, good.weight (fun _ => Pi.single i 1) (many.trans_eq (by simp [hammingNorm])), fun p mem => ?_⟩
  obtain ⟨a, -, nonzero⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 mem).2
  exact ⟨a, by simpa [single_dotProduct] using nonzero⟩

/-- Take a place that enters some identifier and that the puzzle `a'` does not read. Flipping it can make the identifier of `a'`
ambiguous. -/
theorem Good.exists_critical_string (good : S.Good) {p : S.Place} {a a' : S.Puzzle} {i : Fin L}
    (reads : S.pos a p.1 = p.2) (enters : S.vec a p.1 i.castSucc ≠ 0) (avoids : S.pos a' p.1 ≠ p.2) :
    ∃ b, S.solution b a' = 0 ∧ S.solution (b + Pi.single p 1) a' = 0 ∧
      ¬S.Ambiguous b 0 ∧ S.Ambiguous (b + Pi.single p 1) 0 := by
  let change := S.solution (Pi.single p 1)
  have entry (c : S.Puzzle) (k : Fin (L + 1)) : change c k = if S.pos c p.1 = p.2 then S.vec c p.1 k else 0 := by
    have entry : S.matrix (c, k) ⬝ᵥ Pi.single p 1 = change c k := congrFun (S.matrix_mulVec _) (c, k)
    rw [← entry, dotProduct_single_one, matrix, of_apply]
  have changed : change a i.castSucc ≠ 0 := by rwa [entry, ite_eq_left reads]
  have unchanged : change a' = 0 := funext fun k => (entry a' k).trans (ite_eq_right avoids)
  have other : a ≠ a' := fun eq => avoids (eq ▸ reads)
  obtain ⟨b, solutions⟩ := good.solution_surjective fun c => if c = a ∨ c = a' then -change c else 1
  have after (c : S.Puzzle) (mem : c = a ∨ c = a') : S.solution (b + Pi.single p 1) c = 0 := by
    simp only [solution_add, solutions, mem, ite_true, change, neg_add_cancel]
  refine ⟨b, by simp [solutions, unchanged], after a' (.inr rfl), fun ⟨c, c', ne, zero, zero'⟩ => ?_,
    a, a', other, congrArg identifier (after a (.inl rfl)), congrArg identifier (after a' (.inr rfl))⟩
  have only (c : S.Puzzle) (zero : identifier (S.solution b c) = 0) : c = a' := by
    have first : S.solution b c i.castSucc = 0 := congrFun zero i
    by_contra ne
    by_cases eq : c = a
    · exact changed (neg_eq_zero.1 (by simpa only [solutions, eq, true_or, ite_true, Pi.neg_apply] using first))
    · simp [solutions, eq, ne] at first
  exact ne ((only c zero).trans (only c' zero').symm)

end PuzzleSystem

/-- For 1/512 of the cells, flipping the cell can change Bob's flag while Alice's message stays the same. -/
theorem Protocol.IsStandard.exists_critical_cells {P : Protocol} {h : ℕ} (std : P.IsStandard h) (sparse : 5 ≤ h) :
    ∃ cells : Finset P.Cell, P.N ≤ 512 * #cells ∧ ∀ c ∈ cells, ∃ b α γ,
      P.aliceMessage (b + Pi.single c 1) α = P.aliceMessage b α ∧
      (P.bobMessage b (P.aliceMessage b α) γ).2 ≠ (P.bobMessage (b + Pi.single c 1) (P.aliceMessage b α) γ).2 := by
  have many {m : ℕ} (le : h ≤ m) : P.H ≤ 2 ^ m := std.H_eq.trans_le (Nat.pow_le_pow_right two_pos le)
  let i : Fin P.L := ⟨0, by rw [std.L_eq]; omega⟩
  obtain ⟨rows, many_rows, selected⟩ := std.outer_good.exists_places (many (by rw [std.outer_m]; omega)) 0
  obtain ⟨places, many_places, entered⟩ := std.inner_good.exists_places (many (by rw [std.inner_m]; omega)) i.castSucc
  -- Alice takes the puzzle 0 in every row. Leave out the places that it reads.
  let hers : Finset P.inner.Place := univ.image fun j => (j, P.inner.pos 0 j)
  have many_others : P.inner.blocks * P.H ≤ 32 * #(places \ hers) := by
    have split : #places ≤ #(places \ hers) + #hers := card_le_card_sdiff_add_card
    have few : #hers ≤ P.inner.blocks := card_image_le.trans_eq (by simp)
    have long : P.inner.blocks * 2 ^ 5 ≤ P.inner.blocks * P.H :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right two_pos sparse).trans_eq std.H_eq.symm)
    linarith
  refine ⟨rows ×ˢ (places \ hers), (Nat.mul_le_mul many_rows many_others).trans_eq (by rw [card_product]; ring), ?_⟩
  rintro ⟨u, p⟩ mem
  obtain ⟨γ, selects, -⟩ := selected u (mem_product.1 mem).1
  obtain ⟨critical, other⟩ := mem_sdiff.1 (mem_product.1 mem).2
  obtain ⟨a, reads, enters⟩ := entered p critical
  obtain ⟨b, solved, kept, before, after⟩ := std.inner_good.exists_critical_string (a' := 0) reads enters
    fun eq => other (mem_image.2 ⟨p.1, mem_univ _, Prod.ext rfl eq⟩)
  -- Put this string in every row.
  let table : P.Table := fun c => b c.2
  have flipped : row (table + Pi.single (u, p) 1) u = b + Pi.single p 1 := by
    funext p'
    simp [row, table, Pi.single_apply]
  have same (u' : P.Row) : P.inner.solution (row (table + Pi.single (u, p) 1) u') 0 = P.inner.solution (row table u') 0 := by
    by_cases here : u' = u
    · rw [here, flipped]
      exact kept.trans solved.symm
    · exact congrArg (P.inner.solution · 0) (funext fun p' => by simp [row, here])
  have hidden : (P.hiddenBits (table + Pi.single (u, p) 1) fun _ => 0) = P.hiddenBits table fun _ => 0 :=
    funext fun u' => congrArg hiddenBit (same u')
  have sent (u' : P.Row) : (P.aliceMessage table fun _ => 0).1 u' = 0 := congrArg identifier solved
  have unset : (P.bobMessage table (P.aliceMessage table fun _ => 0) γ).2 = 0 :=
    flag_eq_zero.2 fun ⟨_, ambiguous⟩ => before (by rwa [sent] at ambiguous)
  refine ⟨table, fun _ => 0, γ, Prod.ext (funext fun u' => congrArg identifier (same u')) ?_,
    fun equal => flag_eq_zero.1 (equal.symm.trans unset) ⟨u.1, ?_⟩⟩
  · unfold aliceMessage
    rw [hidden]
  · rw [sent, selects, flipped]
    exact after

end UnconditionalEncryption
