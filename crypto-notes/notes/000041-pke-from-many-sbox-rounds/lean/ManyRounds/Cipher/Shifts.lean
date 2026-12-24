import ManyRounds.Cipher.KnownPairs
import ManyRounds.Cipher.Rounds
import ManyRounds.Statements

/-! # The shifts form a Latin square

The word in row i and column c is fed by the columns c + i and c - i. At an odd width these two determine i and c. -/

noncomputable section
namespace ManyRounds
open Finset Function Complexity

variable {D u : ℕ}

/-- The two columns that feed a place of the array. -/
def feeders (p : Fin D × Fin D) : Cell D := fun s => if s = 0 then p.2 + p.1 else p.2 - p.1

theorem feeders_injective_in_column (c : Fin D) (s : Fin 2) : Injective fun i => feeders (i, c) s := fun i i' h => by
  have := c.neZero
  fin_cases s <;> simpa [feeders] using h

theorem feeders_injective_in_row (i : Fin D) (s : Fin 2) : Injective fun c => feeders (i, c) s := fun c c' h => by
  have := c.neZero
  fin_cases s <;> simpa [feeders] using h

theorem feeders_bijective (odd : Odd D) : Bijective (feeders (D := D)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun ⟨i, c⟩ ⟨i', c'⟩ h => ?_, by simp [pow_two]⟩
  have := c.neZero
  have twice : 2 • c = 2 • c' := by simpa [feeders, two_nsmul] using congrArg (fun β => β 0 + β 1) h
  obtain rfl : c = c' := (Nat.Coprime.nsmul_right_bijective (by simpa using odd)).1 twice
  rw [feeders_injective_in_column c 0 (congrFun h 0)]

theorem shifts_form_a_latin_square : Statements.ShiftsFormALatinSquare := by
  intro D u odd K M suitable
  let name := Equiv.ofBijective _ (feeders_bijective odd)
  -- In the column c, the row whose left half comes from a given column.
  let row (c : Fin D) := (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (feeders_injective_in_column c 0))).symm
  refine ⟨fun _ β => (name.symm β).2, fun _ s => ?latin,
    fun j c s c' k => M j c s (name.symm (Cell.fedBy s c c')).1 (row c k), fun j c s => ?suitable, name, ?same⟩
  case latin =>
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun β β' h => ?_, by simp [pow_two]⟩
    obtain ⟨⟨i, c⟩, rfl⟩ := name.surjective β
    obtain ⟨⟨i', c'⟩, rfl⟩ := name.surjective β'
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    rw [feeders_injective_in_column c s h]
  case suitable =>
    have rows : Injective fun c' => (name.symm (Cell.fedBy s c c')).1 := fun a b h => by
      have same : name (name.symm (Cell.fedBy s c a)) s = name (name.symm (Cell.fedBy s c b)) s := by simp
      suffices name.symm (Cell.fedBy s c a) = name.symm (Cell.fedBy s c b) by
        simpa using congrFun (name.symm.injective this) (s + 1)
      simp only at h
      generalize name.symm (Cell.fedBy s c a) = p, name.symm (Cell.fedBy s c b) = p' at *
      obtain ⟨⟨i, k⟩, i', k'⟩ := p, p'
      obtain rfl : i = i' := h
      exact congrArg _ (feeders_injective_in_row i s same)
    exact ⟨fun n r k hr hk => (suitable j c s).mds n _ _ (rows.comp hr) ((row c).injective.comp hk),
      fun i i' k k' hi hk => (suitable j c s).crossRatio _ _ _ _ (rows.ne hi) ((row c).injective.ne hk)⟩
  case same =>
    intro C r key x
    have linear (j : ℕ) (y : State D K) : shiftRows (mixColumns (M j) (y ∘ name)) = C.mix j y ∘ name := by
      funext ⟨i, c⟩ s
      have cell : Cell.fedBy s (name (i, c) s) (name (i, c) (s + 1)) = name (i, c) := halves_ext s (by simp) (by simp)
      have back (c k) : row c (name (k, c) 0) = k := (Equiv.symm_apply_eq _).2 rfl
      show ∑ k, M j (name (i, c) s) s i k * y (name (k, name (i, c) s)) s =
        ∑ γ with (name.symm γ).2 = name (i, c) s, M j _ s (name.symm (Cell.fedBy s _ _)).1 (row _ (γ 0)) * y γ s
      rw [cell, sum_filter, ← name.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, sum_ite_eq', mem_univ, ite_true, back]
    simp only [cipher, Design.cipher, network, Fin.foldl_eq_finRange_foldl]
    refine List.foldl_hom (fun x : State D K => x ∘ name) fun x j => ?_
    split
    · exact linear j fun β => key j β (x β)
    · rfl

/-- If the cipher of the introduction is secure, then so is some design. -/
theorem exists_secure_design (odd : Odd D) {K : BinaryField u} {M : ℕ → Fin D → Fin 2 → Matrix (Fin D) (Fin D) K}
    (suitable : ∀ j c s, IsSuitable (M j c s)) {r q Z : ℕ} (secure : KPA (cipher r M) q Z) :
    ∃ C : Design D u, KPA (C.cipher r) q Z := by
  obtain ⟨column, latin, matrix, suitable, name, same⟩ := shifts_form_a_latin_square D u odd K M suitable
  let blocks : State D K ≃ Block D K := name.symm.arrowCongr (.refl _)
  let keys : (Fin r → Cell D → Equiv.Perm (Word K)) ≃ (Fin r → Fin D × Fin D → Equiv.Perm (Word K)) :=
    .piCongrRight fun _ => name.symm.arrowCongr (.refl _)
  refine ⟨⟨K, column, latin, matrix, suitable⟩, secure.rename keys.symm blocks.symm
    (show IsProj fun (x : Block D K) β => x (name.symm β) by fun_prop) fun key x => ?_⟩
  obtain ⟨key, rfl⟩ := keys.surjective key
  obtain ⟨x, rfl⟩ := blocks.surjective x
  rw [keys.symm_apply_apply, blocks.symm_apply_apply]
  exact blocks.eq_symm_apply.2 (same r key x).symm

end ManyRounds
