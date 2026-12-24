import RandomizedEncodings.Stacking.Public

/-!
# Shifting a table by swapping its halves (Lemma 8.9)

A shift by an address of `n` bits is `n` swaps in a row. After each swap the encoder masks the table by a random one,
and goes on with the mask. A swap costs one label for each cell.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity Finset

namespace Swaps

variable {P S : Type} {n : ℕ} (order : P ≃ Fin n) (s : S → P → F2)

/-- What is left of the shift by `τ` after `i` swaps. -/
def remaining (τ : P → F2) (i : ℕ) : P → F2 := fun l => if i ≤ order l then τ l else 0

variable [DecidableEq P]

theorem remaining_succ (τ : P → F2) (i : Fin n) :
    remaining order τ (i + 1) + Pi.single (order.symm i) (τ (order.symm i)) = remaining order τ i := by
  funext l
  simp only [remaining, Pi.add_apply, Pi.single_apply, Equiv.eq_symm_apply]
  grind

/-- The table `z 0` is to be shifted, and the others are masks. The results are the masked tables after each swap, and
the wanted entries of the last mask. -/
def results (τ : P → F2) (z : Fin (n + 1) → (P → F2) → F2) : Fin n × (P → F2) ⊕ S → F2
  | .inl (i, c) => z i.castSucc (c + Pi.single (order.symm i) (τ (order.symm i))) + z i.succ c
  | .inr σ => z (Fin.last n) (s σ)

/-- The decoder follows an entry through the swaps. -/
def decode (τ : P → F2) (w : Fin n × (P → F2) ⊕ S → F2) (σ : S) : F2 :=
  ∑ i : Fin n, w (.inl (i, s σ + remaining order τ (i + 1))) + w (.inr σ)

/-- Each mask occurs twice along the way. -/
theorem decode_results (τ : P → F2) (z : Fin (n + 1) → (P → F2) → F2) (σ : S) :
    decode order s τ (results order s τ z) σ = z 0 (s σ + τ) := by
  have first : remaining order τ 0 = τ := funext fun _ => ite_eq_left (Nat.zero_le _)
  have last : remaining order τ n = 0 := funext fun l => ite_eq_right (not_le.2 (order l).2)
  have telescope := (Fin.sum_univ_castSucc fun i => z i (s σ + remaining order τ i)).symm.trans (Fin.sum_univ_succ _)
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, first, last, add_zero] at telescope
  simp only [decode, results, add_assoc (s σ), remaining_succ, sum_add_distrib]
  rw [add_right_comm, telescope, Complexity.add_add_cancel_right]

/-- The results determine the masks in turn. -/
theorem masks_determined {τ : P → F2} {z z' : Fin (n + 1) → (P → F2) → F2} (first : z 0 = z' 0)
    (h : results order s τ z = results order s τ z') (i : Fin (n + 1)) : z i = z' i := by
  induction i using Fin.induction with
  | zero => exact first
  | succ i ih => exact funext fun c => by simpa only [results, ih, add_right_inj] using congrFun h (.inl (i, c))

end Swaps

variable {Y Ω : Type} {ν p : ℕ}

/-- **Lemma 8.9.** Shift calls have a linear encoding with public state by one label for each address bit and cell, and
one for each result. -/
theorem batches_from_labels [hΩ : Nonempty Ω] {A P S : Type} [Finite A] [Finite P] [Finite S] (q : Ω → Y → F2)
    (ω : A → P → Ω) (s : A → S → P → F2) (hP : Nat.card P ≤ p) :
    ∃ (κ : Type) (_ : Finite κ) (symbol : κ → Ω), Nat.card κ ≤ Nat.card A * ν * (p * 2 ^ Nat.card P + Nat.card S) ∧
      LinearlyEncodes q (batches q ν ω s fun _ (_ : Unit) => 1) (calls fun j => label (q (symbol j))) (3 * p + 1) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card P = n := ⟨_, rfl⟩
  have order : P ≃ Fin n := Finite.equivFinOfCardEq hn
  let address (α : A) (x : Y × S) : P → F2 := s α x.2 + fun l => q (ω α l) x.1
  let tables (a : Y → A × Fin ν × S → F2) (r : (A × Fin ν) × Fin n × (P → F2) → F2) (j : A × Fin ν) :
      Fin (n + 1) → (P → F2) → F2 :=
    Fin.cases (table (address j.1) fun x => a x.1 (j.1, j.2, x.2)) fun i c => r (j, i, c)
  have tables_add (a a' r r' j i c) : tables (a + a') (r + r') j i c = tables a r j i c + tables a' r' j i c := by
    cases i using Fin.cases <;> simp only [tables, Fin.cases_zero, Fin.cases_succ, Pi.add_apply, table_add]
  refine ⟨(A × Fin ν) × (Fin n × (P → F2) ⊕ S), inferInstance,
    fun j => j.2.elim (fun i => ω j.1.1 (order.symm i.1)) fun _ => hΩ.some, ?_,
    (A × Fin ν) × Fin n × (P → F2), inferInstance,
    fun a r y j => Swaps.results order (s j.1.1) (fun l => q (ω j.1.1 l) y) (tables a r j.1) j.2,
    fun x w i => Swaps.decode order (s i.1) (fun l => x (ω i.1 l)) (fun j => w ((i.1, i.2.1), j)) i.2.2,
    ⟨?coins, ?labels, ?correct, ?injective⟩, ?encoder, ?decoder, ?depth⟩
  · simp only [Nat.card_prod, Nat.card_sum, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hn ▸ hP)) _)
  case coins =>
    simp only [Nat.card_prod, Nat.card_sum]
    ring
  case labels =>
    rintro a - r ⟨j, ⟨i, c⟩ | σ⟩
    · exact comp_mem_lookup (q (ω j.1 (order.symm i))) fun t =>
        tables a r j i.castSucc (c + Pi.single (order.symm i) t) + tables a r j i.succ c
    · exact fun _ _ _ => rfl
  case correct =>
    intro a ha r y
    funext ⟨α, l, σ⟩
    obtain ⟨z, hz⟩ := ha α
    refine (Swaps.decode_results order (s α) _ (tables a r (α, l)) σ).trans
      (table_apply (address := address α) (f := fun x => a x.1 (α, l, x.2)) (fun x x' h => ?_) (y, σ))
    exact (hz x.1 l x.2).trans ((congrArg (fun c => ∑ w : Unit, 1 * z l w c) h).trans (hz x'.1 l x'.2).symm)
  case injective =>
    intro a _ y r r' h
    funext ⟨j, i, c⟩
    exact congrFun (Swaps.masks_determined order (s j.1) (τ := fun l => q (ω j.1 l) y) (z := tables a r j)
      (z' := tables a r' j) rfl (funext fun w => congrFun h (j, w)) i.succ) c
  case encoder =>
    intro a a' r r'
    funext y ⟨j, w⟩
    obtain ⟨i, c⟩ | σ := w
    · simp only [Pi.add_apply, Swaps.results, tables_add]
      exact add_add_add_comm _ _ _ _
    · exact tables_add _ _ _ _ _ _ _
  case decoder =>
    intro x w w'
    funext i
    simp only [Pi.add_apply, Swaps.decode, sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  case depth =>
    rintro ⟨α, l, σ⟩
    refine (HasDepth.select (d := 0 + p + 1) (address := fun (w : Ω ⊕ _ → F2) l => w (.inl (ω α l)))
      (f := fun τ w => Swaps.decode order (s α) τ (fun j => w (.inr ((α, l), j))) σ) hP (fun _ => .coord _)
      fun τ => .add (.sum_univ ?_ fun _ => .coord _) (.coord _)).mono (by omega)
    simpa [hn] using hP.trans p.lt_two_pow_self.le

end RandomizedEncodings.Stacking
