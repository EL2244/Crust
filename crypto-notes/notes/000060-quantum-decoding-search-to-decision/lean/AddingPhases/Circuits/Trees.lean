import AddingPhases.Circuits.Samples

/-!
# Trees of gates

Fanning a register out to `2 ^ k` places takes `k` layers, and so does combining `2 ^ k` bits into one.
-/

noncomputable section
namespace AddingPhases
open Complexity Function Finset Fintype

variable {N J X Y Z : Type} [Fintype J] [DecidableEq J] [Register X] [Register Y] [Register Z] {kind : N → OracleKind} {s d k : ℕ}

/-- Induction along a binary tree of height `k` whose leaves are the elements of `J`. -/
theorem tree_induction {P : ∀ (J : Type) [Fintype J] [DecidableEq J], ℕ → Prop}
    (leaf : ∀ J [Fintype J] [DecidableEq J] [Unique J] k, P J k)
    (node : ∀ J A B [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] k,
      A ⊕ B ≃ J → P A k → P B k → P J (k + 1))
    [Nonempty J] (height : card J ≤ 2 ^ k) : P J k := by
  induction k generalizing J with
  | zero =>
    obtain ⟨_⟩ := card_eq_one_iff_nonempty_unique.1 (le_antisymm height Fintype.card_pos)
    exact leaf J 0
  | succ k ih =>
    obtain one | more := (Nat.succ_le_of_lt (Fintype.card_pos (α := J))).eq_or_lt
    · obtain ⟨_⟩ := card_eq_one_iff_nonempty_unique.1 one.symm
      exact leaf J _
    · have : Nonempty (Fin (card J / 2)) := ⟨0, by omega⟩
      have : Nonempty (Fin (card J - card J / 2)) := ⟨0, by omega⟩
      exact node J (Fin (card J / 2)) (Fin (card J - card J / 2)) k (equivOfCardEq (by simp; omega))
        (ih (by rw [Fintype.card_fin]; omega)) (ih (by rw [Fintype.card_fin]; omega))

namespace Computes

/-- A tree of CNOT gates. -/
theorem fanOut [Nonempty J] (height : card J ≤ 2 ^ k) : Computes kind (fun (x : X) (_ : J) => x) (card J * (2 * len X)) k := by
  let P (J : Type) [Fintype J] [DecidableEq J] (k : ℕ) : Prop :=
    ∃ s, s + 2 * len X ≤ card J * (2 * len X) ∧ Computes kind (fun (x : X) (_ : J) => x) s k
  suffices P J k from this.elim fun s h => h.2.mono (by omega) le_rfl
  refine tree_induction (P := P) (fun J _ _ _ k => ?_) ?_ height
  · exact ⟨0, by simp, (wire (fun (x : X) (_ : J) => x) (· default) fun y => funext fun j => by
      rw [Unique.eq_default j]).mono le_rfl k.zero_le⟩
  · rintro J A B _ _ _ _ _ _ k e ⟨s, size, left⟩ ⟨s', size', right⟩
    have join : Computes kind (fun (p : (A → X) × (B → X)) j => Sum.elim p.1 p.2 (e.symm j)) 0 0 :=
      wire _ (fun y => ((y ∘ e) ∘ .inl, (y ∘ e) ∘ .inr)) (fun y => by simp only [Sum.elim_comp_inl_inr]; simp)
        (.pi fun j => by cases e.symm j <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> selects)
    refine ⟨_, ?_, ((duplicate.andThen (left.prod right)).andThen join).mono le_rfl (by omega) |>.congr fun x => by simp⟩
    rw [← Fintype.card_congr e, Fintype.card_sum, add_mul]; omega

/-- A tree of gates for an associative and commutative operation on bits. -/
theorem fold [Nonempty J] {M : Type} [AddCommMonoid M] (m : F2 ≃ M) (height : card J ≤ 2 ^ k) :
    Computes kind (fun b : J → F2 => m.symm (∑ j, m (b j))) (2 * card J) k := by
  let P (J : Type) [Fintype J] [DecidableEq J] (k : ℕ) : Prop :=
    ∃ s, s + 2 ≤ 2 * card J ∧ Computes kind (fun b : J → F2 => m.symm (∑ j, m (b j))) s k
  suffices P J k from this.elim fun s h => h.2.mono (by omega) le_rfl
  refine tree_induction (P := P) (fun J _ _ _ k => ?_) ?_ height
  · have only : Computes kind (fun b : J → F2 => b default) 0 0 := wire _ fun b _ => b
    exact ⟨0, by simp, (only.congr fun b => by simp).mono le_rfl k.zero_le⟩
  · rintro J A B _ _ _ _ _ _ k e ⟨s, size, left⟩ ⟨s', size', right⟩
    have split : Computes kind (fun b : J → F2 => (fun i => b (e (.inl i)), fun i => b (e (.inr i)))) 0 0 :=
      wire _ (fun p j => Sum.elim p.1 p.2 (e.symm j)) fun p => by simp
    have tree := (split.andThen (left.prod right)).andThen (gate fun p : F2 × F2 => m.symm (m p.1 + m p.2))
    refine ⟨s + s' + 2, ?_, (tree.congr fun b => ?_).mono (by omega) (by omega)⟩
    · rw [← Fintype.card_congr e, Fintype.card_sum]; omega
    · rw [← e.sum_comp, Fintype.sum_sum_type, m.apply_symm_apply, m.apply_symm_apply]

theorem sum [Nonempty J] (height : card J ≤ 2 ^ k) : Computes kind (fun b : J → F2 => ∑ j, b j) (2 * card J) k :=
  fold (.refl F2) height

/-- The OR of some bits. -/
theorem any [Nonempty J] (height : card J ≤ 2 ^ k) :
    Computes kind (fun b : J → F2 => if b = 0 then (0 : F2) else 1) (2 * card J) k := by
  refine (fold ((Equiv.subLeft 1).trans (Additive.ofMul (α := F2))) height).congr fun b => ?_
  change -∏ j, (1 - b j) + 1 = _
  simp only [(by decide : ∀ a : F2, 1 - a = if a = 0 then 1 else 0), Fintype.prod_ite_zero, prod_const_one, funext_iff,
    Pi.zero_apply]
  split_ifs <;> rfl

/-- Whether a register is clean. -/
theorem nonzero (height : len X ≤ 2 ^ k) :
    Computes kind (fun x : X => if x = 0 then (0 : F2) else 1) (2 * len X + 2) (k + 1) := by
  rcases isEmpty_or_nonempty (Idx X) with _ | _
  · exact (gate _ (by simp [← card_idx])).mono (by omega) (by omega)
  · refine (((wire (fun (x : X) i => bit i x) _ (bits X).apply_symm_apply).andThen (any (card_idx.trans_le height))).congr
      fun x => if_congr ?_ rfl rfl).mono (by rw [card_idx]; omega) (by omega)
    exact (bits X).injective.eq_iff' (funext Register.bit_zero)

end Computes

/-- Experiments in parallel that all read the same input. -/
theorem Samples.all [Nonempty J] {μ : J → Tables kind → X → Law Y} (h : ∀ j, Samples kind (μ j) s d) (height : card J ≤ 2 ^ k) :
    Samples kind (fun o x => Law.pi fun j => μ j o x) (card J * (2 * len X + s)) (k + d) :=
  ((Samples.pi h).comp (.fanOut height)).mono (mul_add ..).ge le_rfl

/-- A function applied to each entry of a table, with an argument that all entries share. -/
theorem Computes.each [Nonempty J] {f : X × Z → Y} (h : Computes kind f s d) (height : card J ≤ 2 ^ k) :
    Computes kind (fun (p : X × (J → Z)) j => f (p.1, p.2 j)) (card J * (2 * len X + s)) (k + d) :=
  have zip : Computes kind (fun (p : (J → X) × (J → Z)) j => (p.1 j, p.2 j)) 0 0 :=
    wire _ fun q => (fun j => (q j).1, fun j => (q j).2)
  ((((fanOut height).prod .id).andThen zip).andThen (h.pi J)).mono (mul_add ..).ge le_rfl

end AddingPhases
