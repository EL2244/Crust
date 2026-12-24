import WalkingOut.Definitions.Pairs
import WalkingOut.DiffieHellman.Permutations
import WalkingOut.Runs.Branching
import Shared.Complexity.Circuit.Bool
import Shared.Cryptography.OneWay.Counting

/-!
# Circuits for permutations

A permutation is written as its table of values. Circuits of size `O(n³)` multiply and invert such tables, and test
whether a given move shortens an offset.
-/

namespace WalkingOut
open Complexity Cryptography Equiv
open scoped RightActions
variable {α X : Type} [Bits α] [Bits X] {n s C : ℕ}

/-- If one of `n` tests always succeeds, a circuit can try them all and name such a test. -/
theorem exists_hasCirc_choice [NeZero n] {p : Fin n → α → Prop} [∀ j a, Decidable (p j a)]
    (test : ∀ j, HasCirc (fun a => decide (p j a)) s) (succeeds : ∀ a, ∃ j, p j a) :
    ∃ choice : α → Fin n, HasCirc choice (n * (s + 3 * n)) ∧ ∀ a, p (choice a) a := by
  obtain ⟨choice, size, passes⟩ :=
    exists_hasCirc_passing (fun j => hasCirc_decide.1 (test j)) fun j => (IsProj.const j).hasCirc (s := 0)
  refine ⟨choice, size.mono (by grw [len_fin_le, Fintype.card_fin, add_zero]), fun a => ?_⟩
  simpa [succeeds a] using passes a

/-- Reading one value from the table takes no gates. -/
theorem isProj_perm_apply (a : Fin n) : IsProj fun g : Perm (Fin n) => g a := fun j => .inl ⟨⟨a, j⟩, rfl⟩

open scoped Classical in
/-- Whether `m` shortens `o` is a combination of `3n` conditions, each on a single value of `o`. -/
theorem hasCirc_shortens (m : Perm (Fin n)) : HasCirc (fun o => decide (Shortens m o)) (3 * (n + 1) ^ 3) := by
  have entry (p : Fin n → Fin n → Bool) (a : Fin n) : HasCirc (fun o : Perm (Fin n) => p a (o a)) (n * (n + 2)) :=
    ((HasCirc.table (p a)).comp_proj (isProj_perm_apply a)).mono (by grw [len_fin_le]; simp)
  have inside := HasCirc.decideForall (entry fun a b => b = a → m a = a)
  have moves := HasCirc.decideExists (entry fun a b => b ≠ a)
  have agrees := HasCirc.decideExists (entry fun a b => b ≠ a ∧ m a = b)
  refine ((inside.boolOp (· && ·) (moves.boolOp (fun x y => x → y) agrees)).congr fun o => ?_).mono ?_
  · rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rfl
  · rw [Fintype.card_fin]
    nlinarith

/-! ## The group operations -/

theorem faithful_perm : Faithful (Perm (Fin n)) :=
  ⟨fun _ _ same => DFunLike.coe_injective (Faithful.inj (α := Fin n → Fin n) same)⟩

theorem len_perm_le : len (Perm (Fin n)) ≤ 4 * n ^ 3 :=
  calc len (Fin n → Fin n)
    _ ≤ n * n := by grw [len_fun, Fintype.card_fin, len_fin_le]
    _ ≤ 4 * n ^ 3 := by nlinarith [n.le_mul_self]

/-- Each value of a product is looked up in a table. -/
theorem hasCirc_perm_mul : HasCirc (fun p : Perm (Fin n) × Perm (Fin n) => p.1 * p.2) (4 * n ^ 3) := by
  have table : HasCirc (fun p : Perm (Fin n) × Perm (Fin n) => ⇑p.1) 0 :=
    ((IsProj.pi isProj_perm_apply).comp IsProj.id.fst).hasCirc
  have address (a : Fin n) : HasCirc (fun p : Perm (Fin n) × Perm (Fin n) => p.2 a) 0 :=
    ((isProj_perm_apply a).comp IsProj.id.snd).hasCirc
  refine (HasCirc.pi_const fun a => table.lookup (address a)).mono ?_
  grw [len_fin_le, Fintype.card_fin]
  linarith [(n ^ 3).zero_le]

/-- Each value of an inverse is found by searching the table. -/
theorem hasCirc_perm_inv : HasCirc (fun g : Perm (Fin n) => g⁻¹) (4 * n ^ 3) := by
  have value (b : Fin n) : HasCirc (fun g : Perm (Fin n) => g.symm b) (n * (len (Fin n) + 3 * n)) := by
    have := b.neZero
    obtain ⟨preimage, size, found⟩ := exists_hasCirc_choice (p := fun a (g : Perm (Fin n)) => g a = b)
      (fun a => hasCirc_decide.2 ((hasCirc_eq_const b).comp_proj (isProj_perm_apply a))) fun g => g.surjective b
    exact size.congr fun g => g.symm_apply_eq.2 (found g).symm
  refine (HasCirc.pi_const value).mono ?_
  grw [len_fin_le, Fintype.card_fin]
  linarith

/-- **The hypothesis on efficiency can be met.** An action of `S_n` is efficient as soon as its points have short names
and can be acted on by a small circuit. -/
theorem symmetric_group_is_efficient [MulAction (Perm (Fin n))ᵐᵒᵖ X] [Faithful X] (large : 4 * n ^ 3 ≤ C)
    (short : len X ≤ C) (acts : HasCirc (fun p : X × Perm (Fin n) => p.1 <• p.2) C) :
    EfficientAction (Perm (Fin n)) X C where
  named := ⟨faithful_perm, inferInstance⟩
  short := ⟨len_perm_le.trans large, short⟩
  mul := hasCirc_perm_mul.mono large
  inv := hasCirc_perm_inv.mono large
  act := acts

/-- For example, `S_n` acts efficiently on itself. -/
theorem regular_action_is_efficient (n : ℕ) : EfficientAction (Perm (Fin n)) (Perm (Fin n)) (4 * n ^ 3) :=
  have := faithful_perm (n := n)
  symmetric_group_is_efficient le_rfl len_perm_le hasCirc_perm_mul

end WalkingOut
