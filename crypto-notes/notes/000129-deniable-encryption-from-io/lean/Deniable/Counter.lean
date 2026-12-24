import Shared.Cryptography.Basic

/-!
# Adding one

A string of `n` bits is read as a binary number, most significant bit first. Adding one turns the last 0 into a 1, and the 1s
after it into 0s. A uniform number plus one is uniform.
-/

noncomputable section
namespace Deniable
open Complexity Cryptography

variable {n : ℕ}

/-- Addition of one, modulo `2 ^ n`: a bit flips if all the bits after it are 1. -/
def addOne (b : Str n) : Str n := fun i => b i + if ∀ j, i < j → b j = 1 then 1 else 0

theorem addOne_ones : addOne (1 : Str n) = 0 := funext fun _ => by simp [addOne]; rfl

theorem addOne_cons (a : F2) (b : Str n) :
    addOne (Fin.cons a b : Str (n + 1)) = Fin.cons (a + if b = 1 then 1 else 0) (addOne b) := by
  funext i
  induction i using Fin.cases <;> simp [addOne, Fin.forall_fin_succ, funext_iff, Fin.succ_pos]

theorem addOne_injective : Function.Injective (addOne (n := n)) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro b b' h
    rw [← Fin.cons_self_tail b, ← Fin.cons_self_tail b'] at h ⊢
    rw [addOne_cons, addOne_cons, Fin.cons_inj] at h
    exact Fin.cons_inj.2 ⟨by simpa [ih h.2] using h.1, ih h.2⟩

/-- **A uniform number plus one is uniform.** -/
theorem unif_bind_addOne {α : Type} (f : Str n → Law α) : (unif (Str n) >>= fun b => f (addOne b)) = unif (Str n) >>= f :=
  congrArg (·.bind f) (law_bijective (Finite.injective_iff_bijective.1 addOne_injective))

/-- A uniform number almost never overflows. -/
theorem rare_overflow : Negligible fun n => (unif (Str n)).pr (· = 1) := by
  simpa [pr_unif_eq] using Negligible.inv_two_pow

/-- **The carry.** Each position keeps a label `w i`, which plays no part. -/
theorem exists_carry {α : Type} {b : Str n} (ne : b ≠ 1) (w : Fin n → α) : ∃ (front : List (F2 × α)) (x : α) (back : List α),
    List.ofFn (fun i => (b i, w i)) = front ++ (0, x) :: back.map (1, ·) ∧
      List.ofFn (fun i => (addOne b i, w i)) = front ++ (1, x) :: back.map (0, ·) := by
  induction n with
  | zero => exact absurd (Subsingleton.elim _ _) ne
  | succ n ih =>
    obtain ⟨a, b, rfl⟩ : ∃ a b', b = Fin.cons a b' := ⟨_, _, (Fin.cons_self_tail b).symm⟩
    simp only [addOne_cons, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases ones : b = 1
    · obtain rfl : a = 0 := (F2.eq_zero_or_one a).resolve_right fun one =>
        ne (funext fun i => by induction i using Fin.cases <;> simp [one, ones])
      exact ⟨[], w 0, List.ofFn fun i : Fin n => w i.succ, by simp [ones, addOne_ones, Function.comp_def]⟩
    · obtain ⟨front, x, back, before, after⟩ := ih ones fun i => w i.succ
      exact ⟨(a, w 0) :: front, x, back, by simp [ones, before, after]⟩

theorem exists_carry_bits {b : Str n} (ne : b ≠ 1) : ∃ front a,
    List.ofFn b = front ++ 0 :: List.replicate a 1 ∧ List.ofFn (addOne b) = front ++ 1 :: List.replicate a 0 := by
  obtain ⟨front, _, back, before, after⟩ := exists_carry ne fun _ => ()
  exact ⟨front.map Prod.fst, back.length, by simpa [Function.comp_def, List.map_const'] using congrArg (·.map Prod.fst) before,
    by simpa [Function.comp_def, List.map_const'] using congrArg (·.map Prod.fst) after⟩

/-- The number that a string spells out. -/
def value (b : Str n) : ℕ := Nat.ofDigits 2 ((List.ofFn b).reverse.map ZMod.val)

/-- `addOne` deserves its name. -/
theorem value_addOne {b : Str n} (ne : b ≠ 1) : value (addOne b) = value b + 1 := by
  obtain ⟨front, a, before, after⟩ := exists_carry_bits ne
  have ones (a : ℕ) : Nat.ofDigits 2 (List.replicate a 1) + 1 = 2 ^ a := by
    induction a with
    | zero => rfl
    | succ a ih => rw [List.replicate_succ, Nat.ofDigits_cons]; omega
  simp only [value, before, after, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append, List.map_append, List.map_cons, List.map_replicate, ZMod.val_zero, ZMod.val_one, Nat.ofDigits_append,
    Nat.ofDigits_cons, Nat.ofDigits_replicate_zero, List.length_replicate]
  linarith [ones a]

end Deniable
