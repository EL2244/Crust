import Shared.Quantum.Permutation.Databases

/-! # The databases of a permutation, of a function and of a family -/

noncomputable section
namespace Shared.Quantum.IdealOracle
open Matrix Finset

/-! ## Permutations -/

section Permutation
variable {X : Type} [DecidableEq X] {I J : Finset (X × X)} {x w : X}

omit [DecidableEq X] in
@[simp] theorem permutation_entry_forward (x w : X) : (permutation X).entry (false, x) w = (x, w) := rfl

omit [DecidableEq X] in
@[simp] theorem permutation_entry_inverse (w x : X) : (permutation X).entry (true, w) x = (x, w) := rfl

/-- The databases of a permutation are the partial injections. -/
theorem isDatabase_permutation : (permutation X).IsDatabase I ↔ ∀ e ∈ I, ∀ e' ∈ I, (e.1 = e'.1 ↔ e.2 = e'.2) := by
  constructor
  · rintro ⟨φ, h⟩ e he e' he'
    rw [← show φ e.1 = e.2 from h e he, ← show φ e'.1 = e'.2 from h e' he', φ.injective.eq_iff]
  · induction I using Finset.induction_on with
    | empty => exact fun _ => ⟨1, contains_empty⟩
    | insert e J _ ih =>
      intro h
      obtain ⟨φ, hφ⟩ := ih fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
      refine ⟨Equiv.swap (φ e.1) e.2 * φ, contains_insert.2 ⟨Equiv.swap_apply_left _ _, fun e' he' => ?_⟩⟩
      have same := h e' (mem_insert_of_mem he') e (mem_insert_self _ _)
      have value : φ e'.1 = e'.2 := hφ e' he'
      show Equiv.swap (φ e.1) e.2 (φ e'.1) = e'.2
      by_cases h1 : e'.1 = e.1
      · rw [h1, Equiv.swap_apply_left, same.1 h1]
      · rw [Equiv.swap_apply_of_ne_of_ne (φ.injective.ne h1) (by rwa [value, Ne, ← same]), value]

theorem defined_forward : (permutation X).Defined (false, x) I ↔ x ∈ I.image Prod.fst := by simp [Defined]

theorem defined_inverse : (permutation X).Defined (true, w) I ↔ w ∈ I.image Prod.snd := by simp [Defined]

theorem IsDatabase.card_image_fst (h : (permutation X).IsDatabase I) : #(I.image Prod.fst) = #I :=
  card_image_of_injOn fun e he e' he' h1 => Prod.ext h1 ((isDatabase_permutation.1 h e he e' he').1 h1)

theorem IsDatabase.card_image_snd (h : (permutation X).IsDatabase I) : #(I.image Prod.snd) = #I :=
  card_image_of_injOn fun e he e' he' h2 => Prod.ext ((isDatabase_permutation.1 h e he e' he').2 h2) h2

theorem isDatabase_permutation_insert : (permutation X).IsDatabase (insert (x, w) J) ↔
    (permutation X).IsDatabase J ∧ ∀ e ∈ J, (e.1 = x ↔ e.2 = w) := by
  simp only [isDatabase_permutation, mem_insert]
  refine ⟨fun h => ⟨fun e he e' he' => h e (.inr he) e' (.inr he'), fun e he => h e (.inr he) (x, w) (.inl rfl)⟩, ?_⟩
  rintro ⟨old, new⟩ e (rfl | he) e' (rfl | he')
  exacts [iff_of_true rfl rfl, eq_comm.trans ((new e' he').trans eq_comm), new e he, old e he e' he']

variable [Fintype X]

theorem answers_forward (hJ : (permutation X).IsDatabase J) (hx : x ∉ J.image Prod.fst) :
    (permutation X).answers (false, x) J = (J.image Prod.snd)ᶜ := by
  ext w
  simp only [mem_answers, permutation_entry_forward, isDatabase_permutation_insert, hJ, true_and, mem_compl, mem_image] at hx ⊢
  grind

theorem answers_inverse (hJ : (permutation X).IsDatabase J) (hw : w ∉ J.image Prod.snd) :
    (permutation X).answers (true, w) J = (J.image Prod.fst)ᶜ := by
  ext x
  simp only [mem_answers, permutation_entry_inverse, isDatabase_permutation_insert, hJ, true_and, mem_compl, mem_image] at hw ⊢
  grind

/-- A new query to a permutation has N − |J| possible answers. -/
theorem card_answers_permutation {z : Bool × X} (hJ : (permutation X).IsDatabase J) (hz : ¬(permutation X).Defined z J) :
    #((permutation X).answers z J) + #J = Fintype.card X := by
  obtain ⟨_ | _, x⟩ := z
  · rw [answers_forward hJ (mt defined_forward.2 hz), ← hJ.card_image_snd, card_compl, Nat.sub_add_cancel (card_le_univ _)]
  · rw [answers_inverse hJ (mt defined_inverse.2 hz), ← hJ.card_image_fst, card_compl, Nat.sub_add_cancel (card_le_univ _)]

theorem cast_card_answers_permutation {z : Bool × X} (hJ : (permutation X).IsDatabase J) (hz : ¬(permutation X).Defined z J) :
    (#((permutation X).answers z J) : ℝ) = Fintype.card X - #J := by
  rw [← card_answers_permutation hJ hz, Nat.cast_add, add_sub_cancel_right]

theorem manyAnswers_permutation (t : ℕ) : (permutation X).ManyAnswers t (Fintype.card X - t) := fun _ _ hJ hz ht => by
  rw [cast_card_answers_permutation hJ hz]
  exact sub_le_sub_left (Nat.cast_le.2 ht) _

end Permutation

/-! ## Functions -/

section Function
variable {X Y : Type} {I J : Finset (X × Y)} {x : X}

@[simp] theorem function_entry (x : X) (y : Y) : (function X Y).entry x y = (x, y) := rfl

/-- The databases of a function are the partial functions. -/
theorem isDatabase_function [Nonempty Y] : (function X Y).IsDatabase I ↔ ∀ e ∈ I, ∀ e' ∈ I, e.1 = e'.1 → e.2 = e'.2 := by
  constructor
  · rintro ⟨φ, h⟩ e he e' he' h1
    rw [← show φ e.1 = e.2 from h e he, ← show φ e'.1 = e'.2 from h e' he', h1]
  · exact fun h => ⟨fun x => Classical.epsilon fun y => (x, y) ∈ I, fun e he =>
      h (e.1, _) (Classical.epsilon_spec (p := fun y => (e.1, y) ∈ I) ⟨e.2, he⟩) e he rfl⟩

variable [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem answers_function (hJ : (function X Y).IsDatabase J) (hx : ¬(function X Y).Defined x J) :
    (function X Y).answers x J = univ := by
  obtain ⟨φ, h⟩ := hJ
  refine eq_univ_of_forall fun y => mem_answers_iff_exists.2 ⟨fun x' => if x' = x then y else φ x', ite_eq_left rfl, fun e he => ?_⟩
  exact (ite_eq_right fun h1 : e.1 = x => hx ⟨e.2, by rw [← h1]; exact he⟩).trans (h e he)

theorem manyAnswers_function (t : ℕ) : (function X Y).ManyAnswers t (Fintype.card Y) := fun _ _ hJ hz _ => by
  rw [answers_function hJ hz, card_univ]

end Function

/-! ## Families -/

section Family
variable {Φ Z A E M : Type} [Fintype E] [DecidableEq E] [DecidableEq M] {O : IdealOracle Φ Z A E}
  {I J : Finset (M × E)} {m : M} {z : Z}

/-- The entries that belong to member `m` of the family. -/
def slice (I : Finset (M × E)) (m : M) : Finset E := {e | (m, e) ∈ I}

@[simp] theorem mem_slice {e : E} : e ∈ slice I m ↔ (m, e) ∈ I := by simp [slice]

theorem contains_family {φ : M → Φ} : (O.family M).Contains φ I ↔ ∀ m, O.Contains (φ m) (slice I m) :=
  ⟨fun h m e he => h (m, e) (mem_slice.1 he), fun h e he => h e.1 e.2 (mem_slice.2 he)⟩

theorem isDatabase_family : (O.family M).IsDatabase I ↔ ∀ m, O.IsDatabase (slice I m) := by
  simp only [IsDatabase, contains_family]
  exact ⟨fun ⟨φ, h⟩ m => ⟨φ m, h m⟩, fun h => ⟨fun m => (h m).choose, fun m => (h m).choose_spec⟩⟩

theorem defined_family : (O.family M).Defined (m, z) I ↔ O.Defined z (slice I m) :=
  exists_congr fun _ => mem_slice.symm

theorem answers_family [Fintype A] (hJ : (O.family M).IsDatabase J) :
    (O.family M).answers (m, z) J = O.answers z (slice J m) := by
  ext a
  simp only [mem_answers_iff_exists, contains_family]
  refine ⟨fun ⟨φ, ha, h⟩ => ⟨φ m, ha, h m⟩, fun ⟨φ₀, ha, h₀⟩ => ?_⟩
  obtain ⟨φ, h⟩ := hJ
  refine ⟨fun j => if j = m then φ₀ else φ j, by simpa [family] using ha, fun j => ?_⟩
  by_cases hj : j = m
  · simpa [hj] using h₀
  · simpa [hj] using contains_family.1 h j

variable [Fintype M]

/-- A database of a family is a family of databases. -/
def slices : Finset (M × E) ≃ (M → Finset E) where
  toFun := slice
  invFun K := {e | e.2 ∈ K e.1}
  left_inv I := by ext; simp
  right_inv K := by ext; simp

@[simp] theorem slices_apply (I : Finset (M × E)) : slices I = slice I := rfl

@[simp] theorem slice_slices_symm (K : M → Finset E) : slice (slices.symm K) = K := slices.apply_symm_apply K

theorem sum_card_slice (I : Finset (M × E)) : ∑ m, #(slice I m) = #I := by
  have : #I = ∑ e : M × E, if e ∈ I then 1 else 0 := by rw [← card_filter]; congr 1; ext; simp
  rw [this, Fintype.sum_prod_type]
  exact sum_congr rfl fun m _ => card_filter _ _

theorem card_slice_le (I : Finset (M × E)) (m : M) : #(slice I m) ≤ #I :=
  (single_le_sum (f := fun m => #(slice I m)) (fun _ _ => Nat.zero_le _) (mem_univ m)).trans (sum_card_slice I).le

theorem ManyAnswers.family [Fintype A] {t : ℕ} {n : ℝ} (h : O.ManyAnswers t n) : (O.family M).ManyAnswers t n := by
  rintro ⟨m, z⟩ J hJ hz ht
  rw [answers_family hJ]
  exact h z _ (isDatabase_family.1 hJ m) (mt defined_family.2 hz) ((card_slice_le J m).trans ht)

end Family

end Shared.Quantum.IdealOracle
