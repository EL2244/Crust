import Shared.Complexity.Computability.Rules
import TwoRelators.Groups.HNN

/-!
# Britton's lemma as an algorithm

Suppose that we can tell which elements of the base group can be moved across the stable letter, and compute what they
become. Then we can reduce any word, from right to left. By Britton's lemma, the word lies in the base group exactly if no
stable letter is left.
-/

namespace TwoRelators.Magnus

open Complexity Function
open HNNExtension (of t)

/-- Given `x`, an algorithm finds a `y` with `P x y`, or reports that there is none. -/
def Solvable {A B : Type} [Coded A] [Coded B] (P : A → B → Prop) : Prop :=
  ∃ f : A → Option B, TuringComputable f ∧ (∀ x y, f x = some y → P x y) ∧ ∀ x y, f x = none → ¬P x y

variable {C F G : Type} [Group C] [Group F] [Group G] {α β : C →* G} (hα : Injective α) (hβ : Injective β) (π : F →* G)

/-- The exponent of a stable letter. We write `true` for `t`, and `false` for `t⁻¹`. -/
def sign (ε : Bool) : ℤˣ := cond ε 1 (-1)

/-- The value of a word in `t`, `t⁻¹` and elements of the base group. The latter are given by preimages under `π`. -/
noncomputable def wordValue (w : List (Bool ⊕ F)) : HNN hα hβ :=
  (w.map (Sum.elim (fun ε => t ^ (sign ε : ℤ)) fun g => of (π g))).prod

variable (α β) in
/-- The element `g` on the right of `t^ε` can be moved to its left, where it becomes `g'`. -/
def Passes (ε : Bool) (g g' : F) : Prop := ∃ c, π g = cond ε β α c ∧ π g' = cond ε α β c

/-- Multiplies a reduced word on the left by a letter. The function `pass ε` moves elements across `t^ε`. -/
def prepend (pass : Bool → F → Option F) (l : Bool ⊕ F) (p : F × List (Bool × F)) : F × List (Bool × F) :=
  match l with
  | .inr g => (g * p.1, p.2)
  | .inl ε =>
    match p.2.head? with
    | none => (1, [(ε, p.1)])
    | some m =>
      match (if m.1 = ε then none else pass ε p.1) with
      | none => (1, (ε, p.1) :: p.2)
      | some g => (g * m.2, p.2.tail)

variable {π}

theorem Passes.eq {ε : Bool} {g g' : F} (h : Passes α β π ε g g') :
    (t : HNN hα hβ) ^ (sign ε : ℤ) * of (π g) * t ^ (sign (!ε) : ℤ) = of (π g') := by
  obtain ⟨c, hg, hg'⟩ := h
  cases ε <;> simp [hg, hg', sign, ← HNN.of_conj_t hα hβ c, conj, mul_assoc]

/-- Prepending the letters one by one gives a reduced word with the same value. -/
theorem foldr_prepend {pass : Bool → F → Option F} (yes : ∀ ε g g', pass ε g = some g' → Passes α β π ε g g')
    (w : List (Bool ⊕ F)) :
    ∃ g v, w.foldr (prepend pass) (1, []) = (g, v) ∧ v.IsChain (fun m m' => m'.1 ≠ m.1 → pass m.1 m.2 = none) ∧
      wordValue hα hβ π w = of (π g) * (v.map fun m => t ^ (sign m.1 : ℤ) * of (π m.2)).prod := by
  induction w with
  | nil => exact ⟨1, [], rfl, .nil, by simp [wordValue]⟩
  | cons l w ih =>
    obtain ⟨g, v, e, reduced, same⟩ := ih
    rw [List.foldr_cons, e, wordValue, List.map_cons, List.prod_cons, ← wordValue, same]
    obtain ε | h := l
    swap
    · exact ⟨h * g, v, rfl, reduced, by simp [mul_assoc]⟩
    obtain _ | ⟨m, v⟩ := v
    · exact ⟨1, [(ε, g)], rfl, .singleton _, by simp⟩
    rcases ho : (if m.1 = ε then none else pass ε g) with _ | g'
    · exact ⟨1, (ε, g) :: m :: v, by simp [prepend, ho], .cons_cons (by simpa using ho) reduced, by simp [mul_assoc]⟩
    · have ⟨ne, hg⟩ : m.1 ≠ ε ∧ pass ε g = some g' := by simpa using ho
      exact ⟨g' * m.2, v, by simp [prepend, ho], reduced.tail,
        by simp [Bool.eq_not_of_ne ne, ← mul_assoc, (yes ε g g' hg).eq hα hβ]⟩

/-- **Membership in the base group is decidable,** if we can move elements across the stable letter. -/
theorem solvable_mem_base [Coded F] (mul : TuringComputable fun p : F × F => p.1 * p.2) (onto : Surjective π)
    (h : ∀ ε, Solvable (Passes α β π ε)) : Solvable fun w g => wordValue hα hβ π w = of (π g) := by
  choose pass hpass yes no using h
  have spec := foldr_prepend hα hβ yes
  have stuck (ε g) (hg : pass ε g = none) : π g ∉ HNNExtension.toSubgroup β.range α.range (sign ε) := fun mem => by
    obtain ⟨c, hc⟩ : ∃ c, cond ε β α c = π g := by cases ε <;> exact mem
    obtain ⟨g', hg'⟩ := onto (cond ε α β c)
    exact no ε g g' hg ⟨c, hc.symm, hg'⟩
  refine ⟨fun w => if (w.foldr (prepend pass) (1, [])).2.length = 0 then some (w.foldr (prepend pass) (1, [])).1 else none,
    ?_, fun w g' result => ?_, fun w g' result hw => ?_⟩
  · have : TuringComputable fun p : Bool × F => pass p.1 p.2 :=
      .congr (f := fun p : Bool × F => cond p.1 (pass true p.2) (pass false p.2))
        (by computable [hpass true, hpass false]) (by rintro ⟨_ | _, g⟩ <;> rfl)
    unfold prepend
    computable
  · obtain ⟨g, v, e, -, same⟩ := spec w
    obtain ⟨rfl, rfl⟩ : v = [] ∧ g = g' := by simpa [e] using result
    simpa using same
  · obtain ⟨g, v, e, reduced, same⟩ := spec w
    let word : HNNExtension.NormalWord.ReducedWord G β.range α.range := ⟨π g, v.map fun m => (sign m.1, π m.2),
      (List.isChain_map _).2 <| reduced.imp fun m m' h mem =>
        congrArg sign (by_contra fun ne => stuck _ _ (h (Ne.symm ne)) mem)⟩
    have britton := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range _ word
      ⟨π g', hw.symm.trans (by simp [same, word, HNNExtension.NormalWord.ReducedWord.prod, comp_def])⟩
    have : v = [] := List.map_eq_nil_iff.1 britton
    simp [e, this] at result

end TwoRelators.Magnus
