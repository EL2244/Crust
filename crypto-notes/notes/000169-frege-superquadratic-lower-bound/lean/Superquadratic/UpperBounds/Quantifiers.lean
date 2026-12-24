import Superquadratic.UpperBounds.Rules
/-!
# The rules for short conjunctions and disjunctions

They behave like quantifiers, and each rule costs a factor of the breadth.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege
variable [Budget] {V α : Type} {Γ : Context V} {B : Formula V} {c d e n : ℕ} {l : List α} {a : α} {f g : α → Formula V}

class Short (l : List α) : Prop where
  length_le : l.length ≤ breadth

theorem Short.of_le (h : l.length ≤ 100) : Short l := ⟨by have := le_breadth; omega⟩

namespace Sized

theorem foldr [hl : Short l] (op : Op) (unit : Bool) (h : ∀ a, Sized d (f a)) :
    Sized (d + 2) ((l.map f).foldr op.apply (.const unit)) := by
  have size : ((l.map f).foldr op.apply (.const unit)).size ≤ 2 * (l.length * atomSize ^ d) + 1 := by
    clear hl
    induction l with
    | nil => simp [Formula.size]
    | cons a l ih =>
      have := (h a).size_le
      have := atomSize_pow_pos d
      rw [List.map_cons, List.foldr_cons, Op.size_apply, List.length_cons, add_mul]; omega
  have := mul_atomSize_pow_le (hl.length_le.trans breadth_le) d
  have : _ ≤ atomSize ^ (d + 2) := mul_atomSize_pow_le le_atomSize (d + 1)
  have := atomSize_pow_pos (d + 1)
  exact ⟨by omega⟩

theorem all [Short l] (h : ∀ a, Sized d (f a)) : Sized (d + 2) (all l f) := foldr .and true h
theorem any [Short l] (h : ∀ a, Sized d (f a)) : Sized (d + 2) (any l f) := foldr .or false h

theorem equal [Short (List.finRange n)] {A B : Fin n → Formula V} (hA : ∀ k, Sized d (A k)) (hB : ∀ k, Sized d (B k)) :
    Sized (d + 3) (equal A B) :=
  all fun k => (hA k).iff (hB k)

theorem parts {op : Op} {A : Formula V} (h : Sized d (op.apply A B)) : ∀ C ∈ [A, B], Sized d C := by
  have := h.size_le
  rw [Op.size_apply] at this
  simpa using ⟨Sized.mk (by omega), Sized.mk (by omega)⟩

end Sized

namespace Derives

/-- A short chain of steps, each of cost c. -/
theorem absorb_chain (h : Γ ⊢[c + n * (c + 1), d] B) (pos : 0 < c) (hn : n ≤ breadth) : Γ ⊢[c, d + 2] B :=
  h.absorb 2 <|
    calc c + n * (c + 1) ≤ breadth * c + breadth * (c + c) :=
          Nat.add_le_add (Nat.le_mul_of_pos_left c breadth_pos) (Nat.mul_le_mul hn (by omega))
      _ = c * (breadth * 3) := by ring
      _ ≤ c * breadth ^ 2 := by
          rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans (by omega) le_breadth))

/-- Induction along a short sequence. -/
theorem chain (P : ℕ → Formula V) (hn : n ≤ breadth) (zero : Γ ⊢[c, d] P 0) (succ : ∀ i < n, Γ ⊢[c, d] P i ⇒ P (i + 1)) :
    Γ ⊢[c, d + 2] P n := by
  refine absorb_chain ?_ zero.cost_pos hn
  clear hn
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    exact ((succ n n.lt_succ_self).mp_add (ih fun i hi => succ i (by omega))).raise (le_of_eq (by ring))

/-- Induction along a short list. -/
theorem list_induction [hl : Short l] (P : List α → Formula V) (nil : Γ ⊢[c, d] P [])
    (cons : ∀ a l, Short l → Γ ⊢[c, d] P l ⇒ P (a :: l)) : Γ ⊢[c, d + 2] P l := by
  have := chain (fun i => P (l.drop (l.length - i))) hl.length_le (by simpa using nil) fun i hi => by
    rw [List.drop_eq_getElem_cons (i := l.length - (i + 1)) (by omega), show l.length - (i + 1) + 1 = l.length - i by omega]
    exact cons _ _ ⟨le_trans (by simp) hl.length_le⟩
  simpa using this

theorem all_intro [NeZero c] [Short l] (h : ∀ a, Γ ⊢[c, d] f a) : Γ ⊢[c, d + 6] all l f :=
  list_induction (all · f) (scheme (.const true) [] (by simp)) fun a l _ =>
    have step : Γ ⊢[c, d + 3] f a ⇒ all l f ⇒ all (a :: l) f := scheme (X 0 ⇒ X 1 ⇒ X 0 ⋏ X 1) [f a, all l f]
      (by simpa using ⟨(h a).sized.mono, Sized.all fun a => (h a).sized⟩)
    (step.mp (h a)).mono

theorem all_elim [hl : Short l] (h : Γ ⊢[c, d] all l f) (a : α) (ha : a ∈ l) : Γ ⊢[c, d + 3] f a := by
  suffices ∀ c, Sized d (all l f) → Γ ⊢[c, d + 1] all l f → Γ ⊢[c + l.length * 2, d + 1] f a from
    absorb_chain ((this c h.sized h.mono).raise (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ h.cost_pos)) c))
      h.cost_pos hl.length_le
  clear h hl
  induction l with
  | nil => cases ha
  | cons a' l ih =>
    intro c sized h
    have parts : ∀ C ∈ [f a', all l f], Sized d C := Sized.parts (op := .and) sized
    obtain rfl | ha := List.mem_cons.1 ha
    · exact (mp_add (scheme (c := 1) (X 0 ⋏ X 1 ⇒ X 0) _ parts) h).raise (by simp; omega)
    · exact (ih ha _ (parts _ (by simp)) (mp_add (scheme (c := 1) (X 0 ⋏ X 1 ⇒ X 1) _ parts) h)).raise (by simp; omega)

theorem any_intro [hl : Short l] (ha : a ∈ l) (h : Γ ⊢[1, d] f a) (sized : Sized d (any l f)) : Γ ⊢[1, d + 3] any l f := by
  refine absorb_chain ?_ Nat.one_pos hl.length_le
  clear hl
  induction l with
  | nil => cases ha
  | cons a' l ih =>
    have parts : ∀ C ∈ [f a', any l f], Sized d C := Sized.parts (op := .or) sized
    obtain rfl | ha := List.mem_cons.1 ha
    · exact (mp_add (scheme (c := 1) (X 0 ⇒ X 0 ⋎ X 1) _ parts) h.mono).raise (by simp; omega)
    · exact (mp_add (scheme (c := 1) (X 1 ⇒ X 0 ⋎ X 1) _ parts) (ih ha (parts _ (by simp)))).raise (by simp; omega)

/-- A case distinction over a list of all the elements of a type. -/
theorem any_elim [Short l] [Nonempty α] (h : Γ ⊢[1, e] any l f) (complete : ∀ a, a ∈ l)
    (cases : ∀ a, Γ.assume (f a) ⊢[1, e] f a → Γ.assume (f a) ⊢[1, d] B) (le : e ≤ d := by omega) : Γ ⊢[1, d + 7] B := by
  have part (a) (l : List α) (ha : a ∈ l) : (f a).size ≤ (any l f).size := by
    induction l <;> simp only [any, List.map, List.foldr, Formula.size] at * <;> grind
  have sized a : Sized e (f a) := ⟨(part a l (complete a)).trans h.sized.size_le⟩
  have step a : Γ ⊢[1, d + 1] f a ⇒ B := suppose (sized a) (cases a)
  have hB : Sized d B := (cases (Classical.choice ‹_›) (assumption (sized _))).sized
  refine (mp (list_induction (d := d + 4) (any · f ⇒ B) ?_ fun a l _ => ?_) h).mono
  · exact scheme (.const false ⇒ X 0) [B] (by simpa using hB.mono)
  have merge : Γ ⊢[1, d + 3] (f a ⇒ B) ⇒ (any l f ⇒ B) ⇒ any (a :: l) f ⇒ B :=
    scheme ((X 0 ⇒ X 2) ⇒ (X 1 ⇒ X 2) ⇒ X 0 ⋎ X 1 ⇒ X 2) [f a, any l f, B]
      (by simpa using ⟨(sized a).mono, Sized.any fun a => (sized a).mono, hB.mono⟩)
  exact (merge.mp (step a)).mono

theorem foldr_congr [Short l] (op : Op) (unit : Bool) (h : ∀ a, Γ ⊢[1, d] f a ⇔ g a) :
    Γ ⊢[1, d + 13] (l.map f).foldr op.apply (.const unit) ⇔ (l.map g).foldr op.apply (.const unit) := by
  refine list_induction (fun l => (l.map f).foldr op.apply _ ⇔ (l.map g).foldr op.apply _) (refl .const) fun a l _ =>
    suppose (d' := d + 5) (.iff (.foldr op unit fun a => (h a).sized.of_iff.mono)
      (.foldr op unit fun a => (h a).symm.sized.of_iff)) fun ih => ?_
  cases op
  exacts [and_congr (h a).weaken.mono ih, or_congr (h a).weaken.mono ih, imp_congr (h a).weaken.mono ih]

theorem all_congr [Short l] (h : ∀ a, Γ ⊢[1, d] f a ⇔ g a) : Γ ⊢[1, d + 13] all l f ⇔ all l g := foldr_congr .and true h
theorem any_congr [Short l] (h : ∀ a, Γ ⊢[1, d] f a ⇔ g a) : Γ ⊢[1, d + 13] any l f ⇔ any l g := foldr_congr .or false h

/-- One bit of an equation between strings. -/
theorem bit [Short (List.finRange n)] {A B : Fin n → Formula V} (h : Γ ⊢[c, d] equal A B) (k : Fin n) :
    Γ ⊢[c, d + 3] A k ⇔ B k :=
  all_elim (f := fun k => A k ⇔ B k) h k (List.mem_finRange k)

end Derives
end Superquadratic.UpperBounds
