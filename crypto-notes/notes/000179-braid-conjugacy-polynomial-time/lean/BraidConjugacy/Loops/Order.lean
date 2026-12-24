import BraidConjugacy.Loops.Sides
import BraidConjugacy.Circle.Chords

/-!
# The order of loops at the base point

Two reduced words run together for a while and then leave a vertex by different sides. The smaller word is the one whose
side comes first, counting around the vertex from the side by which they arrived. All that we use of this definition is
that loops in different directions are ordered by their directions, and that the circular order is left invariant.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

/-- Counting around a vertex from the side `p`, the side `s` comes before the side `t`. -/
def SideBefore (p s t : ℕ) : Prop := p ≤ s ∧ (s < t ∨ t < p) ∨ s < t ∧ t < p

/-- The order of two words that start at a vertex reached by the side `p`. -/
def WordBefore (p : ℕ) : Word → Word → Prop
  | [], v => SideBefore p 0 (headSide v)
  | l :: u, v => SideBefore p (side l) (headSide v) ∨ side l = headSide v ∧ WordBefore (side (opposite l)) u v.tail

namespace WordBefore

variable {p : ℕ} {u v w : Word} {l : Letter}

/-- If the first sides differ then they decide. If they agree then the side of arrival does not matter. -/
theorem iff (p : ℕ) (u v : Word) : WordBefore p u v ↔
    SideBefore p (headSide u) (headSide v) ∨ headSide u = headSide v ∧ WordBefore 0 u v := by
  cases u <;> simp only [WordBefore, headSide_nil, headSide_cons, SideBefore] <;> grind

theorem cons_iff : WordBefore p (l :: u) (l :: v) ↔ WordBefore (side (opposite l)) u v := by
  simp only [WordBefore, headSide_cons, SideBefore, List.tail_cons]
  grind

theorem irrefl (p : ℕ) (u : Word) : ¬WordBefore p u u := by
  induction u generalizing p with
  | nil => simp only [WordBefore, headSide_nil, SideBefore]; omega
  | cons l u ih => exact cons_iff.not.2 (ih _)

theorem trans (h : WordBefore p u v) (h' : WordBefore p v w) : WordBefore p u w := by
  induction u generalizing p v w with
  | nil => cases v <;> simp only [WordBefore, headSide_nil, headSide_cons, SideBefore] at * <;> grind
  | cons l u ih =>
    cases v with
    | nil =>
      have := side_ne_zero l
      simp only [WordBefore, headSide_nil, SideBefore] at h h' ⊢
      clear ih
      grind
    | cons l' v =>
      simp only [WordBefore, headSide_cons, List.tail_cons] at h h' ⊢
      rcases h with h | ⟨e, h⟩ <;> rcases h' with h' | ⟨e', h'⟩
      · left; unfold SideBefore at *; omega
      · exact .inl (e' ▸ h)
      · exact .inl (e ▸ h')
      · obtain rfl := side_inj.1 e
        exact .inr ⟨e', ih h h'⟩

theorem total (p : ℕ) (h : u ≠ v) : WordBefore p u v ∨ WordBefore p v u := by
  have differ {p : ℕ} {u v : Word} (h : headSide v ≠ headSide u) : WordBefore p u v ∨ WordBefore p v u := by
    rw [iff p u, iff p v]
    exact (show SideBefore p _ _ ∨ SideBefore p _ _ by unfold SideBefore; omega).imp .inl .inl
  induction u generalizing p v with
  | nil => exact differ (by simpa using h.symm)
  | cons l u ih =>
    by_cases e : headSide v = side l
    · obtain ⟨v, rfl⟩ := headSide_eq_side.1 e
      simpa only [cons_iff] using ih _ (by simpa using h)
    · exact differ e

/-- The circular order of three words. -/
def Circular (p : ℕ) (u v w : Word) : Prop :=
  WordBefore p u v ∧ WordBefore p v w ∨ WordBefore p v w ∧ WordBefore p w u ∨ WordBefore p w u ∧ WordBefore p u v

/-- The circular order does not depend on the side of arrival. -/
theorem circular_iff (p : ℕ) (u v w : Word) : Circular p u v w ↔ Circular 0 u v w := by
  have key (p a b c : ℕ) (P Q R : Prop) :
      (SideBefore p a b ∨ a = b ∧ P) ∧ (SideBefore p b c ∨ b = c ∧ Q) ∨
        (SideBefore p b c ∨ b = c ∧ Q) ∧ (SideBefore p c a ∨ c = a ∧ R) ∨
        (SideBefore p c a ∨ c = a ∧ R) ∧ (SideBefore p a b ∨ a = b ∧ P) ↔
      if a = b then if b = c then P ∧ Q ∨ Q ∧ R ∨ R ∧ P else P else if b = c then Q else if c = a then R
        else Cyc a b c := by
    simp only [SideBefore, cyc_def]
    split_ifs <;> grind (splits := 40)
  unfold Circular
  rw [iff p u, iff p v, iff p w, key, ← key 0, ← iff, ← iff, ← iff]

end WordBefore

instance : LinearOrder F where
  lt x y := WordBefore 0 x.toWord y.toWord
  le x y := ¬WordBefore 0 y.toWord x.toWord
  le_refl _ := WordBefore.irrefl _ _
  le_trans x y z h h' zx := by
    by_cases e : x.toWord = y.toWord
    · exact h' (e ▸ zx)
    · exact h' (zx.trans ((WordBefore.total 0 e).resolve_right h))
  lt_iff_le_not_ge x y :=
    ⟨fun h => ⟨fun h' => WordBefore.irrefl _ _ (WordBefore.trans h h'), fun h' => h' h⟩, fun h => not_not.1 h.2⟩
  le_antisymm x y h h' := toWord_injective (not_not.1 fun e => (WordBefore.total 0 e).elim h' h)
  le_total x y := not_and_or.1 fun h => WordBefore.irrefl _ _ (WordBefore.trans h.1 h.2)
  toDecidableLE := Classical.decRel _
  toDecidableEq := inferInstance

theorem lt_iff_wordBefore {x y : F} : x < y ↔ WordBefore 0 x.toWord y.toWord := Iff.rfl

/-- Loops that leave in different directions are ordered by their directions. -/
theorem lt_of_dir_lt {x y : F} (h : dir x < dir y) : x < y :=
  (WordBefore.iff ..).2 (.inl (.inl ⟨Nat.zero_le _, .inl h⟩))

theorem dir_mono : Monotone dir := fun _ _ h => not_lt.1 fun h' => h.not_gt (lt_of_dir_lt h')

/-- Three loops in different directions lie around the circle as their directions lie around the vertex. -/
theorem cyc_of_cyc_dir {a b c : F} (h : Cyc (dir a) (dir b) (dir c)) : Cyc a b c :=
  have lt {x y : F} := lt_of_dir_lt (x := x) (y := y)
  Or.imp (.imp lt lt) (.imp (.imp lt lt) (.imp lt lt)) h

theorem letter_mul_lt_iff {l : Letter} {x y : F} (hx : dir x ≠ side (opposite l)) (hy : dir y ≠ side (opposite l)) :
    mk [l] * x < mk [l] * y ↔ WordBefore (side (opposite l)) x.toWord y.toWord := by
  rw [lt_iff_wordBefore, toWord_letter_mul hx, toWord_letter_mul hy, WordBefore.cons_iff]

/-- Multiplication by a letter preserves the circular order, if it cancels in at most one of the three words. -/
theorem cyc_letter_mul_of_dir {l : Letter} {a b : F} (ha : dir a ≠ side (opposite l))
    (hb : dir b ≠ side (opposite l)) (c : F) : Cyc (mk [l] * a) (mk [l] * b) (mk [l] * c) ↔ Cyc a b c := by
  refine Iff.trans ?_ (WordBefore.circular_iff (side (opposite l)) a.toWord b.toWord c.toWord)
  simp only [cyc_def, WordBefore.Circular]
  by_cases hc : dir c = side (opposite l)
  · have ca : WordBefore (side (opposite l)) c.toWord a.toWord :=
      (WordBefore.iff ..).2 (.inl (by unfold SideBefore dir at *; omega))
    have bc : ¬WordBefore (side (opposite l)) b.toWord c.toWord := fun h => by
      rcases (WordBefore.iff ..).1 h with h | ⟨h, -⟩ <;> simp only [SideBefore, dir] at * <;> omega
    simp only [ca, bc, ← letter_mul_lt_iff ha hb]
    have da := dir_letter_mul.2 ha
    have db := dir_letter_mul.2 hb
    rcases lt_or_gt_of_ne (dir_letter_mul.not.2 (not_not.2 hc)) with h | h
    · simp [lt_of_dir_lt (da ▸ h), (lt_of_dir_lt (db ▸ h)).not_gt]
    · simp [lt_of_dir_lt (db ▸ h), (lt_of_dir_lt (da ▸ h)).not_gt]
  · rw [letter_mul_lt_iff ha hb, letter_mul_lt_iff hb hc, letter_mul_lt_iff hc ha]

/-- If the letter cancels in two of the words, then its inverse cancels in at most one of the products. -/
theorem cyc_letter_mul (l : Letter) (a b c : F) : Cyc (mk [l] * a) (mk [l] * b) (mk [l] * c) ↔ Cyc a b c := by
  have rotate (a b c : F) : Cyc a b c ↔ Cyc b c a := or_rotate
  have two {a b : F} (h : dir a = side (opposite l) ↔ dir b = side (opposite l)) (c : F) :
      Cyc (mk [l] * a) (mk [l] * b) (mk [l] * c) ↔ Cyc a b c := by
    by_cases ha : dir a = side (opposite l)
    · have := cyc_letter_mul_of_dir (l := opposite l) (a := mk [l] * a) (b := mk [l] * b)
        (by simpa [dir_letter_mul] using ha) (by simpa [dir_letter_mul] using h.1 ha) (mk [l] * c)
      simpa only [mk_opposite, inv_mul_cancel_left] using this.symm
    · exact cyc_letter_mul_of_dir ha (h.not.1 ha) c
  by_cases ab : dir a = side (opposite l) ↔ dir b = side (opposite l)
  · exact two ab c
  by_cases bc : dir b = side (opposite l) ↔ dir c = side (opposite l)
  · rw [rotate, two bc, ← rotate]
  · rw [← rotate, two (by tauto), rotate]

/-- **The circular order of loops is left invariant.** -/
theorem cyc_mul_left (g : F) {a b c : F} (h : Cyc a b c) : Cyc (g * a) (g * b) (g * c) := by
  induction g using letter_induction with
  | one => simpa using h
  | cons l g _ ih => simpa only [mul_assoc, cyc_letter_mul] using ih

theorem one_le_loop (x : F) : 1 ≤ x := by
  by_cases h : x = 1
  · exact h.ge
  · exact (lt_of_dir_lt (by rw [dir_one]; exact Nat.pos_of_ne_zero (by simpa using h))).le

theorem lt_of_cyc_one {x y : F} (h : Cyc 1 x y) : x < y := by
  simp only [cyc_def, (one_le_loop y).not_gt, and_false, false_and, or_false] at h
  exact h.2

instance : CircularGroup F := ⟨one_le_loop, cyc_mul_left⟩

end BraidConjugacy
