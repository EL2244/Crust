import ThresholdCircuits.Tower.Shears

/-!
# Translations are short words

Let `W` be the product of one shear of each colour. Conjugation by `W` turns the translation by `u` into the translation
by `W u`. Since `W - 1` moves the first nonzero coordinate of a sequence one step on, every beginning of a sequence is
that of a polynomial in `W`, applied to the first unit vector. Horner's rule makes this a word of linear length.
-/

noncomputable section

namespace ThresholdCircuits.Tower

variable {F : Type} [Field F] {h m : ℕ} {u v : ℕ → F}

/-- One shear for each colour in the list. -/
def sweep (F : Type) [Field F] (l : List (ZMod h)) : List (Option (ZMod h) × F) := l.map fun k => (some k, 1)

theorem walk_sweep_add (l : List (ZMod h)) (u v : ℕ → F) :
    walk shear (sweep F l) (u + v) = walk shear (sweep F l) u + walk shear (sweep F l) v := by
  induction l generalizing u v with
  | nil => rfl
  | cons k l ih =>
    refine Eq.trans (congrArg (walk shear (sweep F l)) (funext fun m => ?_)) (ih _ _)
    cases m with
    | zero => simp [shear, shade]
    | succ m => simp only [shear, prev, Pi.add_apply]; split_ifs <;> ring

theorem walk_sweep_leading (l : List (ZMod h)) (hv : ∀ j < m, v j = 0) :
    (∀ j ≤ m, walk shear (sweep F l) v j = v j) ∧
      walk shear (sweep F l) v (m + 1) = v (m + 1) + (l.map fun k => if (m : ZMod h) = k then v m else 0).sum := by
  induction l generalizing v with
  | nil => simp [sweep]
  | cons k l ih =>
    have low : ∀ j ≤ m, shear (some k, 1) v j = v j := fun j hj => by
      cases j with
      | zero => simp [shear, shade]
      | succ j => simp [shear, prev, hv j hj]
    obtain ⟨h₁, h₂⟩ := ih fun j hj => (low j hj.le).trans (hv j hj)
    refine ⟨fun j hj => (h₁ j hj).trans (low j hj), h₂.trans ?_⟩
    rw [low m le_rfl]
    simp [shear, shade, prev, add_assoc]

variable (h) [NeZero h]

/-- The vectors that Horner's rule reaches in `m` steps. -/
inductive Horner : ℕ → (ℕ → F) → Prop
  | zero (m : ℕ) : Horner m 0
  | step {m : ℕ} {u : ℕ → F} (c : F) : Horner m u →
    Horner (m + 1) (walk shear (sweep F (Finset.univ : Finset (ZMod h)).toList) u + Pi.single 0 c)

variable {h}

theorem Horner.succ (hu : Horner h m u) : Horner h (m + 1) u := by
  induction hu with
  | zero m => exact .zero _
  | step c _ ih => exact ih.step c

theorem Horner.add (hu : Horner h m u) (hv : Horner h m v) : Horner h m (u + v) := by
  induction hu generalizing v with
  | zero m => rwa [zero_add]
  | step c hu ih =>
    cases hv with
    | zero => rw [add_zero]; exact hu.step c
    | step d hv =>
      have := (ih hv).step (c + d)
      rwa [walk_sweep_add, Pi.single_add, add_add_add_comm] at this

variable [CharP F 2]

theorem exists_horner_leading (m : ℕ) (c : F) : ∃ u, Horner h (m + 1) u ∧ (∀ j < m, u j = 0) ∧ u m = c := by
  induction m with
  | zero =>
    refine ⟨_, (Horner.zero 0).step c, by simp, ?_⟩
    rw [Pi.add_apply, (walk_sweep_leading (m := 0) _ (by simp)).1 0 le_rfl]
    simp
  | succ m ih =>
    obtain ⟨u, hu, low, rfl⟩ := ih
    obtain ⟨h₁, h₂⟩ := walk_sweep_leading (Finset.univ : Finset (ZMod h)).toList low
    refine ⟨_, hu.succ.add (hu.step 0), fun j hj => ?_, ?_⟩
    · simp [h₁ j (Nat.le_of_lt_succ hj), CharTwo.add_self_eq_zero]
    · simp [h₂, ← add_assoc, CharTwo.add_self_eq_zero]

/-- In `m` steps, Horner's rule matches the first `m` coordinates of any sequence. -/
theorem exists_horner (m : ℕ) (v : ℕ → F) : ∃ u, Horner h m u ∧ ∀ j < m, u j = v j := by
  induction m with
  | zero => exact ⟨0, .zero 0, by simp⟩
  | succ m ih =>
    obtain ⟨u, hu, agree⟩ := ih
    obtain ⟨u', hu', low, top⟩ := exists_horner_leading (h := h) m (v m - u m)
    refine ⟨_, hu.succ.add hu', fun j hj => ?_⟩
    obtain rfl | hj := (Nat.le_of_lt_succ hj).eq_or_lt
    · simp [top]
    · simp [agree j hj, low j hj]

omit [NeZero h] in
theorem shear_shear (two : (2 : ZMod h) ≠ 0) (g : Option (ZMod h) × F) (v : ℕ → F) : shear g (shear g v) = v := by
  simpa [CharTwo.add_self_eq_zero] using (isAction_shear two g.1).add g.2 g.2 v

/-- On the first `m` coordinates, every translation is a word of length `O(m)`. -/
theorem exists_translation (two : (2 : ZMod h) ≠ 0) (m : ℕ) (t : ℕ → F) :
    ∃ w : List (Option (ZMod h) × F), w.length ≤ (2 * h + 1) * m ∧ ∀ v, ∀ j < m, walk shear w v j = v j + t j := by
  obtain ⟨u, hu, agree⟩ := exists_horner (h := h) m t
  suffices ∃ w : List (Option (ZMod h) × F), w.length ≤ (2 * h + 1) * m ∧ ∀ v, walk shear w v = v + u from
    this.imp fun w hw => ⟨hw.1, fun v j hj => by rw [hw.2, Pi.add_apply, agree j hj]⟩
  clear agree
  induction hu with
  | zero m => exact ⟨[], by simp, by simp⟩
  | step c _ ih =>
    obtain ⟨w, short, hw⟩ := ih
    let W := sweep F (Finset.univ : Finset (ZMod h)).toList
    refine ⟨W.reverse ++ w ++ W ++ [(none, c)], by simp [W, sweep, mul_add]; omega, fun v => ?_⟩
    have back := walk_reverse_walk (shear_shear two) W.reverse v
    rw [List.reverse_reverse] at back
    rw [walk_append, walk_append, walk_append, hw, walk_sweep_add, back, ← add_assoc]
    funext j
    cases j <;> simp [shear, shade, prev]

end ThresholdCircuits.Tower
