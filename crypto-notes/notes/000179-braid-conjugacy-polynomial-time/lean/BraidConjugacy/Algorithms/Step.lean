import BraidConjugacy.Algorithms.Move
import BraidConjugacy.Loops.Boundary

/-!
# One move shortens a simple loop

Each letter of a word has a *lasso*: follow the word up to that letter, go around its peg and come back. Suppose that a
simple loop starts with the letter `a`, and move the peg of `a` to the end of the row. No later part of the loop crosses
its first stretch, so the move adds no letters, except to the run by which the loop comes home. It only deletes letters,
among them the first, whose lasso is simple. So the number of simple lassos goes down.

This step takes the place of the Rauzy induction in the paper's Appendix A.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {lo hi N : ℕ} {a l : Letter} {m p q r w : Word} {c d s : F}

open Classical in
/-- The number of letters of a word whose lassos are simple, when the word is read after the path `c`. -/
def simpleLassos (c : F) : Word → ℕ
  | [] => 0
  | l :: w => (if Simple (c * mk [l] * c⁻¹) then 1 else 0) + simpleLassos (c * mk [l]) w

/-- Apart from a final run, the loop `s` has at most `N` simple lassos. -/
def FewLassos (lo hi N : ℕ) (s : F) : Prop := ∃ m r, IsRun lo hi r ∧ s = mk m * mk r ∧ simpleLassos 1 m ≤ N

/-- Cancellation only removes lassos. -/
theorem exists_toWord_eq (m : Word) (hr : IsRun lo hi r) : ∃ m' r', IsRun lo hi r' ∧
    (mk m * mk r : F).toWord = m' ++ r' ∧ ∀ c, simpleLassos c m' ≤ simpleLassos c m := by
  induction m with
  | nil => exact ⟨[], r, hr, hr.toWord_mk, fun _ => le_rfl⟩
  | cons l m ih =>
    obtain ⟨m', r', hr', eq, le⟩ := ih
    rw [show (mk (l :: m) * mk r : F) = mk [l] * (mk m * mk r) from rfl]
    generalize (mk m * mk r : F) = x at eq
    by_cases cancel : dir x = side (opposite l)
    · obtain ⟨u, hu⟩ := headSide_eq_side.1 cancel
      have rest := (toWord_of_eq_append (u := [opposite l]) hu).2
      rw [mk_opposite, inv_inv] at rest
      rw [hu] at eq
      cases m' with
      | nil =>
        exact ⟨[], u, (show IsRun lo hi (opposite l :: u) from eq ▸ hr').of_cons.2.2.2, rest, fun _ => Nat.zero_le _⟩
      | cons l' m' =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        refine ⟨m', r', hr', rest, fun c => ?_⟩
        have := le (c * mk [l])
        rw [simpleLassos, mk_opposite, mul_inv_cancel_right] at this
        rw [simpleLassos]
        omega
    · exact ⟨l :: m', r', hr', by rw [toWord_letter_mul cancel, eq]; rfl, fun c => Nat.add_le_add_left (le _) _⟩

theorem FewLassos.reduced (h : FewLassos lo hi N s) :
    ∃ m r, IsRun lo hi r ∧ s.toWord = m ++ r ∧ simpleLassos 1 m ≤ N := by
  obtain ⟨m, r, hr, rfl, le⟩ := h
  obtain ⟨m', r', hr', eq, le'⟩ := exists_toWord_eq m hr
  exact ⟨m', r', hr', eq, (le' 1).trans le⟩

/-- The rest `q` of the loop can be entered after the detour `d`. The letter `a` can be entered from both sides of the
first stretch, unless it begins the final run. -/
def Enters (lo hi : ℕ) (a : Letter) (d : F) (q : Word) : Prop :=
  ∀ l w, q = l :: w → (l = a → IsRun lo hi q) → d = detour a (gap l)

theorem lt_gap_iff (h : l ≠ a) : a.1 < gap l ↔ side a < side l := by
  obtain ⟨i, _ | _⟩ := l <;> obtain ⟨j, _ | _⟩ := a <;> simp [gap] at h ⊢ <;> omega

@[simp] theorem detour_gap_self : detour a (gap a) = 1 := by
  obtain ⟨j, _ | _⟩ := a <;> simp [gap, detour]

@[simp] theorem detour_gap_opposite : detour a (gap (opposite a)) = mk [a] := by
  obtain ⟨j, _ | _⟩ := a <;> simp [gap, detour]

theorem detour_eq (a : Letter) (k : ℕ) : detour a k = 1 ∨ detour a k = mk [a] := by
  unfold detour
  split <;> simp

/-- Between two letters, a simple loop stays on one side of its first stretch. -/
theorem Simple.enters (simple : Simple s) (mem : s ∈ Fr lo hi) (first : dir s = side a)
    (eq : s.toWord = p ++ l :: q) (hl : opposite l ≠ a) : Enters lo hi a (detour a (gap (opposite l))) q := by
  rintro l' w rfl isRun
  obtain ⟨hp, hq⟩ := toWord_of_eq_append (u := p ++ [l]) (v := l' :: w) (by simpa using eq)
  have du : dir (mk (p ++ [l]))⁻¹ = side (opposite l) := by rw [dir, toWord_inv, hp, invRev_concat]; rfl
  generalize (mk (p ++ [l]) : F)⁻¹ = u at hq du
  have dv : dir (u * s) = side l' := by rw [dir, hq]; rfl
  -- Seen from the point between the two letters, the loop comes from `u` and goes on to `u * s`. This chord does not
  -- cross the chord from `1` to `s`.
  have hu : 1 < u := lt_of_dir_lt (by simpa [du] using Nat.pos_of_ne_zero (side_ne_zero _))
  have hv : 1 < u * s := lt_of_dir_lt (by simpa [dv] using Nat.pos_of_ne_zero (side_ne_zero _))
  have up : side (opposite l) < side a → ¬s < u * s := fun h h' =>
    simple u (.inl ⟨.inl ⟨hu, lt_of_dir_lt (by omega)⟩, .inl ⟨hu.trans (lt_of_dir_lt (by omega)), h'⟩⟩)
  have down : side a < side (opposite l) → ¬u * s < s := fun h h' =>
    simple u (.inr ⟨.inl ⟨hv, h'⟩, .inl ⟨hv.trans h', lt_of_dir_lt (by omega)⟩⟩)
  have ne := mt side_inj.1 hl
  suffices a.1 < gap (opposite l) ↔ a.1 < gap l' by simp only [detour, this]
  rw [lt_gap_iff hl]
  by_cases hl' : l' = a
  · -- The rest is a run that starts with `a`. It turns as sharply as a loop can, which tells us its side of `s`.
    subst hl'
    obtain ⟨hr, h₁, h₂, -⟩ := (isRun rfl).of_cons
    have ends : u * s = mk (run lo hi (gap l') l'.2) := by rw [← hr, ← hq, mk_toWord]
    have moved : u * s ≠ s := mul_ne_right.2 hu.ne'
    obtain ⟨j, _ | _⟩ := l'
    · have : s < u * s := lt_of_le_of_ne (ends ▸ le_around_inv_of_dir (hi := j + 1) mem (by rw [first]; rfl)) moved.symm
      have := mt up (not_not.2 this)
      simp only [gap, Bool.cond_false]
      omega
    · have : u * s < s := lt_of_le_of_ne (not_lt.1 fun lt => by
        have below : (around lo j)⁻¹ < s := lt_of_dir_lt <| by
          have := dir_of_mem_Fr (inv_mem (around_mem_Fr (le_refl lo) (le_refl j)))
          rw [first, side_true]
          omega
        have := cyc_mul_left (around lo j) (.inl ⟨below, lt⟩)
        rw [ends, show gap (j, true) = j from rfl, mk_run h₁ h₂.le, mul_inv_cancel, mul_inv_cancel_left] at this
        exact not_cyc_around (mul_mem (around_mem_Fr le_rfl h₂.le) mem) this) moved
      have := mt down (not_not.2 this)
      simp only [gap, Bool.cond_true]
      omega
  · -- Otherwise the first letters decide the sides.
    have ne' := mt side_inj.1 hl'
    have h₁ (h) : ¬side a < side l' := fun _ => up h (lt_of_dir_lt (by omega))
    have h₂ (h) : ¬side l' < side a := fun _ => down h (lt_of_dir_lt (by omega))
    rw [lt_gap_iff hl']
    omega

/-- A letter is either deleted by the move or becomes one letter with the same lasso. -/
theorem move_letter (h : lo ≤ a.1) (h' : a.1 < hi) (hl : lo ≤ l.1 ∧ l.1 < hi) (hd : d = 1 ∨ d = mk [a])
    (enters : Enters lo hi a d (l :: q)) (leaves : opposite l ≠ a → Enters lo hi a (detour a (gap (opposite l))) q) :
    ∃ d', (d' = 1 ∨ d' = mk [a]) ∧ Enters lo hi a d' q ∧
      (d * mk [l] = d' ∨ d = d' ∧ ∃ l', braid (move lo hi a) • mk [l'] = d * mk [l] * d⁻¹) := by
  have letter := exists_move_smul_letter h h' hl.1 hl.2
  by_cases h₁ : l = a
  · subst h₁
    refine ⟨_, detour_eq .., leaves (mt side_inj.2 (side_opposite_ne l)), ?_⟩
    rcases hd with rfl | rfl
    · exact .inl (by rw [one_mul, detour_gap_opposite])
    · rw [detour_gap_self, one_mul, inv_one, mul_one] at letter
      exact .inr ⟨detour_gap_opposite.symm, by rwa [mul_inv_cancel_right]⟩
  obtain rfl := enters l q rfl fun h => (h₁ h).elim
  by_cases h₂ : opposite l = a
  · obtain rfl : l = opposite a := by rw [← h₂, opposite_opposite]
    refine ⟨detour a (gap (q.headD a)), detour_eq .., by rintro l w rfl -; rfl, ?_⟩
    rcases detour_eq a (gap (q.headD a)) with eq | eq <;> rw [eq]
    · exact .inl (by rw [detour_gap_opposite, mk_opposite, mul_inv_cancel])
    · exact .inr ⟨detour_gap_opposite, letter⟩
  · refine ⟨_, detour_eq .., leaves h₂, .inr ⟨?_, letter⟩⟩
    have : a.1 < gap l ↔ a.1 < gap (opposite l) := by
      obtain ⟨i, _ | _⟩ := l <;> obtain ⟨j, _ | _⟩ := a <;> simp [gap] at h₁ h₂ ⊢ <;> omega
    simp only [detour, this]

/-- So the move gives a word and its final run no new simple lassos. The path `d` is the detour at their start. -/
theorem move_word (h : lo ≤ a.1) (h' : a.1 < hi) (hr : IsRun lo hi r) (hm : ∀ l ∈ m, lo ≤ l.1 ∧ l.1 < hi)
    (hd : d = 1 ∨ d = mk [a]) (enters : Enters lo hi a d (m ++ r))
    (leaves : ∀ p l q, m ++ r = p ++ l :: q → opposite l ≠ a → Enters lo hi a (detour a (gap (opposite l))) q) :
    ∃ m' r', IsRun lo hi r' ∧ braid (move lo hi a) • (mk m' * mk r') = d * (mk m * mk r) ∧
      ∀ c, simpleLassos c m' ≤ simpleLassos (braid (move lo hi a) • c * d) m := by
  classical
  induction m generalizing d with
  | nil =>
    obtain ⟨k, e, h₁, h₂, rfl, rfl⟩ : ∃ k e, lo ≤ k ∧ k ≤ hi ∧ r = run lo hi k e ∧ d = detour a k := by
      cases r with
      | nil =>
        have : d = detour a lo ∨ d = detour a hi := by
          simp only [detour, h', h.not_gt]
          cases a.2 <;> simpa [or_comm] using hd
        rcases this with eq | eq
        · exact ⟨lo, false, le_rfl, by omega, by simp [run, aroundWord, invRev], eq⟩
        · exact ⟨hi, true, by omega, le_rfl, by simp [run, aroundWord], eq⟩
      | cons l r =>
        obtain ⟨eq, h₁, h₂, -⟩ := hr.of_cons
        exact ⟨gap l, l.2, h₁.trans (le_gap l), (gap_le l).trans h₂, eq, enters l r rfl fun _ => hr⟩
    obtain ⟨r', hr', eq⟩ := exists_move_smul_run h h' h₁ h₂ e
    exact ⟨[], r', hr', eq, fun _ => le_rfl⟩
  | cons l m ih =>
    obtain ⟨d', hd', enters', step⟩ := move_letter h h' (hm l (by simp)) hd enters (leaves [] l _ rfl)
    obtain ⟨m', r', hr', eq, le⟩ := ih (fun l hl => hm l (by simp [hl])) hd' enters'
      fun p l' q eq => leaves (l :: p) l' q (congrArg (l :: ·) eq)
    have cons (l : Letter) (m r : Word) : (mk (l :: m) * mk r : F) = mk [l] * (mk m * mk r) := rfl
    rcases step with rfl | ⟨rfl, l', hl'⟩
    · refine ⟨m', r', hr', by rw [eq, cons, mul_assoc], fun c => (le c).trans ?_⟩
      rw [simpleLassos, mul_assoc _ d]
      exact Nat.le_add_left ..
    · refine ⟨l' :: m', r', hr', by rw [cons, cons, smul_mul', eq, hl']; simp only [mul_assoc, inv_mul_cancel_left],
        fun c => Nat.add_le_add (if_congr ?_ rfl rfl).le ((le _).trans_eq ?_)⟩
      · rw [← (braid (move lo hi a)).simple_smul (x := c * _ * _)]
        simp only [smul_mul', smul_inv', hl', mul_assoc, mul_inv_rev]
      · simp only [smul_mul', hl', mul_assoc, inv_mul_cancel, mul_one]

/-- **The move removes a simple lasso,** unless the loop is a run already. -/
theorem FewLassos.move (few : FewLassos lo hi N s) (simple : Simple s) (mem : s ∈ Fr lo hi) (first : s.toWord = a :: w)
    (notRun : ¬IsRun lo hi s.toWord) : ∃ N' < N, FewLassos lo hi N' ((braid (move lo hi a))⁻¹ • s) := by
  obtain ⟨_ | ⟨a', m⟩, r, hr, eq, le⟩ := few.reduced
  · exact (notRun (eq ▸ hr)).elim
  obtain rfl := (List.cons.inj (first.symm.trans eq)).1
  have letters := mem_Fr_iff.1 mem
  rw [eq] at letters
  have ha := letters a (by simp)
  have planar := fun p l q => simple.enters (a := a) (p := p) (l := l) (q := q) mem (by rw [dir, eq]; rfl)
  obtain ⟨m', r', hr', image, le'⟩ := move_word (m := m) ha.1 ha.2 hr (fun l hl => letters l (by simp [hl]))
    (detour_eq a _) (planar [] a _ eq (mt side_inj.2 (side_opposite_ne a)))
    fun p l q h => planar (a :: p) l q (eq.trans (congrArg (a :: ·) h))
  rw [detour_gap_opposite] at image le'
  refine ⟨_, ?_, m', r', hr', inv_smul_eq_iff.2 (by rw [image, ← mk_toWord (x := s), eq]; rfl), le' 1⟩
  have lasso : Simple (mk [a] : F) := by
    have := isLoop_around (Nat.lt_succ_self a.1) le_rfl
    rw [around_succ_self] at this
    rw [mk_letter]
    cases a.2
    exacts [this.inv.simple, this.simple]
  rw [simpleLassos, one_mul, inv_one, mul_one, ite_eq_left lasso] at le
  rw [smul_one, one_mul]
  omega

end BraidConjugacy
