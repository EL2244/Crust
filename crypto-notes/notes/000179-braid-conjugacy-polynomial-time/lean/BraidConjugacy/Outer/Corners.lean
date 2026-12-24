import BraidConjugacy.Outer.NextFixed

/-!
# The corners of two clashing braids

Let two braids each fix some essential loops, but none in common. Seen from the base point, their tubes overlap to form
a closed wall. Walk around the circle of directions, always to the next loop that the other braid fixes. The loops that
we meet belong to the corners of the wall, and do not depend on where we start. The walk gets all the way around in
polynomially many steps, since otherwise a wide closest return would be fixed by both braids. These loops play the part
of the starting arcs in the paper's Lemma 14.5.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n i : ℕ} {a b : Word} {α β : Braid} {x : F} {u v : ℕ → F}

/-- The loops that `β` fixes and that come next after a loop that `α` fixes. -/
def corners (n : ℕ) (α β : Braid) : Set F := {y | ∃ x, Essential n x ∧ α • x = x ∧ IsNext n β x y}

/-- A walk `u 0 < v 0 < u 1 < ⋯` that goes alternately to the next fixed loop of `α` and of `β`. -/
structure IsTour (n : ℕ) (α β : Braid) (u v : ℕ → F) : Prop where
  essential (i : ℕ) : Essential n (u i)
  fixed (i : ℕ) : β • u i = u i
  first (i : ℕ) : IsNext n α (u i) (v i)
  second (i : ℕ) : IsNext n β (v i) (u (i + 1))

theorem IsTour.mem_corners (h : IsTour n α β u v) (i : ℕ) : u (i + 1) ∈ corners n α β :=
  ⟨v i, (h.first i).essential, (h.first i).fixed, h.second i⟩

theorem IsTour.later (h : IsTour n α β u v) (k : ℕ) : IsTour n α β (fun i => u (k + i)) fun i => v (k + i) :=
  ⟨fun _ => h.essential _, fun _ => h.fixed _, fun _ => h.first _, fun _ => h.second _⟩

/-- **The walk soon passes every loop that `α` fixes,** up to full turns. -/
theorem IsTour.passes (h : IsTour n α β u v) (hα : α ∈ Br 0 n) (apart : ∀ x, Essential n x → α • x = x → β • x ≠ x)
    (hx : Essential n x) (fixed : α • x = x) :
    ∃ j : ℤ, ∃ i < iterations n, IsNext n β (turn n ^ j • x) (u (i + 1)) := by
  -- The walk soon completes a turn. Otherwise one return would serve both the `u i` and the `v i`, and both braids
  -- would fix it.
  have round : turn n • u 0 < u (wedgesFor (disc n).bound) := not_le.1 fun close => by
    obtain ⟨i, -, j, -, w, hw, -, hu, hv⟩ :=
      exists_common_return u v (fun i _ => h.essential i) (fun i _ => ⟨(h.first i).lt.le, (h.second i).lt⟩) close
    exact apart w hw (fixed_of_mem_crossings (h.first i).fixed (h.first j).fixed hv.1)
      (fixed_of_mem_crossings (h.fixed i) (h.fixed j) hu.1)
  obtain ⟨j, after, before⟩ := exists_turns_between (h.essential 0) hx
  have between (k : ℕ) (lt : turn n ^ j • x < u k) : ∃ i < k, u i ≤ turn n ^ j • x ∧ turn n ^ j • x < u (i + 1) := by
    induction k with
    | zero => exact (after.not_gt lt).elim
    | succ k ih =>
      rcases lt_or_ge (turn n ^ j • x) (u k) with earlier | le
      exacts [(ih earlier).imp fun i hi => ⟨by omega, hi.2⟩, ⟨k, by omega, le, lt⟩]
  obtain ⟨i, hi, le, lt⟩ := between _ (before.trans_lt round)
  have fixed : α • turn n ^ j • x = turn n ^ j • x := by rw [← turns_smul_comm hα, fixed]
  have passed := (h.first i).le _ (by simpa using hx.simple) fixed
    (le.lt_of_ne fun eq => apart _ (h.essential i) (eq ▸ fixed) (h.fixed i))
  exact ⟨j, i, by rw [iterations_eq, iterationsFor]; omega, h.essential _, h.fixed _, lt,
    fun z simple hz lt => (h.second i).le z simple hz (passed.trans_lt lt)⟩

/-! ## Computing the walk -/

/-- Two such braids that fix no common essential loop. -/
structure Clashing (n : ℕ) (a b : Word) : Prop where
  two_le : 2 ≤ n
  left : Sweeps n a
  right : Sweeps n b
  apart : ∀ x, Essential n x → braid a • x = x → braid b • x ≠ x

/-- The walk starts at any loop that `b` fixes. -/
def tourStart (n : ℕ) (b : Word) : LoopCode := (fixedLoop n b).getD ([], [])

/-- The loop that the walk reaches after `i` double steps. -/
def tour (n : ℕ) (a b : Word) (i : ℕ) : LoopCode := (fun c => nextFixed n b (nextFixed n a c))^[i] (tourStart n b)

theorem tour_zero : tour n a b 0 = tourStart n b := Function.iterate_zero_apply ..

theorem tour_succ : tour n a b (i + 1) = nextFixed n b (nextFixed n a (tour n a b i)) := Function.iterate_succ_apply' ..

theorem Clashing.isTour (h : Clashing n a b) :
    IsTour n (braid a) (braid b) (fun i => loop (tour n a b i)) fun i => loop (nextFixed n a (tour n a b i)) := by
  have first {c} (hc : Essential n (loop c) ∧ braid b • loop c = loop c) :=
    (h.left.nextFixed_spec hc.1 fun fixed => h.apart _ hc.1 fixed hc.2).1
  have second {c} (hc : Essential n (loop c) ∧ braid b • loop c = loop c) :=
    (h.right.nextFixed_spec (first hc).essential (h.apart _ (first hc).essential (first hc).fixed)).1
  have all (i : ℕ) : Essential n (loop (tour n a b i)) ∧ braid b • loop (tour n a b i) = loop (tour n a b i) := by
    induction i with
    | zero =>
      obtain ⟨x, hx, fixed⟩ := h.right.fixes
      rcases found : fixedLoop n b with _ | c
      · exact (fixedLoop_eq_none h.two_le h.right.onStrands found hx fixed).elim
      · rw [tour_zero, tourStart, found, Option.getD_some]
        exact fixedLoop_eq_some h.two_le h.right.onStrands found
    | succ i ih => exact tour_succ ▸ ⟨(second ih).essential, (second ih).fixed⟩
  refine ⟨fun i => (all i).1, fun i => (all i).2, fun i => first (all i), fun i => ?_⟩
  rw [tour_succ]
  exact second (all i)

/-- A bound on the lengths of the codes in the first `k` double steps. -/
def tourBound (n : ℕ) (a b : Word) (k : ℕ) : ℕ := codeLength (tourStart n b) +
  codeBound n ((tourStart n b).size + k * (nextGrowth n a + nextGrowth n b) + nextGrowth n a + nextGrowth n b)

/-- The loops grow additively along the walk, so their codes stay short. -/
theorem Clashing.codeLength_tour_le (h : Clashing n a b) {k : ℕ} (le : i ≤ k) :
    codeLength (tour n a b i) ≤ tourBound n a b k := by
  have walk := h.isTour
  have half (i : ℕ) :=
    h.left.nextFixed_spec (walk.essential i) fun fixed => h.apart _ (walk.essential i) fixed (walk.fixed i)
  have step (i : ℕ) {H} (small : Small H (loop (tour n a b i))) :=
    (h.right.nextFixed_spec (half i).1.essential (h.apart _ (half i).1.essential (half i).1.fixed)).2 _
      ((half i).2 H small).1
  simp only [← tour_succ] at step
  unfold tourBound
  generalize nextGrowth n a = A, nextGrowth n b = B at step
  have small (i : ℕ) : Small ((tourStart n b).size + i * (A + B)) (loop (tour n a b i)) := by
    induction i with
    | zero => rw [tour_zero]; exact (small_loop _).mono (Nat.le_add_right ..)
    | succ i ih => exact (step i ih).1.mono (by rw [Nat.succ_mul]; omega)
  cases i with
  | zero => rw [tour_zero]; exact Nat.le_add_right ..
  | succ i =>
    have small := (small i).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_succ_le le)) _)
    exact (step i small).2.trans (Nat.le_add_left ..)

theorem polyTimeOn_tour :
    PolyTimeOn (fun p : ℕ × Word × Word × ℕ => Clashing p.1 p.2.1 p.2.2.1) fun p => tour p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  polyTimeOn_iterate (step := fun (p : ℕ × Word × Word × ℕ) c => nextFixed p.1 p.2.2.1 (nextFixed p.1 p.2.1 c))
    (bound := fun p => tourBound p.1 p.2.1 p.2.2.1 p.2.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime) fun _ h _ le => h.codeLength_tour_le le

/-- The walk, computed with a clock. -/
def corner (n : ℕ) (a b : Word) (i : ℕ) : LoopCode :=
  clocked (fun p : ℕ × Word × Word × ℕ => Clashing p.1 p.2.1 p.2.2.1) (fun p => tour p.1 p.2.1 p.2.2.1 p.2.2.2)
    (n, a, b, i)

@[polytime] theorem polyTime_corner : PolyTime fun p : ℕ × Word × Word × ℕ => corner p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  polyTime_clocked ..

theorem Clashing.isTour_corner (h : Clashing n a b) :
    ∃ v, IsTour n (braid a) (braid b) (fun i => loop (corner n a b i)) v := by
  simp only [show ∀ i, corner n a b i = tour n a b i from fun i => polyTimeOn_tour.clocked_eq (a := (n, a, b, i)) h]
  exact ⟨_, h.isTour⟩

end BraidConjugacy
