import MatrixMortality.TwoByTwo.Graph

/-!
# The machine as a walk (Lemma 5.2)

The machine halts if and only if some complete path erases all its marks. The walker leaves a mark at every turn. The
sweeps can erase only marks on the axes, and a walk that always turns on an axis runs the machine.
-/

namespace MatrixMortality.TwoByTwo

open Complexity Finsupp

variable {M : CounterMachine 2} {n N : ℕ} {c c' : ℕ × ℕ} {op : Op} {s t : Vertex M} {x y : Point}
  {e : Edge (Vertex M) Move} {π : List (Edge (Vertex M) Move)}

/-! ## The height of the walker represents the counters -/

/-- `N = 2^n₁ 3^n₂ w` with `w` prime to 6. -/
def Represents (N : ℕ) (c : ℕ × ℕ) : Prop := ∃ w, Nat.Coprime 6 w ∧ N = pack c * w

theorem represents_input (n : ℕ) : Represents (2 ^ n) (n, 0) := ⟨1, by simp, by simp [pack]⟩

theorem Represents.pos : Represents N c → 0 < N
  | ⟨w, hw, h⟩ => h ▸ Nat.mul_pos (pack_pos c) (Nat.pos_of_ne_zero (by rintro rfl; simp at hw))

theorem Represents.condition_iff : Represents N c → (op.Condition N ↔ ∃ c', op.Acts c c')
  | ⟨_, hw, h⟩ => h ▸ Op.condition_iff hw

/-- The extra factors 5 and 7 do not change the counters. -/
theorem Represents.next (h : Represents N c) (acts : op.Acts c c') : Represents (op.next N) c' := by
  obtain ⟨w, hw, rfl⟩ := h
  have padded : op.next (pack c * w) = 7 * (pack c' * w) ∨ op.next (pack c * w) = 35 * (pack c' * w) := by
    cases acts <;> simp only [Op.next, pack_succ_left, pack_succ_right, mul_assoc, or_true] <;> omega
  rcases padded with h | h
  · exact ⟨7 * w, .mul_right (by decide) hw, by rw [h]; ring⟩
  · exact ⟨35 * w, .mul_right (by decide) hw, by rw [h]; ring⟩

/-! ## The first and last edges -/

theorem sixteen_dvd_marks (h : IsPath (Inner M) s π t) (x y : Point) : 16 ∣ marks x π y := by
  induction h generalizing x with
  | nil => simp
  | cons he _ ih =>
    rw [marks, Finsupp.add_apply, single_apply]
    exact dvd_add (by split <;> simp [sixteen_dvd_mark he]) (ih _)

/-- Only `first` and `last` have odd marks, so `last` has to land on the first mark. This leaves 16 there, which the
inner edges have to erase on their way from `(0, N)` to `(7N, 0)`. -/
theorem balanced_complete_iff (h : IsPath (Inner M) s π t) : Balanced (complete N π) ↔
    ((0, N) : Point) + displacement π = (7 * (N : ℤ), 0) ∧ single ((0, N) : Point) 16 + marks (0, N) π = 0 := by
  have lands : ((0, N) : Point) + displacement π = (7 * (N : ℤ), 0) ↔
      ((0, N) : Point) + displacement π + (-7 * (N : ℤ), (N : ℤ)) = (0, (N : ℤ)) := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  have even := sixteen_dvd_marks h (0, N) (0, N)
  simp only [lands, Balanced, complete, first, last, marks, marks_append, zero_add, add_zero]
  generalize ((0, N) : Point) + displacement π + _ = z
  simp only [Finsupp.ext_iff, Finsupp.add_apply, single_apply, coe_zero, Pi.zero_apply]
  constructor
  · intro zero
    obtain rfl : z = (0, (N : ℤ)) := by have := zero (0, N); grind
    exact ⟨rfl, fun y => by have := zero y; grind⟩
  · rintro ⟨rfl, zero⟩ y
    have := zero y
    grind

/-! ## A balanced complete path runs the machine -/

/-- The point lies on one of the two axes. -/
def OnAxes (y : Point) : Prop := y.1 = 0 ∨ y.2 = 0

/-- The walker is on the line that the computation on input `n` prescribes for the vertex. -/
def OnCourse (n : ℕ) : Vertex M → Point → Prop
  | .X q, x => ∃ c N, Reaches M n q c ∧ Represents N c ∧ ∃ k : ℕ, x = ((0, N) : Point) + k • (7, -1)
  | .Y r, x =>
    ∃ c N, Reaches M n (some r.src) c ∧ Represents N c ∧ ∃ k : ℕ, x = ((7 * N, 0) : Point) + k • r.op.loopStep
  | _, _ => False

/-- The walker stays on course if it turns on an axis. -/
theorem OnCourse.step (he : e ∈ Bouncing M) (h : OnCourse n e.src x)
    (turn : e.label.mark ≠ 0 → OnAxes (x + e.label.step)) : OnCourse n e.dst (x + e.label.step) := by
  cases he <;> obtain ⟨c, N, reach, rep, k, rfl⟩ := h
  case descend | loop => exact ⟨c, N, reach, rep, k + 1, by rw [succ_nsmul, add_assoc]⟩
  case turn =>
    refine ⟨c, N, reach, rep, 0, ?_⟩
    simp [OnAxes] at turn ⊢
    omega
  case exit r z hr hz =>
    set y := ((7 * N, 0) : Point) + k • r.op.loopStep + z with hy
    have above : 0 < y.2 := by
      have : 0 < z.2 ∧ 0 < r.op.loopStep.2 := by revert hz; cases r.op <;> simp [Op.exitSteps, Op.loopStep] <;> grind
      simpa [hy] using add_pos_of_nonneg_of_pos (mul_nonneg (Int.natCast_nonneg k) this.2.le) this.1
    have vertical : y = (0, y.2) := Prod.ext ((turn (by simp)).resolve_right above.ne') rfl
    obtain ⟨condition, height⟩ := (r.op.lands_iff rep.pos).1 ⟨k, z, hz, vertical⟩
    obtain ⟨c', acts⟩ := rep.condition_iff.1 condition
    exact ⟨c', _, reach.tail (.rule hr acts), rep.next acts, 0, by simpa [← height] using vertical⟩

theorem marks_nonneg (h : IsPath (Bouncing M) s π t) (x y : Point) : 0 ≤ marks x π y := by
  induction h generalizing x with
  | nil => simp
  | cons he _ ih =>
    rw [marks, Finsupp.add_apply, single_apply]
    exact add_nonneg (by cases he <;> split <;> simp) (ih _)

/-- A walk that always turns on an axis runs the machine. -/
theorem OnCourse.path (h : IsPath (Bouncing M) s π t) (start : OnCourse n s x)
    (turns : ∀ y, ¬OnAxes y → marks x π y = 0) : OnCourse n t (x + displacement π) := by
  induction h generalizing x with
  | nil => simpa using start
  | @cons e π t he h ih =>
    -- Marks of phase 0 do not cancel one another.
    have each (y) (off : ¬OnAxes y) : marks x [e] y = 0 ∧ marks (x + e.label.step) π y = 0 :=
      (add_eq_zero_iff_of_nonneg (marks_nonneg (.cons he .nil) x y) (marks_nonneg h _ y)).1 (by simpa using turns y off)
    rw [displacement_cons, ← add_assoc]
    exact ih (start.step he (not_imp_comm.1 fun off => by simpa using (each _ off).1)) fun y off => (each y off).2

/-- If the sweeps end on the horizontal axis, they touch only that axis and the vertical line on which they begin. -/
theorem marks_of_sweeps (h : IsPath (Sweeping M) s π .Left) (ends : (x + displacement π).2 = 0) :
    (2 ≤ s.phase → x.2 = 0) ∧ (marks x π y ≠ 0 → y.2 = 0 ∨ s.phase < 2 ∧ y.1 = x.1) := by
  induction π generalizing s x with
  | nil => simp_all
  | cons e π ih =>
    obtain ⟨he, rfl, rest⟩ := isPath_cons.1 h
    replace ih := ih (x := x + e.label.step) rest (by rwa [add_assoc])
    simp only [marks, Finsupp.add_apply, single_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at ih ⊢
    generalize marks (x + e.label.step) π y = m at ih
    cases he <;> simp only [Vertex.phase] at ih ⊢ <;> split <;> omega

/-- A path passes through the phases in order. -/
theorem split_at_halt (h : IsPath (Inner M) s π .Left) :
    if s.phase = 0 then
      ∃ π₀ π₁, π = π₀ ++ π₁ ∧ IsPath (Bouncing M) s π₀ (.X none) ∧ IsPath (Sweeping M) (.X none) π₁ .Left
    else IsPath (Sweeping M) s π .Left := by
  induction π generalizing s with
  | nil => simp [isPath_nil.1 h]
  | cons e π ih =>
    obtain ⟨he | he, rfl, rest⟩ := isPath_cons.1 h <;> replace ih := ih rest
    · rw [ite_eq_left (by cases he <;> rfl)] at ih ⊢
      obtain ⟨π₀, π₁, rfl, bounces, sweeps⟩ := ih
      exact ⟨e :: π₀, π₁, rfl, .cons he bounces, sweeps⟩
    · rw [ite_eq_right (by cases he <;> simp)] at ih
      split
      · have halt : e.src = .X none := by cases he <;> first | rfl | contradiction
        exact ⟨[], e :: π, rfl, isPath_nil.2 halt, halt ▸ .cons he ih⟩
      · exact .cons he ih

/-- A balanced complete path has all its turns on the axes, so it follows the computation to the halting state. -/
theorem halts_of_balanced (h : IsPath (Inner M) (initial M) π .Left) (balanced : Balanced (complete (2 ^ n) π)) :
    M.Halts n := by
  have rep := represents_input n
  generalize 2 ^ n = N at rep balanced
  obtain ⟨ends, erased⟩ := (balanced_complete_iff h).1 balanced
  obtain ⟨π₀, π₁, rfl, bounces, sweeps⟩ := split_at_halt h
  rw [displacement_append, ← add_assoc] at ends
  set x := ((0, N) : Point) + displacement π₀
  have total (y) : single ((0, N) : Point) 16 y + (marks (0, N) π₀ y + marks x π₁ y) = 0 := by
    simpa using DFunLike.congr_fun erased y
  have swept (y) := (marks_of_sweeps (y := y) sweeps (congrArg Prod.snd ends)).2
  -- The first mark is not on the horizontal axis, so it is the vertical sweep that erases it.
  have vertical : x.1 = 0 := by
    have := total (0, N)
    have := marks_nonneg bounces (0, N) (0, N)
    have := swept (0, N)
    have := rep.pos
    simp only [single_eq_same] at *
    omega
  -- So nothing off the axes is erased, and all the turns were on the axes.
  have turns (y) (off : ¬OnAxes y) : marks (0, N) π₀ y = 0 := by
    have sum := total y
    have := swept y
    rw [single_apply, ite_eq_right (by rintro rfl; exact off (.inl rfl))] at sum
    unfold OnAxes at off
    omega
  obtain ⟨c, -, reach, -⟩ := OnCourse.path (n := n) bounces ⟨_, N, .refl, rep, 0, by simp⟩ turns
  exact reach.halts

/-! ## A halting computation gives a balanced complete path -/

/-- From the vertex `s` and the point `x`, the walker can erase the marks `f` and arrive at `Left` and at `(7N₀, 0)`. -/
def CanErase (N₀ : ℕ) (s : Vertex M) (x : Point) (f : Point →₀ ℤ) : Prop :=
  ∃ π, IsPath (Inner M) s π .Left ∧ x + displacement π = (7 * (N₀ : ℤ), 0) ∧ f + marks x π = 0

variable {N₀ : ℕ} {f : Point →₀ ℤ} {z : Point}

theorem CanErase.move {c : ℤ} (he : ⟨s, ⟨z, c⟩, t⟩ ∈ Inner M) (h : CanErase N₀ t y (f + single y c)) (hy : x + z = y) :
    CanErase N₀ s x f := by
  obtain ⟨π, path, ends, erased⟩ := hy ▸ h
  exact ⟨_, .cons he path, by rwa [add_assoc] at ends, by rwa [add_assoc] at erased⟩

theorem CanErase.glide (he : ⟨s, ⟨z, 0⟩, t⟩ ∈ Inner M) (h : CanErase N₀ t y f) (hy : x + z = y) : CanErase N₀ s x f :=
  .move he (by simpa using h) hy

theorem CanErase.loop (he : ⟨s, ⟨z, 0⟩, s⟩ ∈ Inner M) (k : ℕ) (h : CanErase N₀ s (x + k • z) f) :
    CanErase N₀ s x f := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (.glide he h (by rw [succ_nsmul, add_assoc]))

/-- All the marks of `f` equal 16 and lie in the set `A`. -/
def MarksIn (f : Point →₀ ℤ) (A : Point → Prop) : Prop := ∀ y, f y = 0 ∨ f y = 16 ∧ A y

variable {A B : Point → Prop}

theorem MarksIn.mono (h : MarksIn f A) (sub : ∀ y, A y → B y) : MarksIn f B := by grind [MarksIn]

theorem MarksIn.mark (h : MarksIn f A) (new : ¬A x) : MarksIn (f + single x 16) fun y => A y ∨ y = x := fun y => by
  have := h y
  rw [Finsupp.add_apply, single_apply]
  grind

theorem MarksIn.erase (h : MarksIn f A) (x : Point) :
    ∃ c, (c = 0 ∨ c = -16) ∧ MarksIn (f + single x c) fun y => A y ∧ y ≠ x := by
  refine ⟨-f x, by have := h x; grind, fun y => ?_⟩
  have := h y
  rw [Finsupp.add_apply, single_apply]
  grind

/-- Phases 2 and 3: sweep to the right as far as `(b, 0)`, and return. -/
theorem canErase_right {b : ℕ} (far : 7 * N₀ ≤ b) (k : ℕ) (h : MarksIn f fun y => y.2 = 0 ∧ b - k < y.1 ∧ y.1 ≤ b) :
    CanErase N₀ (.Right : Vertex M) (b - k, 0) f := by
  induction k generalizing f with
  | zero =>
    obtain rfl : f = 0 := Finsupp.ext fun y => (h y).resolve_right (by omega)
    exact .glide (.inr .toLeft) (.loop (.inr .left) (b - 7 * N₀) ⟨[], .nil, by simp; omega, by simp⟩) rfl
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := h.erase (b - k, 0)
    exact .move (.inr (.right hc)) (ih (h.mono (by grind))) (by simp; omega)

/-- Phase 1: sweep down to the origin. -/
theorem canErase_down {b : ℕ} (far : 7 * N₀ ≤ b) (k : ℕ)
    (h : MarksIn f fun y => y.1 = 0 ∧ 0 < y.2 ∧ y.2 < k ∨ y.2 = 0 ∧ 0 < y.1 ∧ y.1 ≤ b) :
    CanErase N₀ (.Down : Vertex M) (0, k) f := by
  induction k generalizing f with
  | zero => exact .glide (.inr .toRight) (canErase_right far b (h.mono (by omega))) (by simp)
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := h.erase (0, k)
    exact .move (.inr (.down hc)) (ih (h.mono (by grind))) (by simp)

/-- Phase 0: follow the computation. Every bounce moves outward, so the marks lie at distinct points of the axes. -/
theorem canErase_of_halts {config : State M × ℕ × ℕ} (halts : Relation.ReflTransGen (Step M) config (none, c))
    (rep : Represents N config.2) (far : N₀ ≤ N)
    (h : MarksIn f fun y => y.1 = 0 ∧ 0 < y.2 ∧ y.2 ≤ N ∨ y.2 = 0 ∧ 0 < y.1 ∧ y.1 < 7 * N) :
    CanErase N₀ (.X config.1) (0, N) f := by
  induction halts using Relation.ReflTransGen.head_induction_on generalizing N f with
  | refl => exact .glide (.inr .toDown) (canErase_down (b := 7 * N) (by omega) (N + 1) (h.mono (by omega))) (by simp)
  | head step _ ih =>
    obtain @⟨r, c, c', hr, acts⟩ := step
    have pos := rep.pos
    have outward : N < r.op.next N := by cases r.op <;> simp only [Op.next] <;> omega
    obtain ⟨k, z, hz, lands⟩ := (r.op.lands_iff pos).2 ⟨rep.condition_iff.2 ⟨c', acts⟩, rfl⟩
    have marked := (h.mark (x := (7 * N, 0)) (by simp)).mark (x := (0, r.op.next N)) (by simp; omega)
    have rest := ih (rep.next acts) (by omega) (marked.mono (by grind))
    refine .loop (.inl (.descend _)) (N - 1) (.move (y := (7 * N, 0)) (.inl (.turn hr)) ?_ (by simp; omega))
    exact .loop (.inl (.loop hr)) k (.move (.inl (.exit hr hz)) rest lands)

/-! ## The lemma -/

/-- **Lemma 5.2.** The machine halts on input `n` if and only if there is a balanced complete path. -/
theorem halts_iff_balanced : M.Halts n ↔ ∃ π, IsPath (Inner M) (initial M) π .Left ∧ Balanced (complete (2 ^ n) π) := by
  refine ⟨fun ⟨c, halts⟩ => ?_, fun ⟨π, path, balanced⟩ => halts_of_balanced path balanced⟩
  have rep := represents_input n
  generalize 2 ^ n = N at rep
  obtain ⟨π, path, erases⟩ := canErase_of_halts (f := single (0, N) 16)
    (reaches_of_haltsWith halts) rep le_rfl fun y => by
    have := rep.pos
    rw [single_apply]
    grind
  exact ⟨π, path, (balanced_complete_iff path).2 erases⟩

/-- **Lemma 5.2, second part.** The walk of a balanced complete path ends at `(0, N)`. -/
theorem displacement_of_balanced (h : IsPath (Inner M) s π t) (balanced : Balanced (complete N π)) :
    displacement (complete N π) = (0, (N : ℤ)) := by
  simp [complete, first, last, ← add_assoc, ((balanced_complete_iff h).1 balanced).1]

end MatrixMortality.TwoByTwo
