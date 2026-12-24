import MatrixMortality.Machines
import MatrixMortality.Background.Paths

/-!
# The graph of moves (Section 5.1, Tables 1 and 2)

Each edge tells a walker in ℤ² to take a step and leave a mark. In phase 0 the walker bounces between the axes and runs
the machine. In phases 1 and 2 it sweeps down and to the right and may erase marks, and in phase 3 it returns.
-/

namespace MatrixMortality

open Complexity

/-! ## Walks -/

/-- A point of the plane, or a step. -/
abbrev Point : Type := ℤ × ℤ

/-- A move takes its step and then leaves its mark at the point reached. -/
structure Move where
  step : Point
  mark : ℤ

section Walks
variable {V : Type} {x : Point} {e : Edge V Move} {π π' : List (Edge V Move)}

/-- The sum of the steps of a path. -/
def displacement (π : List (Edge V Move)) : Point := (π.map (·.label.step)).sum

/-- The total mark that a path leaves at each point, when its walk starts at `x`. For `x = 0` this is `f_π`. -/
@[simp] noncomputable def marks : Point → List (Edge V Move) → Point →₀ ℤ
  | _, [] => 0
  | x, e :: π => .single (x + e.label.step) e.label.mark + marks (x + e.label.step) π

/-- A path is balanced if it erases all its marks. -/
def Balanced (π : List (Edge V Move)) : Prop := marks 0 π = 0

@[simp] theorem displacement_nil : displacement ([] : List (Edge V Move)) = 0 := rfl

@[simp] theorem displacement_cons : displacement (e :: π) = e.label.step + displacement π := rfl

@[simp] theorem displacement_append : displacement (π ++ π') = displacement π + displacement π' := by
  simp [displacement]

@[simp] theorem marks_append : marks x (π ++ π') = marks x π + marks (x + displacement π) π' := by
  induction π generalizing x with
  | nil => simp
  | cons e π ih => simp [ih, add_assoc]

end Walks

/-! ## Table 2: the steps of each operation -/

/-- The step that is repeated on the way back to the vertical axis. -/
def Op.loopStep : Op → Point
  | inc₁ => (-1, 2) | inc₂ => (-1, 3) | dec₁ => (-2, 5) | dec₂ => (-3, 5) | zero₁ => (-2, 10) | zero₂ => (-3, 15)

/-- The steps with which that way may end. -/
def Op.exitSteps : Op → List Point
  | inc₁ => [(-1, 2)] | inc₂ => [(-1, 3)] | dec₁ => [(-2, 5)] | dec₂ => [(-3, 5)]
  | zero₁ => [(-1, 5)] | zero₂ => [(-1, 5), (-2, 10)]

/-- The height `N'` at which it ends. -/
def Op.next : Op → ℕ → ℕ
  | inc₁, N => 14 * N | inc₂, N => 21 * N | dec₁, N => 35 * N / 2 | dec₂, N => 35 * N / 3
  | zero₁, N | zero₂, N => 35 * N

/-- The steps of an operation lead from `(7N, 0)` to the vertical axis if and only if its condition holds, and then they
lead to `(0, N')`. -/
theorem Op.lands_iff (op : Op) {N : ℕ} (pos : 0 < N) {y : ℤ} :
    (∃ k : ℕ, ∃ z ∈ op.exitSteps, ((7 * N, 0) : Point) + k • op.loopStep + z = (0, y)) ↔
      op.Condition N ∧ y = op.next N := by
  constructor
  · rintro ⟨k, h⟩
    cases op <;> simp [exitSteps, loopStep, Condition, next, -Prod.exists] at h ⊢ <;> omega
  · rintro ⟨h, rfl⟩
    use (7 * N - 1) / op.loopStep.1.natAbs
    cases op <;> simp [exitSteps, loopStep, Condition, next, -Prod.exists] at h ⊢ <;> lia

/-! ## Table 1: the edges -/

namespace TwoByTwo

/-- At `X q` the walker is heading for the horizontal axis, and at `Y r` it is on its way back to the vertical one.
If `r` is not one of the machine's rules, the vertex `Y r` is isolated. -/
inductive Vertex (M : CounterMachine 2)
  | X (q : State M) | Y (r : Rule M) | Down | Right | Left
deriving Fintype

variable {M : CounterMachine 2} {e : Edge (Vertex M) Move} {N : ℕ}

/-- The phase of a vertex. -/
@[simp] def Vertex.phase : Vertex M → ℕ
  | X _ | Y _ => 0 | Down => 1 | Right => 2 | Left => 3

theorem Vertex.phase_le (s : Vertex M) : s.phase ≤ 3 := by cases s <;> simp

variable (M)

/-- The edges of phase 0, each written `⟨source, ⟨step, mark⟩, target⟩`. -/
inductive Bouncing : Set (Edge (Vertex M) Move)
  | descend (q : Fin M.states) : Bouncing ⟨.X (some q), ⟨(7, -1), 0⟩, .X (some q)⟩
  | turn {r} : r ∈ rules M → Bouncing ⟨.X (some r.src), ⟨(7, -1), 16⟩, .Y r⟩
  | loop {r} : r ∈ rules M → Bouncing ⟨.Y r, ⟨r.op.loopStep, 0⟩, .Y r⟩
  | exit {r z} : r ∈ rules M → z ∈ r.op.exitSteps → Bouncing ⟨.Y r, ⟨z, 16⟩, .X r.dst⟩

/-- The three switches, and the edges of phases 1, 2 and 3. -/
inductive Sweeping : Set (Edge (Vertex M) Move)
  | toDown : Sweeping ⟨.X none, ⟨(0, 1), 0⟩, .Down⟩
  | down {c} : c = 0 ∨ c = -16 → Sweeping ⟨.Down, ⟨(0, -1), c⟩, .Down⟩
  | toRight : Sweeping ⟨.Down, ⟨(0, 0), 0⟩, .Right⟩
  | right {c} : c = 0 ∨ c = -16 → Sweeping ⟨.Right, ⟨(1, 0), c⟩, .Right⟩
  | toLeft : Sweeping ⟨.Right, ⟨(0, 0), 0⟩, .Left⟩
  | left : Sweeping ⟨.Left, ⟨(-1, 0), 0⟩, .Left⟩

/-- The inner edges, which do not depend on the input. -/
def Inner : Set (Edge (Vertex M) Move) := Bouncing M ∪ Sweeping M

/-- The vertex of the initial state. -/
abbrev initial : Vertex M := .X (some M.start)

/-- The first edge, which loads `N = 2^n`. -/
def first (N : ℕ) : Edge (Vertex M) Move := ⟨initial M, ⟨(0, N), 17⟩, initial M⟩

/-- The last edge, which has to land on the first mark. -/
def last (N : ℕ) : Edge (Vertex M) Move := ⟨.Left, ⟨(-7 * N, N), -1⟩, .Left⟩

variable {M}

/-- A sequence of edges with `first` put before it and `last` after it. -/
def complete (N : ℕ) (l : List (Edge (Vertex M) Move)) : List (Edge (Vertex M) Move) := first M N :: (l ++ [last M N])

theorem sixteen_dvd_mark (h : e ∈ Inner M) : 16 ∣ e.label.mark := by
  rcases h with h | h <;> cases h <;> simp <;> omega

/-! ## Each phase is monotone in four directions -/

/-- The four linear forms `h_j(z) = z₁ + j z₂`. The indices `1, …, 4` of the paper are `0, …, 3` here. -/
def height (j : Fin 4) : Point →+ ℤ := .mk' (fun z => z.1 + (j.val + 1) * z.2) fun z z' => by simp; ring

theorem height_apply (j : Fin 4) (z : Point) : height j z = z.1 + (j.val + 1) * z.2 := rfl

/-- The step `z` goes the way of phase `i`: it increases all four forms if `i` is even, and decreases them if `i` is
odd. -/
def Onward (i : ℕ) (z : Point) : Prop := ∀ j, if i % 2 = 0 then 0 < height j z else height j z < 0

theorem Onward.add {i : ℕ} {z z' : Point} (h : Onward i z) (h' : Onward i z') : Onward i (z + z') := fun j => by
  have := h j
  have := h' j
  rw [map_add]
  grind

theorem Onward.height_ne_zero {i : ℕ} {z : Point} (h : Onward i z) (j : Fin 4) : height j z ≠ 0 := by
  have := h j
  grind

variable (M) in
/-- The edges with a small mark that either switch to the next phase or satisfy (5.1). Sections 5.3 and 5.4 need to know
nothing else about the steps. -/
def Steady : Set (Edge (Vertex M) Move) :=
  {e | |e.label.mark| ≤ 17 ∧
    (e.dst.phase = e.src.phase + 1 ∨ e.dst.phase = e.src.phase ∧ Onward e.src.phase e.label.step)}

theorem inner_subset_steady : Inner M ⊆ Steady M := by
  have table (op : Op) : ∀ z ∈ op.loopStep :: op.exitSteps, Onward 0 z := by
    unfold Onward
    cases op <;> decide
  rintro e (h | h) <;> cases h
  case loop r _ => exact ⟨by simp, .inr ⟨rfl, table r.op _ (.head _)⟩⟩
  case exit r z _ hz => exact ⟨by simp, .inr ⟨rfl, table r.op _ (.tail _ hz)⟩⟩
  all_goals simp [Steady, Onward, height_apply, abs_le] <;> grind

theorem steady_of_mem_complete (pos : 0 < N) {l : List (Edge (Vertex M) Move)} (inner : ∀ e ∈ l, e ∈ Inner M) :
    ∀ e ∈ complete N l, e ∈ Steady M := by
  have first : first M N ∈ Steady M := ⟨by simp [first], .inr ⟨rfl, fun j => by
    fin_cases j <;> simp [TwoByTwo.first, height_apply] <;> omega⟩⟩
  have last : last M N ∈ Steady M := ⟨by simp [last], .inr ⟨rfl, fun j => by
    fin_cases j <;> simp [TwoByTwo.last, height_apply] <;> omega⟩⟩
  simp only [complete, List.forall_mem_cons, List.forall_mem_append]
  exact ⟨first, fun e he => inner_subset_steady (inner e he), last, by simp⟩

theorem isPath_complete (pos : 0 < N) {π : List (Edge (Vertex M) Move)} (h : IsPath (Inner M) (initial M) π .Left) :
    IsPath (Steady M) (initial M) (complete N π) .Left :=
  have path : IsPath Set.univ (initial M) (complete N π) .Left :=
    .cons (e := first M N) trivial ((h.mono (Set.subset_univ _)).append (.cons (e := last M N) trivial .nil))
  path.of_mem (steady_of_mem_complete pos h.mem)

/-! ## There are at most `4r + 8` inner edges -/

theorem exists_list_inner :
    ∃ l : List (Edge (Vertex M) Move), l.length = 4 * (rules M).length + 8 ∧ ∀ e ∈ Inner M, e ∈ l := by
  -- Each rule is charged four edges. Unless it has two exits, it pays for the loop at its source.
  let charged (r : Rule M) : List (Edge (Vertex M) Move) :=
    ⟨.X (some r.src), ⟨(7, -1), 16⟩, .Y r⟩ :: ⟨.Y r, ⟨r.op.loopStep, 0⟩, .Y r⟩ ::
      (r.op.exitSteps.map (fun z => ⟨.Y r, ⟨z, 16⟩, .X r.dst⟩) ++
        if r.op = .zero₂ then [] else [⟨.X (some r.src), ⟨(7, -1), 0⟩, .X (some r.src)⟩])
  have four (r) : (charged r).length = 4 := by
    simp only [charged]
    cases r.op <;> rfl
  refine ⟨(rules M).flatMap charged ++
    [⟨.X none, ⟨(0, 1), 0⟩, .Down⟩, ⟨.Down, ⟨(0, -1), 0⟩, .Down⟩, ⟨.Down, ⟨(0, -1), -16⟩, .Down⟩,
      ⟨.Down, ⟨(0, 0), 0⟩, .Right⟩, ⟨.Right, ⟨(1, 0), 0⟩, .Right⟩, ⟨.Right, ⟨(1, 0), -16⟩, .Right⟩,
      ⟨.Right, ⟨(0, 0), 0⟩, .Left⟩, ⟨.Left, ⟨(-1, 0), 0⟩, .Left⟩], by simp [four, mul_comm], ?_⟩
  rintro e (h | h)
  · refine List.mem_append_left _ (List.mem_flatMap.2 ?_)
    cases h with
    | descend q =>
      obtain ⟨r, hr, ne⟩ : ∃ r ∈ rulesAt M q, r.op ≠ .zero₂ := by unfold rulesAt; split <;> simp
      obtain rfl := src_of_mem_rulesAt hr
      exact ⟨r, mem_rules.2 hr, by simp [charged, ne]⟩
    | turn hr => exact ⟨_, hr, .head _⟩
    | loop hr => exact ⟨_, hr, .tail _ (.head _)⟩
    | exit hr hz => exact ⟨_, hr, .tail _ (.tail _ (List.mem_append_left _ (List.mem_map.2 ⟨_, hz, rfl⟩)))⟩
  · refine List.mem_append_right _ ?_
    cases h <;> simp [*]

theorem finite_inner (M : CounterMachine 2) : (Inner M).Finite :=
  let ⟨l, _, mem⟩ := exists_list_inner (M := M)
  l.finite_toSet.subset mem

end TwoByTwo

end MatrixMortality
