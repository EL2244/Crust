import SatTimeSpace.Background.Programs
/-!
# The programs behind the nondeterministic constructions

A program accepts by stopping, and rejects by looping forever. Here are the programs for a test, "and",
"or", a guess and a loop over all indices, with their exact numbers of steps.
-/
namespace SatTimeSpace
open scoped BinaryTree

variable {e e' : Code} {x y : Tree} {P Q : Prop} {t T T' U : ℕ}

/-- A program that never guesses has only one output. -/
theorem Eval.unique (first : Eval e x y t) (det : e.Det) {y' : Tree} {t' : ℕ}
    (second : Eval e x y' t') : y' = y := by
  induction first generalizing y' t' with
  | nil | id | hd | tl => cases second; rfl
  | any => exact False.elim det
  | cons _ _ left right => cases second with | cons a b => rw [left det.1 a, right det.2 b]
  | comp _ _ inner outer => cases second with | comp a b => exact outer det.1 (inner det.2 a ▸ b)
  | case0 nil _ branch => cases second with
    | case0 _ a => exact branch det.1 a
    | case1 pair => exact absurd nil pair
  | case1 pair _ branch => cases second with
    | case0 nil => exact absurd nil pair
    | case1 _ a => exact branch det.2 a
  | loop0 nil => cases second with
    | loop0 => rfl
    | loop1 pair => exact absurd nil pair
  | loop1 pair _ _ round rest => cases second with
    | loop0 nil => exact absurd nil pair
    | loop1 _ a b => exact rest det (round det a ▸ b)

namespace Code

/-- On the input `x` every path has the output `y`, and some path takes at most `T` steps. -/
structure Computes (e : Code) (x y : Tree) (T : ℕ) : Prop where
  path : ∃ t ≤ T, Eval e x y t
  only : ∀ {z t}, Eval e x z t → z = y

/-- On the input `x` the program stops only if `P` holds, and then on some path within `T` steps. -/
structure Accepts (e : Code) (x : Tree) (P : Prop) (T : ℕ) : Prop where
  complete : P → ∃ y t, t ≤ T ∧ Eval e x y t
  sound : ∀ y t, Eval e x y t → P

theorem computes_tl (a b : Tree) : Code.tl.Computes (a △ b) b 1 :=
  ⟨⟨1, le_rfl, .tl _⟩, fun path => by cases path; rfl⟩

theorem Accepts.mono (h : e.Accepts x P T) (more : T ≤ T') : e.Accepts x P T' :=
  ⟨fun holds => let ⟨y, t, fast, path⟩ := h.complete holds; ⟨y, t, fast.trans more, path⟩, h.sound⟩

theorem Accepts.iff (h : e.Accepts x P T) (same : Q ↔ P) : e.Accepts x Q T := propext same ▸ h

/-- Compute an input, and call a subroutine on it. -/
theorem Accepts.after (h : e.Accepts y P T) (first : e'.Computes x y U) :
    (comp e e').Accepts x P (U + T + 1) where
  complete holds := by
    obtain ⟨s, _, before⟩ := first.path
    obtain ⟨z, t, _, path⟩ := h.complete holds
    exact ⟨z, _, by omega, .comp before path⟩
  sound _ _ path := by
    cases path with | comp before rest => exact h.sound _ _ (first.only before ▸ rest)

/-- Run two programs. The second has to be correct only if the first accepts. -/
theorem Accepts.and (left : e.Accepts x P T) (right : P → e'.Accepts x Q T') :
    (cons e e').Accepts x (P ∧ Q) (T + T' + 1) where
  complete holds := by
    obtain ⟨_, s, _, first⟩ := left.complete holds.1
    obtain ⟨_, t, _, second⟩ := (right holds.1).complete holds.2
    exact ⟨_, _, by omega, .cons first second⟩
  sound _ _ path := by
    cases path with | cons first second =>
    exact ⟨left.sound _ _ first, (right (left.sound _ _ first)).sound _ _ second⟩

/-- Loop forever unless the input is `nil`. -/
def stopIfNil : Code := comp (loop .id) (cons .id nil)

theorem accepts_nil (x : Tree) : stopIfNil.Accepts x (x = .nil) 5 where
  complete holds := ⟨_, _, le_rfl, .comp (.cons (.id x) (.nil x)) (.loop0 holds)⟩
  sound _ _ path := by
    have stuck {e x y t} (path : Eval e x y t) (idle : e = loop .id) : x.left = .nil := by
      induction path with cases idle
      | loop0 stop => exact stop
      | loop1 _ round _ _ rest => cases round; exact rest rfl
    cases path with | comp pair looped =>
    cases pair with | cons copy _ =>
    cases copy
    exact stuck looped rfl

/-- Guess which of two programs to run. -/
def either (e e' : Code) : Code := comp (case (comp e tl) (comp e' tl)) (cons any .id)

theorem Accepts.or (left : e.Accepts x P T) (right : e'.Accepts x Q T') :
    (either e e').Accepts x (P ∨ Q) (T + T' + 8) where
  complete := by
    rintro (holds | holds)
    · obtain ⟨z, t, _, path⟩ := left.complete holds
      exact ⟨z, _, by simp only [BinaryTree.numNodes]; omega,
        .comp (.cons (.any _ .nil) (.id _)) (.case0 rfl (.comp (.tl _) path))⟩
    · obtain ⟨z, t, _, path⟩ := right.complete holds
      exact ⟨z, _, by simp only [BinaryTree.numNodes]; omega,
        .comp (.cons (.any _ (.nil △ .nil)) (.id _)) (.case1 nofun (.comp (.tl _) path))⟩
  sound _ _ path := by
    cases path with | comp pair rest =>
    cases pair with | cons _ copy =>
    cases copy
    cases rest with
    | case0 _ branch => exact .inl ((left.after (computes_tl _ _)).sound _ _ branch)
    | case1 _ branch => exact .inr ((right.after (computes_tl _ _)).sound _ _ branch)

/-- Guess a tree, and run a program on the input and the guess. -/
def withGuess (e : Code) : Code := comp e (cons .id any)

theorem Accepts.guess {R : Tree → Prop} {S : ℕ} (each : ∀ y, e.Accepts (x △ y) (R y) T)
    (short : ∀ y, R y → y.numNodes ≤ S) : (withGuess e).Accepts x (∃ y, R y) (S + T + 4) where
  complete := by
    intro ⟨y, holds⟩
    obtain ⟨z, t, _, path⟩ := (each y).complete holds
    exact ⟨z, _, by have := short y holds; omega, .comp (.cons (.id _) (.any _ y)) path⟩
  sound _ _ path := by
    cases path with | comp pair rest =>
    cases pair with | cons copy _ =>
    cases copy
    exact ⟨_, (each _).sound _ _ rest⟩

/-- In each round, run `test`, and go on with the output of `next`. -/
def countdown (test next : Code) : Code := loop (comp tl (cons test next))

theorem Accepts.all {R : ℕ → Prop} {state : ℕ → Tree} (stops : (state 0).left = .nil)
    (continues : ∀ i, (state (i + 1)).left ≠ .nil) (I : ℕ)
    (each : ∀ i < I, e.Accepts (state (i + 1)) (R i) T ∧ e'.Computes (state (i + 1)) (state i) U) :
    (countdown e e').Accepts (state I) (∀ i < I, R i) (I * (T + U + 4) + 1) := by
  induction I with
  | zero => exact ⟨fun _ => ⟨_, 1, by omega, .loop0 stops⟩, fun _ _ _ => nofun⟩
  | succ I ih =>
    have rest := ih fun i hi => each i (by omega)
    obtain ⟨test, next⟩ := each I (by omega)
    refine Accepts.iff ⟨fun holds => ?_, fun _ _ path => ?_⟩ Nat.forall_lt_succ_right
    · obtain ⟨_, s, _, tested⟩ := test.complete holds.2
      obtain ⟨u, _, counted⟩ := next.path
      obtain ⟨z, t, _, looped⟩ := rest.complete holds.1
      exact ⟨z, _, by rw [Nat.succ_mul]; omega,
        .loop1 (continues I) (.comp (.cons tested counted) (.tl _)) looped⟩
    · cases path with
      | loop0 stop => exact absurd stop (continues I)
      | loop1 _ round looped =>
        cases round with | comp pair second =>
        cases pair with | cons tested counted =>
        cases second
        obtain rfl := next.only counted
        exact ⟨rest.sound _ _ looped, test.sound _ _ tested⟩

end Code
end SatTimeSpace
