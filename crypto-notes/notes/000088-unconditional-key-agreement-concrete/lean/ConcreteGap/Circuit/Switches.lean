import ConcreteGap.Circuit.Routing

/-!
# The tree of switches

Each party runs its switches twice. Before the pass, positions travel from the classes to the rows. After the pass, symbols
travel from the rows to the classes, and each takes along the settings that it meets.

A *sheet* gives a string for each run of columns and each tile. A list of decisions has the last one first.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

/-- A string for each run of columns and each tile. -/
abbrev Sheet : Type := ℕ → ℕ → ℕ → F2

section Meaning
variable (forks : Finset (List F2)) (setting : List F2 → ℕ → ℕ → F2)

/-- The classes that begin with the decisions `y`, if at most `d` more follow. -/
def leaves : (d : ℕ) → (y : List F2) → List (List F2)
  | 0, y => [y]
  | d + 1, y => if y ∈ forks then leaves d (0 :: y) ++ leaves d (1 :: y) else [y]

/-- A total over the forks and the classes that begin with `y`. -/
def treeSum (fork leaf : List F2 → ℕ) : (d : ℕ) → (y : List F2) → ℕ
  | 0, y => leaf y
  | d + 1, y => if y ∈ forks then treeSum fork leaf d (0 :: y) + treeSum fork leaf d (1 :: y) + fork y else leaf y

/-- The positions on their way from the classes to the rows. -/
def gathered (leaf : List F2 → Sheet) : (d : ℕ) → (y : List F2) → Sheet
  | 0, y => leaf y
  | d + 1, y => if y ∈ forks then fun β x => gathered leaf d ((setting y (β / 2) x + (β % 2 : ℕ)) :: y) (β / 2) x else leaf y

/-- The symbols of `lam` bits on their way from the rows to the classes, followed by the settings so far. -/
def dealt (lam : ℕ) (rows : Sheet) : (y : List F2) → Sheet
  | [] => rows
  | b :: y => fun β x i =>
    if i < lam + y.length then dealt lam rows y (2 * β + (setting y β x + b).val) x i else setting y β x

/-- The run that lies `n` switches below the run `β`. -/
def below (x : ℕ) : (y : List F2) → (β n : ℕ) → ℕ
  | b :: y, β, n + 1 => below x y (2 * β + (setting y β x + b).val) n
  | _, β, _ => β

variable {forks setting} {lam x : ℕ} {rows : Sheet}

/-- A place receives the symbol of the row at the end of its route. -/
theorem dealt_symbol (y : List F2) (β : ℕ) {i : ℕ} (hi : i < lam) :
    dealt setting lam rows y β x i = rows (below setting x y β y.length) x i := by
  induction y generalizing β with
  | nil => rfl
  | cons b y ih => exact (ite_eq_left (by omega)).trans (ih _)

/-- It also receives the settings on that route. -/
theorem dealt_setting (y : List F2) (β : ℕ) {n : ℕ} (hn : n < y.length) :
    dealt setting lam rows y β x (lam + (y.length - (n + 1))) = setting (y.drop (n + 1)) (below setting x y β n) x := by
  induction y generalizing β n with
  | nil => cases hn
  | cons b y ih =>
    rw [List.length_cons] at hn ⊢
    cases n with
    | zero => exact ite_eq_right (by omega)
    | succ n => rw [Nat.add_sub_add_right]; exact (ite_eq_left (by omega)).trans (ih _ (by omega))

/-- The row that is dealt to a place is the one that received the position of that place. -/
theorem gathered_below {leaf : List F2 → Sheet} {d : ℕ} {y z : List F2} (hz : z ∈ leaves forks d y)
    (so_far : ∀ β, rows (below setting x y β y.length) x = gathered forks setting leaf d y β x) (β : ℕ) :
    rows (below setting x z β z.length) x = leaf z β x := by
  induction d generalizing y with
  | zero => rw [List.mem_singleton.1 hz]; exact so_far β
  | succ d ih =>
    by_cases fork : y ∈ forks <;> simp only [leaves, gathered, fork, ite_true, ite_false] at hz so_far
    swap; rw [List.mem_singleton.1 hz]; exact so_far β
    obtain ⟨b, hz⟩ : ∃ b, z ∈ leaves forks d (b :: y) := (List.mem_append.1 hz).elim (⟨0, ·⟩) (⟨1, ·⟩)
    refine ih hz fun β => (so_far _).trans ?_
    have := (setting y β x + b).val_lt
    rw [show (2 * β + (setting y β x + b).val) / 2 = β by omega, Nat.mul_add_mod,
      (by decide : ∀ s b : F2, s + ((s + b).val % 2 : ℕ) = b)]

end Meaning

variable {forks : Finset (List F2)} {R T : α → ℕ} {setting : α → List F2 → ℕ → ℕ → F2} (hR : PTime e R) (hT : PTime e T)
  (even : ∀ a, ∀ y ∈ forks, R a / 2 ^ y.length = 2 * (R a / 2 ^ (y.length + 1)))
  (settings : ∀ y ∈ forks, Mat e Γ free (fun a => R a / 2 ^ (y.length + 1)) T fun a => setting a y)
include hR hT even settings

/-- Positions of `m` bits travel to the rows, in `R` columns and `T` tiles. -/
theorem Cube.gathered {m : α → ℕ} (hm : PTime e m) {leaf : α → List F2 → Sheet} {s : α → List F2 → ℕ} (d : ℕ) (y : List F2)
    (classes : ∀ z ∈ leaves forks d y, Cube e Γ (s · z) (fun a => R a / 2 ^ z.length) T m (leaf · z)) :
    Cube e Γ (fun a => treeSum forks (fun y => R a / 2 ^ (y.length + 1) * (T a * (4 * m a))) (s a) d y)
      (fun a => R a / 2 ^ y.length) T m fun a => gathered forks (setting a) (leaf a) d y := by
  induction d generalizing y with
  | zero => exact classes y (.head _)
  | succ d ih =>
    by_cases fork : y ∈ forks <;> simp only [leaves, Circuit.gathered, treeSum, fork, ite_true, ite_false] at classes ⊢
    swap; exact classes y (.head _)
    refine Makes.reindex (let_bits left := ih (0 :: y) (List.forall_mem_append.1 classes).1;
      let_bits right := (ih (1 :: y) (List.forall_mem_append.1 classes).2).within;
      Makes.each (fun a => R a / 2 ^ (y.length + 1)) (Makes.each (fun p => T p.1)
        (Mat.swap (n := fun p => m p.1.1) ((settings y fork).get fun p => (p.1.2, p.2))
          (Makes.mono (Mat.entries (fun _ => 2) (fun p => m p.1.1) (Bit.ite (fun p => p.1.2 = 0)
            (left.get fun p => (p.1.1.1.2, p.1.1.2, p.2)) (right.get fun p => (p.1.1.1.2, p.1.1.2, p.2)))) (by count)))
        (by ptime)) (by ptime))
      (fun _ k => (k.1 / 2, k.2.1, k.1 % 2, k.2.2)) (by ptime) (by count) fun a _ k hk =>
        ⟨by have := even a y fork; dsimp only; omega, ?_⟩
    dsimp only
    rcases F2.eq_zero_or_one (setting a y (k.1 / 2) k.2.1 + (k.1 % 2 : ℕ)) with h | h <;> rw [h] <;> rfl

/-- Symbols travel to all classes that begin with `y`. -/
theorem Makes.dealt {lam : α → ℕ} (hlam : PTime e lam) {rows : α → Sheet} (d : ℕ) (y : List F2)
    (here : Cube e Γ free (fun a => R a / 2 ^ y.length) T (fun a => lam a + y.length)
      fun a => dealt (setting a) (lam a) (rows a) y) :
    Makes e Γ (fun a => treeSum forks (fun y => R a / 2 ^ (y.length + 1) * (T a * (4 * (lam a + y.length)))) (fun _ => 0) d y)
      (fun a (k : List F2 × ℕ × ℕ × ℕ) =>
        k.1 ∈ leaves forks d y ∧ k.2.1 < R a / 2 ^ k.1.length ∧ k.2.2.1 < T a ∧ k.2.2.2 < lam a + k.1.length)
      fun a k => dealt (setting a) (lam a) (rows a) k.1 k.2.1 k.2.2.1 k.2.2.2 := by
  induction d generalizing ι y with
  | zero =>
    exact Makes.reindex here (fun _ k => k.2) (by ptime) (fun _ _ => le_rfl) fun a _ k hk => by
      obtain rfl := List.mem_singleton.1 hk.1; exact ⟨hk.2, rfl⟩
  | succ d ih =>
    by_cases fork : y ∈ forks <;> simp only [leaves, treeSum, fork, ite_true, ite_false]
    swap
    · exact Makes.reindex here (fun _ k => k.2) (by ptime) (fun _ _ => le_rfl) fun a _ k hk => by
        obtain rfl := List.mem_singleton.1 hk.1; exact ⟨hk.2, rfl⟩
    have swapped := Makes.each (e := e) (Γ := Γ) (fun a => R a / 2 ^ (y.length + 1)) (Makes.each (fun p => T p.1)
      (Mat.swap ((settings y fork).get fun p => (p.1.2, p.2))
        (here.block (fun _ => 2) (fun p => lam p.1.1 + y.length) (fun p u i => (2 * p.1.2 + u, p.2, i))
          fun p live u hu i hi => ⟨by have := even p.1.1 y fork; have := live.1.2; dsimp only at *; omega, live.2, hi⟩))
      (by ptime)) (by ptime)
    refine .as (let_bits swapped := swapped;
      have side (b : F2) := ih (fun y hy => (settings y hy).within) (b :: y) (.as
        (Cube.of (fun a => R a / 2 ^ (y.length + 1)) T (fun a => lam a + (y.length + 1))
          (Mat.entries (fun p => T p.1) (fun p => lam p.1 + (y.length + 1)) (Bit.ite (fun p => p.2 < lam p.1.1.1 + y.length)
            (swapped.get (fun p => (p.1.1.2, p.1.2, b.val, p.2)) fun p live => ⟨live.1.1.1.2, live.1.1.2, b.val_lt, live.2⟩)
            ((settings y fork).get fun p => (p.1.1.2, p.1.2))))) (fun a _ k _ => by simp [Circuit.dealt]))
        (Γ := swapped.scope)
      Makes.union (side 0) (side 1) (by ptime [PTime.div_pow])) (by simp) (by count) fun a _ k hk =>
        (List.mem_append.1 hk.1).imp (⟨·, hk.2⟩) (⟨·, hk.2⟩)

end ConcreteGap.Circuit
