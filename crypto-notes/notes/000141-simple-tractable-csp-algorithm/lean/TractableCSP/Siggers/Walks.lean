import TractableCSP.TaylorAlgebras.Absorption
import TractableCSP.Iteration

/-! # Walks in a directed graph -/

namespace TractableCSP
open Function
variable {ℓ m n : ℕ} {A B X : Type} {E : A → A → Prop} {a b c : A}

/-- There is a walk with n edges from a to b. -/
def Walk (E : A → A → Prop) : ℕ → A → A → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, Walk E n a c ∧ E c b

/-- Some vertex lies on two closed walks whose lengths differ by one. -/
def Aperiodic (E : A → A → Prop) : Prop := ∃ a n, Walk E n a a ∧ Walk E (n + 1) a a

/-- The edges that end in C. A closed walk along them stays in C. -/
def EdgesInto (E : A → A → Prop) (C : Set A) (a b : A) : Prop := E a b ∧ b ∈ C

@[simp] theorem walk_one : Walk E 1 a b ↔ E a b := by simp [Walk]

theorem walk_add : Walk E (m + n) a c ↔ ∃ b, Walk E m a b ∧ Walk E n b c := by
  induction n generalizing c with
  | zero => simp [Walk]
  | succ n ih => simp only [← add_assoc, Walk, ih]; grind only

theorem Walk.append (first : Walk E m a b) (second : Walk E n b c) : Walk E (m + n) a c := walk_add.2 ⟨b, first, second⟩

theorem exists_first_edge (walk : Walk E (m + 1) a b) : ∃ c, E a c ∧ Walk E m c b := by
  rw [add_comm, walk_add] at walk
  exact walk.imp fun _ => And.imp_left walk_one.1

theorem Walk.repeat (cycle : Walk E n a a) : ∀ k, Walk E (n * k) a a
  | 0 => rfl
  | k + 1 => (cycle.repeat k).append cycle

/-- Closed walks of the lengths n and n + 1 give closed walks of all lengths from n² on. -/
theorem Walk.of_large (short : Walk E n a a) (long : Walk E (n + 1) a a) (large : n * n ≤ m) : Walk E m a a := by
  obtain ⟨i, j, rfl⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le n (n + 1) m (by simp)
    ((Nat.mul_le_mul_right n n.pred_le).trans large)
  rw [mul_comm i, mul_comm j]
  exact (short.repeat i).append (long.repeat j)

theorem Walk.map {E' : B → B → Prop} (walk : Walk E n a b) (f : A → B) (edges : ∀ a b, E a b → E' (f a) (f b)) :
    Walk E' n (f a) (f b) := by
  induction n generalizing b with
  | zero => exact congrArg f walk
  | succ n ih => exact let ⟨c, start, edge⟩ := walk; ⟨f c, ih start, edges c b edge⟩

/-- Walks of the same length can be taken side by side. -/
theorem Walk.pi {E : X → A → A → Prop} {x y : X → A} (walks : ∀ i, Walk (E i) n (x i) (y i)) :
    Walk (fun x y => ∀ i, E i (x i) (y i)) n x y := by
  induction n generalizing y with
  | zero => exact funext walks
  | succ n ih =>
    choose z start edge using walks
    exact ⟨z, ih start, edge⟩

theorem Closed₂.walk [Alg ℓ A] (closed : Closed₂ E) (n : ℕ) : Closed₂ (Walk E n) :=
  fun _ _ walks => (Walk.pi walks).map w closed

/-- A walk stays in C if C contains every vertex that such a walk can visit after its start. -/
theorem Walk.into {C : Set A} (walk : Walk E n a b)
    (visits : ∀ i j c, i + j = n → 0 < i → Walk E i a c → Walk E j c b → c ∈ C) : Walk (EdgesInto E C) n a b := by
  induction n generalizing b with
  | zero => exact walk
  | succ n ih =>
    have ⟨c, start, edge⟩ := walk
    exact ⟨c, ih start fun i j v sum positive first second => visits i (j + 1) v (by omega) positive first ⟨c, second, edge⟩,
      edge, visits (n + 1) 0 b rfl n.succ_pos walk rfl⟩

/-- Closed walks that stay in C are walks of the graph induced on C. -/
theorem Aperiodic.induced {C : Set A} : Aperiodic (EdgesInto E C) → Aperiodic fun a b : {a // a ∈ C} => E a b := by
  intro ⟨a, n, short, long⟩
  have ⟨_, _, _, mem⟩ := long
  have lift (n b) (walk : Walk (EdgesInto E C) n a b) : ∃ hb, Walk (fun a b : {a // a ∈ C} => E a b) n ⟨a, mem⟩ ⟨b, hb⟩ := by
    induction n generalizing b with
    | zero => exact ⟨walk ▸ mem, Subtype.ext walk⟩
    | succ n ih => exact let ⟨c, start, edge, hb⟩ := walk; ⟨hb, _, (ih c start).2, edge⟩
  exact ⟨⟨a, mem⟩, n, (lift _ a short).2, (lift _ a long).2⟩

/-! ## Following one edge out of each vertex -/

theorem walk_iterate {next : A → A} (edges : ∀ i, E (next^[i] a) (next (next^[i] a))) (n : ℕ) : Walk E n a (next^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ⟨_, ih, edges n⟩

/-- In a finite graph this leads into a cycle, around which one can walk for as long as one likes. -/
theorem exists_periodic [Finite A] [Nonempty A] (next : A → A) (m : ℕ) : ∃ b k, next^[k + m] b = b := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨k, length⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_left m (Nat.card A).factorial_pos)
  exact ⟨_, k, by rw [← length, iterate_mul, iterate_fixed (iterate_factorial_idem le_rfl next a)]⟩

end TractableCSP
