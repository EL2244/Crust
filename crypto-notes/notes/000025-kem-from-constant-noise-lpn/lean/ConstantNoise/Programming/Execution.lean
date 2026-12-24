import ConstantNoise.Definitions.Machine
import ConstantNoise.Background.Strings

/-!
# Reasoning about a stretch of a run

`Leads` says that a solver gets from one point of its text to another, within a given time and memory on every path,
and that it samples a given law on the way. The sampling may be inexact, by 2^-280 for each unit of time. This allows
coins of any bias and uniform choices from sets of any size, and a whole solver loses less than 2^-30 by it.
-/

noncomputable section
namespace ConstantNoise

/-- The samples that a solver may draw. A solver for SD gets samples of no bits. -/
structure Source where
  width : ℕ
  law : Law Tape

def Source.oracles (src : Source) (_ : Unit) : Oracle Unit := ⟨fun _ => (), src.width, max 1 src.width⟩

abbrev Code : Type := List (Instruction Unit)

/-- The law of what an instruction receives from outside. -/
def Instruction.outside (src : Source) : Instruction Unit → Law Tape
  | .draw l _ => (unif (Str l)).map tape
  | .query _ => src.law
  | _ => .pure 0

/-- `Gets src P safe goal stack m T v`: every path from this configuration passes through safe ones to a goal, within
the time `T`. A goal sees the time that is left and has a value, and the mean value is at least `v`. -/
inductive Gets (src : Source) (P : Code) (safe : List ℕ → Memory → Prop) (goal : List ℕ → Memory → ℕ → ℝ → Prop) :
    List ℕ → Memory → ℕ → ℝ → Prop
  | done {stack m T v} : goal stack m T v → Gets src P safe goal stack m T v
  | step {line stack m T v} {i : Instruction Unit} (value : Tape → ℝ) : safe (line :: stack) m → P[line]? = some i →
      i.cost src.oracles ≤ T → v ≤ (i.outside src).ex value →
      (∀ x, Gets src P safe goal (i.nextLines m line ++ stack) (i.effect src.oracles m x) (T - i.cost src.oracles)
        (value x)) → Gets src P safe goal (line :: stack) m T v

variable {src : Source} {P : Code} {safe safe' : List ℕ → Memory → Prop} {goal goal' : List ℕ → Memory → ℕ → ℝ → Prop}
  {a b c : List ℕ} {m m₀ m₁ : Memory} {T t t' room room' : ℕ} {v : ℝ} {W W' : Set Position}

/-- Go on from the goal, with more time and at some loss of value. -/
theorem Gets.trans (h : Gets src P safe goal a m T v) (more : ℕ) (loss : ℝ) (weaken : ∀ a m, safe a m → safe' a m)
    (next : ∀ a m T v, goal a m T v → Gets src P safe' goal' a m (T + more) (v - loss)) :
    Gets src P safe' goal' a m (T + more) (v - loss) := by
  induction h with
  | done h => exact next _ _ _ _ h
  | step value ok line fits le _ ih =>
    refine .step (fun x => value x - loss) (weaken _ _ ok) line (by omega) ?_ fun x => ?_
    · rw [Law.ex_sub, Law.ex_const]; linarith
    · rw [Nat.sub_add_comm fits]; exact ih x

/-- Outside `W`, the stack and the positions that were blank in `m₀` and are now written number at most `room`. -/
def Grown (m₀ : Memory) (W : Set Position) (room : ℕ) (stack : List ℕ) (m : Memory) : Prop :=
  ∃ new : Finset Position, new.card + stack.length ≤ room ∧ ∀ p, p ∉ W → p ∉ new → m₀ p = none → m p = none

theorem Memory.write_touches (m : Memory) (p : Position) (l : ℕ) (x : Tape) :
    ∃ touched : Finset Position, touched.card ≤ l ∧ ∀ q ∉ touched, m.write p l x q = m q := by
  classical
  refine ⟨(Finset.range l).image fun i => ⟨p.space, p.address, p.offset + i⟩,
    Finset.card_image_le.trans (Finset.card_range l).le, fun ⟨space, address, offset⟩ hq => ite_eq_right ?_⟩
  rintro ⟨rfl, rfl, lo, hi⟩
  dsimp only at lo hi
  exact hq (Finset.mem_image.2 ⟨offset - p.offset, Finset.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' lo]⟩)

/-- An instruction takes no more memory than it costs. -/
theorem Grown.step {line : ℕ} (h : Grown m₀ W room (line :: a) m) (i : Instruction Unit) (x : Tape) :
    Grown m₀ W (room + i.cost src.oracles) (i.nextLines m line ++ a) (i.effect src.oracles m x) := by
  classical
  obtain ⟨new, small, blank⟩ := h
  rw [List.length_cons] at small
  have write (p l x cost) (le : l ≤ cost) : Grown m₀ W (room + cost) ((line + 1) :: a) (m.write p l x) := by
    obtain ⟨touched, few, same⟩ := m.write_touches p l x
    refine ⟨new ∪ touched, ?_, fun q hW hq h₀ => ?_⟩
    · have := Finset.card_union_le new touched
      rw [List.length_cons]; omega
    · rw [Finset.mem_union, not_or] at hq
      rw [same q hq.2, blank q hW hq.1 h₀]
  cases i with
  | compute f l target a b => simp only [Instruction.cost, Instruction.effect]; exact write _ _ _ _ (by omega)
  | draw l target => simp only [Instruction.cost, Instruction.effect]; exact write _ _ _ _ (by omega)
  | query => exact write _ _ _ _ (Nat.le_max_right _ _)
  | release space =>
    exact ⟨new, by simp [Instruction.nextLines]; omega, fun q hW hq h₀ => by simp [Instruction.effect, blank q hW hq h₀]⟩
  | _ => exact ⟨new, by simp [Instruction.nextLines, Instruction.cost]; omega, blank⟩

theorem Gets.memory_le_time (h : Gets src P safe goal a m T v) (now : Grown m₀ W room a m) (le : room + T ≤ room') :
    Gets src P (Grown m₀ W room') goal a m T v := by
  induction h generalizing room with
  | done h => exact .done h
  | step value _ line fits mean _ ih =>
    exact .step value (now.imp fun _ h => ⟨by omega, h.2⟩) line fits mean fun x => ih x (now.step _ x) (by omega)

/-- The error of sampling that is allowed for each unit of time. -/
@[irreducible] def slack : ℝ := (1 / 2 ^ 140) ^ 2

theorem slack_pos : 0 < slack := by unfold slack; positivity

variable {X Y : Type} {μ : Law X} {post post' : X → Memory → Prop}

/-- From the stack `a` and the memory `m`, the program gets to the stack `b`. It has then drawn an `x` from `μ`, its
memory satisfies `post x`, and nothing has changed outside `W`. -/
def Leads (src : Source) (P : Code) (W : Set Position) (room time : ℕ) (a b : List ℕ) (m : Memory) (μ : Law X)
    (post : X → Memory → Prop) : Prop :=
  ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
    Gets src P (Grown m W room) (fun s m' _ v => s = b ∧ (∀ p ∉ W, m' p = m p) ∧ ∃ x ∈ μ.support, post x m' ∧ v ≤ ψ x)
      a m time (μ.ex ψ - time * slack)

/-- If the goal ignores the time and accepts smaller values, then so does `Gets`. -/
theorem Gets.relax {T' : ℕ} {v' : ℝ} (h : Gets src P safe goal a m T v) (time : T ≤ T') (value : v' ≤ v)
    (weaken : ∀ a m, safe a m → safe' a m) (next : ∀ a m T v T' v', v' ≤ v → goal a m T v → goal' a m T' v') :
    Gets src P safe' goal' a m T' v' := by
  have := h.trans (goal' := goal') (T' - T) (v - v') weaken fun a m T u g => .done (next _ _ _ _ _ _ (by linarith) g)
  rwa [Nat.add_sub_cancel' time, sub_sub_cancel] at this

namespace Leads

theorem pure {x : X} (h : post x m) : Leads src P W room t a a m (.pure x) post := fun ψ _ _ =>
  .done ⟨rfl, fun _ _ => rfl, x, by simp [Law.support_pure], h,
    sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) slack_pos.le)⟩

theorem mono (h : Leads src P W room t a b m μ post) (hW : W ⊆ W') (hroom : room ≤ room') (ht : t ≤ t')
    (hpost : ∀ x ∈ μ.support, ∀ m', (∀ p ∉ W, m' p = m p) → post x m' → post' x m') :
    Leads src P W' room' t' a b m μ post' := fun ψ lo hi =>
  (h ψ lo hi).relax ht (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) slack_pos.le) _)
    (fun _ _ ⟨new, small, blank⟩ => ⟨new, small.trans hroom, fun p hp => blank p fun h => hp (hW h)⟩)
    fun _ m' _ _ _ _ le ⟨e, same, x, hx, ok, value⟩ =>
      ⟨e, fun p hp => same p fun h => hp (hW h), x, hx, hpost x hx m' same ok, le.trans value⟩

theorem le (h : Leads src P W room t a b m μ post) (ht : t ≤ t') : Leads src P W room t' a b m μ post :=
  h.mono (fun _ => id) le_rfl ht fun _ _ _ _ => id

theorem bind {f : X → Law Y} {final : Y → Memory → Prop} (h : Leads src P W room t a b m μ post)
    (next : ∀ x ∈ μ.support, ∀ m', (∀ p ∉ W, m' p = m p) → post x m' → Leads src P W room t' b c m' (f x) final) :
    Leads src P W room (t + t') a c m (μ.bind f) final := fun ψ lo hi => by
  rw [Law.ex_bind, Nat.cast_add, add_mul, ← sub_sub]
  refine (h (fun x => (f x).ex ψ) (fun x => (f x).const_le_ex lo) fun x => (f x).ex_le_const hi).trans _ _
    (fun _ _ => id) ?_
  rintro _ m' T v ⟨rfl, same, x, hx, ok, value⟩
  refine (next x hx m' same ok ψ lo hi).relax (by omega) (by linarith) ?_ ?_
  · exact fun _ _ ⟨new, small, blank⟩ => ⟨new, small, fun p hW hp h => blank p hW hp ((same p hW).trans h)⟩
  · exact fun _ _ _ _ _ _ le ⟨e, same', y, hy, ok, value⟩ => ⟨e, fun p hp => (same' p hp).trans (same p hp), y,
      Law.mem_support_bind.2 ⟨x, hx, hy⟩, ok, le.trans value⟩

theorem map {final : Y → Memory → Prop} (h : Leads src P W room t a b m μ post) (f : X → Y)
    (next : ∀ x ∈ μ.support, ∀ m', (∀ p ∉ W, m' p = m p) → post x m' → final (f x) m') :
    Leads src P W room t a b m (μ.map f) final :=
  h.bind (t' := 0) fun x hx m' same ok => pure (next x hx m' same ok)

/-- A law may be replaced by a nearby one, at the price of time. -/
theorem approx {ν : Law X} (h : Leads src P W room t a b m μ post) (close : Close (t' * slack) μ ν)
    (support : μ.support ⊆ ν.support) : Leads src P W room (t + t') a b m ν post := fun ψ lo hi =>
  (h ψ lo hi).relax (by omega) (by push_cast; linarith [(abs_le.1 (close.abs_ex_sub_le lo hi)).1]) (fun _ _ => id)
    fun _ _ _ _ _ _ le ⟨e, same, x, hx, ok, value⟩ => ⟨e, same, x, support hx, ok, le.trans value⟩

/-- One instruction. -/
theorem instruction {line : ℕ} {i : Instruction Unit} (text : P[line]? = some i) (cost : i.cost src.oracles ≤ t)
    (fits : a.length < room) (f : Tape → X) (law : (i.outside src).map f = μ)
    (h : ∀ x, f x ∈ μ.support ∧ (∀ p ∉ W, i.effect src.oracles m x p = m p) ∧ post (f x) (i.effect src.oracles m x)) :
    Leads src P W room t (line :: a) (i.nextLines m line ++ a) m μ post := fun ψ _ _ =>
  .step (fun x => ψ (f x)) ⟨∅, by simpa using fits, fun _ _ _ => id⟩ text cost
    (law ▸ sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) slack_pos.le))
    fun x => .done ⟨rfl, (h x).2.1, f x, (h x).1, (h x).2.2, le_rfl⟩

/-- An instruction that takes nothing from outside, and what follows it. -/
theorem step {line : ℕ} {i : Instruction Unit} (text : P[line]? = some i) (fits : a.length < room)
    (effect : ∀ x, i.effect src.oracles m x = m₁) (same : ∀ p ∉ W, m₁ p = m p)
    (next : Leads src P W room t (i.nextLines m line ++ a) c m₁ μ post) :
    Leads src P W room (i.cost src.oracles + t) (line :: a) c m μ post :=
  (instruction (μ := .pure ()) (post := fun _ m' => m' = m₁) text le_rfl fits (fun _ => ()) (Law.map_const _ _)
    fun x => ⟨by simp [Law.support_pure], effect x ▸ same, effect x⟩).bind (f := fun _ => μ) fun _ _ _ _ e => e ▸ next

/-- A computation on strings, and what follows it. -/
theorem compute {line l : ℕ} {op : F2 → F2 → F2} {target x y : Operand} (text : P[line]? = some (.compute op l target x y))
    (fits : a.length < room) (same : ∀ z, ∀ p ∉ W, m.write (target.position m) l z p = m p)
    (next : Leads src P W room t ((line + 1) :: a) c
      (m.write (target.position m) l fun i => op (m.read (x.position m) i) (m.read (y.position m) i)) μ post) :
    Leads src P W room (max 1 (l + target.cost + x.cost + y.cost) + t) (line :: a) c m μ post :=
  step (m₁ := m.write (target.position m) l fun i => op (m.read (x.position m) i) (m.read (y.position m) i)) text fits
    (fun _ => rfl) (same _) next

/-- Positions that are restored in the end may be counted as memory, one by one. -/
theorem restore {extra : Finset Position} (h : Leads src P W' room t a b m μ post) (few : ∀ p ∈ W', p ∈ W ∨ p ∈ extra)
    (restored : ∀ x m', post x m' → ∀ p ∈ W', p ∉ W → m' p = m p) :
    Leads src P W (room + extra.card) t a b m μ post := fun ψ lo hi => by
  classical
  refine (h ψ lo hi).relax le_rfl le_rfl (fun _ _ ⟨new, small, blank⟩ => ⟨new ∪ extra, ?_, fun p hW hp => ?_⟩) ?_
  · have := Finset.card_union_le new extra
    omega
  · rw [Finset.mem_union, not_or] at hp
    exact blank p (fun h => (few p h).elim hW hp.2) hp.1
  · exact fun _ m' _ _ _ _ le ⟨e, same, x, hx, ok, value⟩ =>
      ⟨e, fun p hp => if h : p ∈ W' then restored x m' ok p h hp else same p h, x, hx, ok, le.trans value⟩

/-- Or the memory is bounded by the time. -/
theorem restore_in_time (h : Leads src P W' room t a b m μ post)
    (restored : ∀ x m', post x m' → ∀ p ∈ W', p ∉ W → m' p = m p) : Leads src P W (a.length + t) t a b m μ post :=
  fun ψ lo hi => by
  classical
  exact ((h ψ lo hi).memory_le_time (room := a.length) ⟨∅, by simp, fun _ _ _ => id⟩ le_rfl).relax le_rfl le_rfl
    (fun _ _ => id) fun _ m' _ _ _ _ le ⟨e, same, x, hx, ok, value⟩ =>
      ⟨e, fun p hp => if h : p ∈ W' then restored x m' ok p h hp else same p h, x, hx, ok, le.trans value⟩

end Leads

attribute [irreducible] Leads

/-- The text of `P` contains `code` from the line `start` on. -/
def At (P : Code) : (start : ℕ) → (code : Code) → Prop
  | _, [] => True
  | start, i :: code => P[start]? = some i ∧ At P (start + 1) code

theorem at_append {start : ℕ} {code code' : Code} :
    At P start (code ++ code') ↔ At P start code ∧ At P (start + code.length) code' := by
  induction code generalizing start with
  | nil => simp [At]
  | cons i code ih => simp only [List.cons_append, At, ih, and_assoc, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem at_iff {start : ℕ} {code : Code} : At P start code ↔ ∀ j i, code[j]? = some i → P[start + j]? = some i := by
  induction code generalizing start with
  | nil => simp [At]
  | cons i code ih =>
    rw [At, ih]
    refine ⟨fun ⟨first, rest⟩ j => ?_, fun h => ⟨h 0 i rfl, fun j i hi => ?_⟩⟩
    · cases j with
      | zero => exact fun _ e => first.trans e
      | succ j => exact fun i e => by rw [← rest j i e]; congr 1; omega
    · rw [← h (j + 1) i hi]; congr 1; omega

end ConstantNoise
