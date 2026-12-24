import Planted.Base
/-! Trees. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
attribute [local irreducible] H press parse
variable {α β : Type}
/-- A tree with no mark. -/
inductive Bare : Q α → Prop
  | done {a} : Bare (.done a)
  | ask {p k} : (∀ a, Bare (k a)) → Bare (.ask p none k)
theorem Bare.go : ∀ (l : List Ans) {t : Q α} (g), Bare t → Bare (t.go l g)
  | [], t, _, h => by cases t <;> exact h
  | _ :: _, _, _, .done => .done
  | _ :: l, _, _, .ask h => go l _ (h _)
theorem Bare.play {f : α → β} : ∀ t : Pg 0 α, Bare (t.play (·.u.elim0) fun a => .done (f a))
  | .out _ => .done
  | .ask _ k => .ask fun a => play (k a)
  | .press q _ => q.u.elim0
theorem Bare.bind {t : Q α} {f : α → Q β} (h : Bare t) (e : ∀ a, Bare (f a)) : Bare (t.bind f) := by
  induction h with
  | done => exact e _
  | ask _ ih => exact .ask ih
theorem no_mark {V U T} {P : Play V U} (h : Bare P.t) (ω : Tape T) (n) : ¬ P.Marks ω n := fun ⟨j, _, e⟩ => by
  have := h.go ((List.ofFn ω).take j) fun _ => none
  unfold Play.next at e
  generalize P.t.go _ _ = t at *
  cases this <;> cases e
/-- All leaves of a tree meet E. -/
inductive Lv (E : α → Prop) : Q α → Prop
  | done {a} : E a → Lv E (.done a)
  | ask {p n k} : (∀ a, Lv E (k a)) → Lv E (.ask p n k)
theorem Lv.go {E : α → Prop} : ∀ (l : List Ans) {t : Q α} (g), Lv E t → Lv E (t.go l g)
  | [], t, _, h => by cases t <;> exact h
  | _ :: _, _, _, .done h => .done h
  | _ :: l, _, _, .ask h => go l _ (h _)
theorem Lv.bind {E : β → Prop} {f : α → Q β} (e : ∀ a, Lv E (f a)) : ∀ t : Q α, Lv E (t.bind f)
  | .done a => e a
  | .ask _ _ k => .ask fun a => bind e (k a)
theorem Lv.next {D : α → Prop} {E : β → Prop} {f : α → Q β} {t} (h : Lv D t) (e : ∀ a, D a → Lv E (f a)) : Lv E (t.bind f) := by
  induction h with
  | done d => exact e _ d
  | ask _ ih => exact .ask ih
theorem Lv.play {E : β → Prop} {f : α → Q β} (e : ∀ a, Lv E (f a)) : ∀ t : Pg 0 α, Lv E (t.play (·.u.elim0) f)
  | .out a => e a
  | .ask _ k => .ask fun a => play e (k a)
  | .press q _ => q.u.elim0
theorem Lv.out {E : α → Prop} {t : Q α} (h : Lv E t) {l g a} (e : t.go l g = .done a) : E a := by
  have := h.go l g; rw [e] at this; cases this; assumption
theorem Pr_nn {Ω : Type} [Fintype Ω] (E : Ω → Prop) : 0 ≤ Pr E := div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)
theorem go_bind {f : α → Q β} {a b} (e : f a = .done b) : ∀ (l : List Ans) (T) (t : Q α) g, t.go (l.take T) g = .done a → (t.bind f).go l g = .done b
  | l, T, .done _, g, h => by
    have : ∀ {γ} (l : List Ans) (x : γ) g, (Q.done x).go l g = .done x := fun l _ _ => by cases l <;> rfl
    rw [this] at h; cases h; rw [Q.bind, e, this]
  | [], _, .ask .., _, h => by rw [List.take_nil] at h; cases h
  | _ :: _, 0, .ask .., _, h => by cases h
  | _ :: l, T + 1, .ask _ _ k, _, h => go_bind e l T (k _) _ h
/-- The empty block; s fills 192 bytes that are not parsed. -/
def eb (s : Str) : Str := (zero 4 ++ (s ++ zero 192).take 192) ++ ([2, 0, 0] ++ zero 11)
theorem add_eb (c) (ch : Chain) : ∃ y, ∀ s, ch.add c (eb s) = some y := by
  have a : ∀ s, cols (eb s) = some ([0, 0] :: .replicate 11 []) := fun s => by
    rw [cols, eb, List.drop_left' (by simp [zero, -List.reduceReplicate])]; decide +kernel
  have b : ∀ s, (eb s).length = 209 + 1 := fun s => by simp [eb, zero, -List.reduceReplicate]
  have d : ∀ s, (eb s).take 4 = zero 4 := fun s => by rw [eb, List.append_assoc, List.take_left' (by simp [zero])]
  simp only [Chain.add, moves, a, b, d]
  exact ⟨_, fun _ => rfl⟩
end ByteValidator.PlantedCases
