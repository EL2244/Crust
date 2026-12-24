import RamLinearTime.Grandjean.OnAdditionRAM.Blocks
import RamLinearTime.Programming.ConstTime

/-! # What an addition RAM computes in constant time

It can add, look numbers up in its memory, and tell whether two numbers are equal. The rules here let the tactic `const_time` recognize
such computations. -/

namespace RamLinearTime.OnAdditionRAM

/-- The machine has guessed the contents of the cells that follow the input, and a loop has come to `index`. -/
structure Scene where
  x : Input
  guess : ℕ → ℕ
  index : ℕ

def memory (x : Input) (guess : ℕ → ℕ) (j : ℕ) : ℕ := if j < x.length then x.entries.getD j 0 else guess (j - x.length)

inductive Term
  | const (c : ℕ) | length | index
  | add (a b : Term)
  | load (a : Term)
  | ifEq (a b yes no : Term)
deriving DecidableEq

namespace Term

@[simp] def eval (S : Scene) : Term → ℕ
  | const c => c
  | length => S.x.length
  | index => S.index
  | add a b => a.eval S + b.eval S
  | load a => memory S.x S.guess (a.eval S)
  | ifEq a b yes no => if a.eval S = b.eval S then yes.eval S else no.eval S

def times (e : Term) : ℕ → Term
  | 0 => const 0
  | k + 1 => add (e.times k) e

@[simp] theorem eval_times (S : Scene) (e : Term) (k : ℕ) : (e.times k).eval S = k * e.eval S := by
  induction k <;> simp [times, Nat.add_one_mul, *]

/-! ## Compiling a term -/

/-- Put the value of the term in the register `k`, changing no register below it. Register 0 holds the length, and register 1 the
index. -/
def block (k : ℕ) : Term → Block
  | const c => .instr (.const k c)
  | length => .instr (.const k 0) ;; .instr (.add k k 0)
  | index => .instr (.const k 0) ;; .instr (.add k k 1)
  | add a b => a.block k ;; b.block (k + 1) ;; .instr (.add k k (k + 1))
  | load a => a.block k ;; .instr (.load k k)
  | ifEq a b yes no => a.block k ;; b.block (k + 1) ;; yes.block (k + 2) ;; no.block (k + 3) ;; .instr (.const (k + 4) 0) ;;
    .ifEq k (k + 1) (.instr (.add k (k + 2) (k + 4))) (.instr (.add k (k + 3) (k + 4)))

/-- The exact number of steps that this takes. -/
def steps : Term → ℕ
  | const _ => 1
  | length | index => 2
  | add a b => a.steps + b.steps + 1
  | load a => a.steps + 1
  | ifEq a b yes no => a.steps + b.steps + yes.steps + no.steps + 4

/-- The factor by which the numbers can grow on the way. -/
def weight : Term → ℕ
  | const c => c
  | length | index => 1
  | add a b => a.weight + b.weight
  | load a => a.weight + 1
  | ifEq a b yes no => a.weight + b.weight + yes.weight + no.weight

end Term

/-- No number in the scene is above `N`. -/
structure Scene.AtMost (S : Scene) (N : ℕ) : Prop where
  length : S.x.length ≤ N
  index : S.index ≤ N
  guess : ∀ j, S.guess j ≤ N

section
variable {S : Scene} {N : ℕ}

theorem Scene.AtMost.memory (h : S.AtMost N) (j : ℕ) : memory S.x S.guess j ≤ N := by
  unfold OnAdditionRAM.memory
  split
  exacts [(entry_le ..).trans h.length, h.guess _]

theorem Term.eval_le (e : Term) (h : S.AtMost N) : e.eval S ≤ e.weight * N := by
  induction e with
  | const c => exact Nat.le_mul_of_pos_right _ (Nat.two_pos.trans_le (S.x.two_le.trans h.length))
  | length => simpa [weight] using h.length
  | index => simpa [weight] using h.index
  | load a => have := h.memory (a.eval S); simp only [eval, weight, Nat.add_mul]; omega
  | add => simp only [eval, weight, Nat.add_mul]; omega
  | ifEq => simp only [eval, weight, Nat.add_mul]; split <;> omega

theorem Term.ends (e : Term) (h : S.AtMost N) {guesses reg : ℕ → ℕ} {B t k : ℕ} {Q : Moment → Prop}
    (pre : e.weight * N ≤ B ∧ 2 ≤ k ∧ reg 0 = S.x.length ∧ reg 1 = S.index)
    (post : ∀ reg' : ℕ → ℕ, reg' k = e.eval S → (∀ r < k, reg' r = reg r) → Q ⟨t + e.steps, reg', memory S.x S.guess⟩) :
    (e.block k).Ends guesses B ⟨t, reg, memory S.x S.guess⟩ Q := by
  replace post (t' reg') (h : t' = t + e.steps ∧ reg' k = e.eval S ∧ ∀ r < k, reg' r = reg r) : Q ⟨t', reg', memory S.x S.guess⟩ :=
    h.1 ▸ post reg' h.2.1 h.2.2
  induction e generalizing reg t k Q with
  | const c =>
    exact .const (((const c).eval_le h).trans pre.1) (post _ _ (by grind [steps, eval, Function.update_apply]))
  | length | index =>
    have := h.length
    have := h.index
    refine .seq (.const (Nat.zero_le _) (.add ?_ (post _ _ ?_))) <;> grind [steps, weight, eval, Function.update_apply]
  | add a b iha ihb =>
    have := a.eval_le h
    have := b.eval_le h
    simp only [weight, Nat.add_mul] at pre
    refine .seq (iha ?_ fun _ _ _ => .seq (ihb ?_ fun _ _ _ => .add ?_ (post _ _ ?_))) <;> grind [steps, eval, Function.update_apply]
  | load a ih =>
    have := h.memory (a.eval S)
    simp only [weight, Nat.add_mul] at pre
    refine .seq (ih ?_ fun _ _ _ => .load ?_ (post _ _ ?_)) <;> grind [steps, eval, Function.update_apply]
  | ifEq a b yes no iha ihb ihyes ihno =>
    have := yes.eval_le h
    have := no.eval_le h
    simp only [weight, Nat.add_mul] at pre
    refine .seq (iha ?_ fun _ _ _ => .seq (ihb ?_ fun _ _ _ => .seq (ihyes ?_ fun _ _ _ => .seq (ihno ?_ fun _ _ _ =>
      .seq (.const (Nat.zero_le _) (.ifEq (fun _ => .add ?_ (post _ _ ?_)) fun _ => .add ?_ (post _ _ ?_))))))) <;>
      grind [steps, eval, Function.update_apply]

end

/-! ## Recognizing terms -/

variable {α : Type}

/-- In the scene `S a`, the machine computes `f a` in constant time. -/
def Additive (S : α → Scene) (f : α → ℕ) : Prop := ∃ e : Term, ∀ a, e.eval (S a) = f a

/-- In the scene `S a`, the machine checks `p a` in constant time. -/
def Checked (S : α → Scene) (p : α → Prop) : Prop := ∃ e : Term, ∀ a, e.eval (S a) = 0 ↔ p a

variable {S : α → Scene} {f g : α → ℕ} {p q : α → Prop}

theorem Additive.congr (h : Additive S f) (eq : ∀ a, g a = f a) : Additive S g := funext eq ▸ h
theorem Checked.congr (h : Checked S p) (iff : ∀ a, q a ↔ p a) : Checked S q := (funext fun a => propext (iff a)) ▸ h

theorem Additive.const (c : ℕ) : Additive S fun _ => c := ⟨.const c, fun _ => rfl⟩
theorem Additive.length : Additive S fun a => (S a).x.length := ⟨.length, fun _ => rfl⟩
theorem Additive.index : Additive S fun a => (S a).index := ⟨.index, fun _ => rfl⟩

theorem Additive.add : Additive S f → Additive S g → Additive S fun a => f a + g a
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨.add a b, by simp [ha, hb]⟩

theorem Additive.times (k : ℕ) : Additive S f → Additive S fun a => k * f a
  | ⟨a, ha⟩ => ⟨a.times k, by simp [ha]⟩

theorem Additive.guess : Additive S f → Additive S fun a => (S a).guess (f a)
  | ⟨a, ha⟩ => ⟨.load (.add .length a), by simp [ha, memory]⟩

theorem Additive.input (lt : ∀ a, f a < (S a).x.length) : Additive S f → Additive S fun a => (S a).x.entries.getD (f a) 0
  | ⟨a, ha⟩ => ⟨.load a, fun _ => by rw [Term.eval, ha, memory, ite_eq_left (lt _)]⟩

theorem Additive.eq : Additive S f → Additive S g → Checked S fun a => f a = g a
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨.ifEq a b (.const 0) (.const 1), by simp [ha, hb]⟩

theorem Checked.ite {_ : ∀ a, Decidable (p a)} : Checked S p → Additive S f → Additive S g → Additive S fun a => if p a then f a else g a
  | ⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩ => ⟨.ifEq c (.const 0) a b, by simp [ha, hb, hc]⟩

theorem Checked.not : Checked S p → Checked S fun a => ¬ p a
  | ⟨c, hc⟩ => ⟨.ifEq c (.const 0) (.const 1) (.const 0), fun a => by by_cases h : p a <;> simp [hc, h]⟩

theorem Checked.and : Checked S p → Checked S q → Checked S fun a => p a ∧ q a
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨.add a b, by simp [ha, hb]⟩

theorem Checked.or (hp : Checked S p) (hq : Checked S q) : Checked S fun a => p a ∨ q a :=
  (hp.not.and hq.not).not.congr fun _ => by tauto

theorem Checked.imp (hp : Checked S p) (hq : Checked S q) : Checked S fun a => p a → q a :=
  (hp.not.or hq).congr fun _ => by tauto

attribute [scoped const_time_rule] Additive.const Additive.length Additive.index Additive.add Additive.times Additive.eq Checked.ite
  Checked.not Checked.and Checked.or Checked.imp

end RamLinearTime.OnAdditionRAM
