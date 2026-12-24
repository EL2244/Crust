import Mathlib
import Shared.Complexity.WordRAM.Language

/-! # Straight-line code on a stack

The universal machine interprets code without jumps, on numbers that are at most a fixed power of `2 ^ bits`. A quantity is
*simple* if fixed code computes it. -/

namespace Complexity.WordRAM.Stack

/-- The input, the number of bits of a digit, and the largest number that can be stored. -/
structure Env where
  x : List ℕ
  (bits cap : ℕ)

/-- The memory consists of numbered arrays. -/
abbrev Mem := ℕ → ℕ → ℕ

def ops : List NatOp := [.add, .sub, .mul, .div, .mod, .and, .or, .xor, .shiftRight, .less]

/-- The instruction `u` has the kind `u % 17` and the constant `u / 17`. It pushes the constant, or stores in an array, or
replaces the two top entries by a value. -/
def exec (E : Env) (s : List ℕ × Mem) (u : ℕ) : List ℕ × Mem :=
  let a := s.1.getD 0 0
  let b := s.1.getD 1 0
  if u % 17 = 15 then (min (u / 17) E.cap :: s.1, s.2)
  else if u % 17 = 16 then (s.1.drop 2, fun j i => if j = u / 17 ∧ i = a then min b E.cap else s.2 j i)
  else (min ((ops.map (·.eval a b) ++ [E.x.getD a 0, s.2 (u / 17) a, E.x.length, E.bits, 2 ^ E.bits]).getD (u % 17) 0) E.cap ::
    s.1.drop 2, s.2)

/-- A family of situations, in which the digits get arbitrarily long. -/
structure Setting (α : Type) where
  filter : Filter α
  env : α → Env
  mem : α → Mem
  large : ∀ c, ∀ᶠ a in filter, c ≤ 2 ^ (env a).bits
  room : ∀ᶠ a in filter, (2 ^ (env a).bits) ^ 3 ≤ (env a).cap

variable {α : Type} (S : Setting α)

/-- The base of the digits. -/
def Setting.base (a : α) : ℕ := 2 ^ (S.env a).bits

theorem Setting.base_pos (a : α) : 0 < S.base a := Nat.two_pow_pos _

theorem Setting.le_cap {f : α → ℕ} (k : ℕ) (hk : k ≤ 3) (h : ∀ᶠ a in S.filter, f a ≤ S.base a ^ k) :
    ∀ᶠ a in S.filter, f a ≤ (S.env a).cap :=
  (h.and S.room).mono fun a h => h.1.trans ((Nat.pow_le_pow_right (S.base_pos a) hk).trans h.2)

theorem Setting.le_cap_one {f : α → ℕ} (h : ∀ᶠ a in S.filter, f a ≤ S.base a) : ∀ᶠ a in S.filter, f a ≤ (S.env a).cap :=
  S.le_cap 1 (by omega) (by simpa only [pow_one] using h)

/-- Fixed code pushes the value of `f`. -/
structure Simple (f : α → ℕ) : Prop where
  le : ∀ᶠ a in S.filter, f a ≤ (S.env a).cap
  code : ∃ l : List ℕ, ∀ᶠ a in S.filter, ∀ st, l.foldl (exec (S.env a)) (st, S.mem a) = (f a :: st, S.mem a)

variable {S} {f g : α → ℕ}

theorem Simple.congr (h : Simple S f) (eq : ∀ᶠ a in S.filter, g a = f a) : Simple S g :=
  ⟨(h.le.and eq).mono fun _ h => h.2 ▸ h.1, h.code.imp fun _ h => (h.and eq).mono fun _ h => h.2 ▸ h.1⟩

theorem Simple.of_eq (h : Simple S f) (eq : ∀ a, g a = f a) : Simple S g := h.congr (.of_forall eq)

theorem Simple.const (c : ℕ) : Simple S fun _ => c :=
  have le := S.le_cap_one (S.large c)
  ⟨le, [15 + 17 * c], le.mono fun a le st => by simp [exec, Nat.add_mul_div_left, le]⟩

theorem Simple.apply {v : α → ℕ} (hf : Simple S f) (hg : Simple S g) (u : ℕ) (le : ∀ᶠ a in S.filter, v a ≤ (S.env a).cap)
    (eq : ∀ a st, exec (S.env a) (f a :: g a :: st, S.mem a) u = (min (v a) (S.env a).cap :: st, S.mem a)) : Simple S v := by
  obtain ⟨l, hl⟩ := hf.code
  obtain ⟨l', hl'⟩ := hg.code
  refine ⟨le, l' ++ l ++ [u], ?_⟩
  filter_upwards [hl, hl', le] with a hl hl' le st
  rw [List.foldl_append, List.foldl_append, hl', hl, List.foldl_cons, eq, min_eq_left le]
  rfl

theorem Simple.op (o : NatOp) (hf : Simple S f) (hg : Simple S g) (le : ∀ᶠ a in S.filter, o.eval (f a) (g a) ≤ (S.env a).cap) :
    Simple S fun a => o.eval (f a) (g a) := hf.apply hg o.ctorIdx le fun _ _ => by cases o <;> rfl
theorem Simple.input (hf : Simple S f) (le : ∀ᶠ a in S.filter, (S.env a).x.getD (f a) 0 ≤ (S.env a).cap) :
    Simple S fun a => (S.env a).x.getD (f a) 0 := hf.apply hf 10 le fun _ _ => rfl
theorem Simple.load (j : ℕ) (hf : Simple S f) (le : ∀ᶠ a in S.filter, S.mem a j (f a) ≤ (S.env a).cap) :
    Simple S fun a => S.mem a j (f a) := hf.apply hf (11 + 17 * j) le fun _ _ => by simp [exec, Nat.add_mul_div_left, ops]
theorem Simple.length (le : ∀ᶠ a in S.filter, (S.env a).x.length ≤ (S.env a).cap) : Simple S fun a => (S.env a).x.length :=
  (Simple.const 0).apply (.const 0) 12 le fun _ _ => rfl
theorem Simple.bits : Simple S fun a => (S.env a).bits :=
  (Simple.const 0).apply (.const 0) 13 (S.le_cap_one (.of_forall fun _ => Nat.lt_two_pow_self.le)) fun _ _ => rfl
theorem Simple.base : Simple S S.base :=
  (Simple.const 0).apply (.const 0) 14 (S.le_cap_one (.of_forall fun _ => le_rfl)) fun _ _ => rfl

theorem Simple.sub (hf : Simple S f) (hg : Simple S g) : Simple S fun a => f a - g a :=
  .op .sub hf hg (hf.le.mono fun _ => (Nat.sub_le ..).trans)
theorem Simple.div (hf : Simple S f) (hg : Simple S g) : Simple S fun a => f a / g a :=
  .op .div hf hg (hf.le.mono fun _ => (Nat.div_le_self ..).trans)
theorem Simple.mod (hf : Simple S f) (hg : Simple S g) : Simple S fun a => f a % g a :=
  .op .mod hf hg (hf.le.mono fun _ => (Nat.mod_le ..).trans)
theorem Simple.min (hf : Simple S f) (hg : Simple S g) : Simple S fun a => min (f a) (g a) :=
  (hf.sub (hf.sub hg)).of_eq fun _ => by omega

open Classical in
/-- Fixed code decides `p`. -/
def Test (S : Setting α) (p : α → Prop) : Prop := Simple S fun a => if p a then 1 else 0

variable {p q : α → Prop}

theorem Test.congr (h : Test S p) (iff : ∀ᶠ a in S.filter, q a ↔ p a) : Test S q :=
  Simple.congr h (iff.mono fun _ h => by rw [propext h])

theorem Test.lt (hf : Simple S f) (hg : Simple S g) : Test S fun a => f a < g a :=
  (Simple.op .less hf hg ((Simple.const 1).le.mono fun a le => by by_cases h : f a < g a <;> simp [h, le])).of_eq
    fun a => by by_cases h : f a < g a <;> simp [h]

theorem Test.ite [∀ a, Decidable (p a)] (h : Test S p) (hf : Simple S f) (hg : Simple S g) :
    Simple S fun a => if p a then f a else g a := by
  refine (Simple.op .add (.op .mul h hf ?_) (.op .mul ((Simple.const 1).sub h) hg ?_) ?_).of_eq fun a => ?last
  case last => by_cases h : p a <;> simp [h]
  all_goals filter_upwards [hf.le, hg.le] with a hf hg; by_cases h : p a <;> simp [h, hf, hg]

theorem Test.not (h : Test S p) : Test S fun a => ¬p a :=
  ((Simple.const 1).sub h).of_eq fun a => by by_cases h : p a <;> simp [h]
theorem Test.and (h : Test S p) (h' : Test S q) : Test S fun a => p a ∧ q a :=
  (Simple.min h h').of_eq fun a => by by_cases h : p a <;> by_cases h' : q a <;> simp [h, h']
theorem Test.eq (hf : Simple S f) (hg : Simple S g) : Test S fun a => f a = g a :=
  ((Test.lt hf hg).not.and (Test.lt hg hf).not).congr (.of_forall fun _ => by omega)

/-- One cell of each of the first `J` arrays is changed. -/
def assign (J : ℕ) (cell : ℕ → ℕ × ℕ) (m : Mem) : Mem := fun j i => if j < J ∧ i = (cell j).1 then (cell j).2 else m j i

/-- Simple values are written to simple places simultaneously, by pushing them all first. -/
theorem exists_assign (J : ℕ) {cell : α → ℕ → ℕ × ℕ} (h : ∀ j < J, (Simple S fun a => (cell a j).1) ∧ Simple S fun a => (cell a j).2) :
    ∃ l : List ℕ, J ≤ l.length ∧ ∀ᶠ a in S.filter, ∀ st, l.foldl (exec (S.env a)) (st, S.mem a) = (st, assign J (cell a) (S.mem a)) := by
  induction J with
  | zero => exact ⟨[], le_rfl, .of_forall fun a st => congrArg (Prod.mk st) (by funext j i; simp [assign])⟩
  | succ J ih =>
    obtain ⟨l, long, hl⟩ := ih fun j lt => h j (by omega)
    obtain ⟨⟨-, place, hp⟩, le, value, hv⟩ := h J J.lt_succ_self
    refine ⟨value ++ place ++ l ++ [16 + 17 * J], by simp; omega, ?_⟩
    filter_upwards [hl, hp, hv, le] with a hl hp hv le st
    rw [List.foldl_append, List.foldl_append, List.foldl_append, hv, hp, hl]
    have kind : (16 + 17 * J) % 17 = 16 := by omega
    have array : (16 + 17 * J) / 17 = J := by omega
    simp only [List.foldl, exec, kind, array, Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, min_eq_left le]
    refine congrArg (Prod.mk st) (funext fun j => funext fun i => ?_)
    rcases eq_or_ne j J with rfl | ne
    · simp [assign]
    · rw [ite_eq_right fun h => ne h.1]
      exact if_congr (by omega) rfl rfl

end Complexity.WordRAM.Stack
