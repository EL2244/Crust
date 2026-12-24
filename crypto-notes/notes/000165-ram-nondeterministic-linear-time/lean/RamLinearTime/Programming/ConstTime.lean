import RamLinearTime.Programming.Attr
import Shared.Complexity.WordRAM.Language

/-!
# Constant time

Most of the work of our machines is of the kind "a word RAM can clearly do this in a constant number of steps". We say this once
for all the situations in which it is needed. A `C : ConstTime α` is a collection of numbers, each depending on a situation `a : α`,
that contains the constants and is closed under the operations of the word RAM. We think of its members as being at hand. The tactic
`const_time` shows that an ordinary Lean expression is at hand, by following its shape.
-/

namespace RamLinearTime

open Complexity.WordRAM

structure ConstTime (α : Type) where
  /-- The number is at hand. -/
  Num : (α → ℕ) → Prop
  const : ∀ c, Num fun _ => c
  op : ∀ (o : NatOp) {f g}, Num f → Num g → Num fun a => o.eval (f a) (g a)

/-- Take the goal apart by the hypotheses and the rules marked `const_time_rule`. What is left is returned. -/
macro "const_time" : tactic => `(tactic|
  repeat' first
    | with_reducible intro _
    | apply_assumption (transparency := .reducible) -symm -exfalso only [*] using $(Lean.mkIdent `const_time_rule))

namespace ConstTime

variable {α : Type} (C : ConstTime α)

/-- The truth of `p` is at hand. -/
def Test (p : α → Prop) : Prop := ∃ f, C.Num f ∧ ∀ a, p a ↔ f a ≠ 0

/-- We have random access to `F`. -/
protected abbrev Array (F : α → ℕ → ℕ) : Prop := ∀ ⦃i : α → ℕ⦄, C.Num i → C.Num fun a => F a (i a)

/-- We know the length of the list `x` and have random access to it. -/
protected structure List (x : α → List ℕ) : Prop where
  length : C.Num fun a => (x a).length
  getD : ∀ ⦃i : α → ℕ⦄, C.Num i → C.Num fun a => (x a).getD (i a) 0

variable {C} {f g : α → ℕ} {p q : α → Prop} {x y : α → List ℕ}

theorem Num.congr (h : C.Num f) (eq : ∀ a, g a = f a) : C.Num g := funext eq ▸ h
theorem Test.congr (h : C.Test p) (iff : ∀ a, q a ↔ p a) : C.Test q := (funext fun a => propext (iff a)) ▸ h
theorem List.congr (h : C.List x) (eq : ∀ a, y a = x a) : C.List y := funext eq ▸ h

/-! ## Numbers -/

attribute [const_time_rule] const List.length List.getD

section
variable (hf : C.Num f) (hg : C.Num g)
include hf hg

@[const_time_rule] theorem Num.add : C.Num fun a => f a + g a := C.op .add hf hg
@[const_time_rule] theorem Num.sub : C.Num fun a => f a - g a := C.op .sub hf hg
@[const_time_rule] theorem Num.mul : C.Num fun a => f a * g a := C.op .mul hf hg
@[const_time_rule] theorem Num.div : C.Num fun a => f a / g a := C.op .div hf hg
@[const_time_rule] theorem Num.mod : C.Num fun a => f a % g a := C.op .mod hf hg
@[const_time_rule] theorem Num.and : C.Num fun a => f a &&& g a := C.op .and hf hg
@[const_time_rule] theorem Num.or : C.Num fun a => f a ||| g a := C.op .or hf hg
@[const_time_rule] theorem Num.xor : C.Num fun a => f a ^^^ g a := C.op .xor hf hg
@[const_time_rule] theorem Num.shiftRight : C.Num fun a => f a >>> g a := C.op .shiftRight hf hg
@[const_time_rule] theorem Num.min : C.Num fun a => min (f a) (g a) := (hf.sub (hf.sub hg)).congr fun _ => by omega
@[const_time_rule] theorem Num.max : C.Num fun a => max (f a) (g a) := (hf.add (hg.sub hf)).congr fun _ => by omega

@[const_time_rule] theorem Num.lt : C.Test fun a => f a < g a := ⟨_, hg.sub hf, fun _ => by omega⟩
@[const_time_rule] theorem Num.le : C.Test fun a => f a ≤ g a := (hf.lt (hg.add (C.const 1))).congr fun _ => by omega
@[const_time_rule] theorem Num.eq : C.Test fun a => f a = g a := ((hf.max hg).le (hf.min hg)).congr fun _ => by omega

end

@[const_time_rule] theorem Num.pow (hf : C.Num f) (k : ℕ) : C.Num fun a => f a ^ k := by
  induction k with
  | zero => exact C.const 1
  | succ k ih => exact ih.mul hf

/-- A sum with a fixed number of terms. -/
@[const_time_rule] theorem Num.sum {ι : Type} {F : α → ι → ℕ} (s : Finset ι) (h : ∀ i, C.Num fun a => F a i) :
    C.Num fun a => ∑ i ∈ s, F a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact C.const 0
  | insert i s new ih => exact ((h i).add ih).congr fun _ => Finset.sum_insert new

/-! ## Tests -/

@[const_time_rule] theorem Test.ite {_ : ∀ a, Decidable (p a)} (hp : C.Test p) (hf : C.Num f) (hg : C.Num g) :
    C.Num fun a => if p a then f a else g a := by
  obtain ⟨e, he, iff⟩ := hp
  refine (((he.min (C.const 1)).mul hf).add (((C.const 1).sub he).mul hg)).congr fun a => ?_
  simp only [iff]
  cases e a <;> simp

@[const_time_rule] theorem Test.const (r : Prop) : C.Test fun _ => r := by
  by_cases h : r
  exacts [⟨_, C.const 1, by simp [h]⟩, ⟨_, C.const 0, by simp [h]⟩]

@[const_time_rule] theorem Test.not (hp : C.Test p) : C.Test fun a => ¬ p a :=
  let ⟨_, he, iff⟩ := hp
  (he.eq (C.const 0)).congr fun a => by simp [iff]

@[const_time_rule] theorem Test.and (hp : C.Test p) (hq : C.Test q) : C.Test fun a => p a ∧ q a :=
  let ⟨_, he, iff⟩ := hp
  let ⟨_, he', iff'⟩ := hq
  ⟨_, he.mul he', fun a => by simp [iff, iff']⟩

@[const_time_rule] theorem Test.or (hp : C.Test p) (hq : C.Test q) : C.Test fun a => p a ∨ q a :=
  (hp.not.and hq.not).not.congr fun _ => by tauto

@[const_time_rule] theorem Test.imp (hp : C.Test p) (hq : C.Test q) : C.Test fun a => p a → q a :=
  (hp.not.or hq).congr fun _ => by tauto

/-- A choice among a fixed number of cases. -/
theorem Num.cases {F : α → ℕ → ℕ} (hf : C.Num f) (k : ℕ) (h : ∀ j < k, C.Num fun a => F a j) (hg : C.Num g) :
    C.Num fun a => if f a < k then F a (f a) else g a := by
  induction k with
  | zero => exact hg.congr fun _ => ite_eq_right (Nat.not_lt_zero _)
  | succ k ih =>
    refine (Test.ite (p := fun a => f a = k) (hf.eq (C.const k)) (h k k.lt_succ_self) (ih fun j lt => h j (by omega))).congr
      (f := fun a => if f a = k then F a k else if f a < k then F a (f a) else g a) fun a => ?_
    grind

/-! ## Lists -/

@[const_time_rule] theorem List.tabulate {F : α → ℕ → ℕ} (hf : C.Num f) (hF : C.Array F) :
    C.List fun a => (_root_.List.range (f a)).map (F a) := by
  refine ⟨hf.congr (by simp), fun i hi => Num.congr (f := fun a => if i a < f a then F a (i a) else 0) (by const_time) fun a => ?_⟩
  split_ifs with lt <;> simp [lt]

/-- A list is given by its length and its entries. -/
theorem List.of_entries {F : α → ℕ → ℕ} (hf : C.Num f) (hF : C.Array F) (length : ∀ a, (x a).length = f a)
    (entries : ∀ a i (_ : i < (x a).length), (x a)[i] = F a i) : C.List x :=
  (List.tabulate hf hF).congr fun a => _root_.List.ext_getElem (by simp [length]) (by simp [entries])

@[const_time_rule] theorem List.nil : C.List fun _ => [] := ⟨C.const 0, fun _ _ => C.const 0⟩

@[const_time_rule] theorem List.cons (hf : C.Num f) (hx : C.List x) : C.List fun a => f a :: x a :=
  .of_entries (F := fun a i => if i = 0 then f a else (x a).getD (i - 1) 0) (hx.length.add (C.const 1)) (by const_time)
    (fun _ => rfl) (by grind)

@[const_time_rule] theorem List.append (hx : C.List x) (hy : C.List y) : C.List fun a => x a ++ y a :=
  .of_entries (F := fun a i => if i < (x a).length then (x a).getD i 0 else (y a).getD (i - (x a).length) 0)
    (hx.length.add hy.length) (by const_time) (by simp) (by grind)

@[const_time_rule] theorem List.take (hx : C.List x) (hf : C.Num f) : C.List fun a => (x a).take (f a) :=
  .of_entries (F := fun a i => (x a).getD i 0) (hf.min hx.length) (by const_time) (by simp) (by grind)

@[const_time_rule] theorem List.drop (hx : C.List x) (hf : C.Num f) : C.List fun a => (x a).drop (f a) :=
  .of_entries (F := fun a i => (x a).getD (f a + i) 0) (hx.length.sub hf) (by const_time) (by simp) (by grind)

/-- Many lists of the same length `k`, one after the other. -/
theorem List.flatMap {G : α → ℕ → List ℕ} (k : ℕ) (hf : C.Num f) (length : ∀ a i, (G a i).length = k)
    (hG : ∀ ⦃i : α → ℕ⦄, C.Num i → C.List fun a => G a (i a)) : C.List fun a => (_root_.List.range (f a)).flatMap (G a) := by
  refine (List.tabulate (F := fun a j => (G a (j / k)).getD (j % k) 0) ((C.const k).mul hf) (by const_time)).congr fun a => ?_
  induction f a with
  | zero => rfl
  | succ n ih =>
    rw [_root_.List.range_succ, _root_.List.flatMap_append, ih, Nat.mul_add_one, _root_.List.range_add, _root_.List.map_append]
    refine congrArg _ (_root_.List.ext_getElem (by simp [length]) fun j _ lt => ?_)
    replace lt : j < k := by simpa using lt
    simp [Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, length, lt]

end ConstTime

/-- Two lists as one, from which both can be recovered. -/
def join (x y : List ℕ) : List ℕ := x.length :: (x ++ y)

namespace ConstTime

variable {α : Type} {C : ConstTime α} {x y : α → List ℕ}

@[const_time_rule] protected theorem List.join (hx : C.List x) (hy : C.List y) : C.List fun a => join (x a) (y a) :=
  .cons hx.length (hx.append hy)

theorem List.uncons {f : α → ℕ} (h : C.List fun a => f a :: x a) : C.Num f ∧ C.List x :=
  ⟨h.getD (C.const 0), h.drop (C.const 1)⟩

theorem List.unappend (h : C.List fun a => x a ++ y a) (length : C.Num fun a => (x a).length) : C.List x ∧ C.List y :=
  ⟨(h.take length).congr (by simp), (h.drop length).congr (by simp)⟩

theorem List.unjoin (h : C.List fun a => join (x a) (y a)) : C.List x ∧ C.List y :=
  (List.uncons h).2.unappend (List.uncons h).1

end ConstTime

/-- In a program of the shared structured language, what is at hand is the values of expressions. -/
def expressions (N : Type) : ConstTime (State N) where
  Num f := ∃ e : Expr N, ∀ s, e.eval s = f s
  const c := ⟨.const c, fun _ => rfl⟩
  op o := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.op o a b, fun s => by rw [Expr.eval, ha, hb]⟩

end RamLinearTime
