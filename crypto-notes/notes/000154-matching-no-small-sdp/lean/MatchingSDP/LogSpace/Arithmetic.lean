import MatchingSDP.LogSpace.Loops

/-!
# Arithmetic by nested loops

Products, quotients, remainders, square roots, comparisons, counting and bounded search can all be written with
addition, subtraction and `for` loops. The tactic `loops` applies these rules to a formula.
-/

namespace MatchingSDP.LogSpace

open Finset

/-- A number that is computed by nested loops. -/
structure Elementary (f : Env → ℕ) : Prop where
  computed : Computed f fun _ => []

open Classical in
/-- A condition that is tested by nested loops. -/
structure Testable (p : Env → Prop) : Prop where
  indicator : Elementary fun v => if p v then 1 else 0

/-- A map that forgets the variables of some inner loops. -/
inductive Outer : (Env → Env) → Prop
  | here : Outer fun v => v
  | tail {ρ} : Outer ρ → Outer fun v => (ρ v).tail

variable {f g : Env → ℕ} {p q : Env → Prop}

namespace Elementary

theorem congr (hf : Elementary f) (eq : ∀ v, f v = g v) : Elementary g := funext eq ▸ hf

theorem head : Elementary Stream'.head := ⟨.head⟩

theorem outer {ρ : Env → Env} (hf : Elementary f) (hρ : Outer ρ) : Elementary fun v => f (ρ v) := by
  induction hρ generalizing f with
  | here => exact hf
  | tail _ ih => exact ih ⟨hf.computed.tail⟩

theorem add (hf : Elementary f) (hg : Elementary g) : Elementary fun v => f v + g v := ⟨hf.computed.seq hg.computed⟩

theorem sub (hf : Elementary f) (hg : Elementary g) : Elementary fun v => f v - g v := ⟨hf.computed.sub hg.computed⟩

theorem const : ∀ c : ℕ, Elementary fun _ => c
  | 0 => ⟨.skip⟩
  | c + 1 => (const c).add ⟨.one⟩

theorem sum {g : Env → ℕ → ℕ} (hf : Elementary f) (hg : Elementary fun v => g v.tail v.head) :
    Elementary fun v => ∑ i ∈ range (f v), g v i :=
  ⟨by convert hf.computed.loop hg.computed using 2; exacts [rfl, by simp]⟩

theorem mul (hf : Elementary f) (hg : Elementary g) : Elementary fun v => f v * g v :=
  (hf.sum (g := fun v _ => g v) (hg.outer (.tail .here))).congr (by simp)

end Elementary

namespace Testable

theorem congr (hp : Testable p) (iff : ∀ v, p v ↔ q v) : Testable q := funext (fun v => propext (iff v)) ▸ hp

theorem le (hf : Elementary f) (hg : Elementary g) : Testable fun v => f v ≤ g v :=
  ⟨((Elementary.const 1).sub (hf.sub hg)).congr (by grind)⟩

theorem not (hp : Testable p) : Testable fun v => ¬p v := (le hp.indicator (.const 0)).congr (by grind)

theorem and (hp : Testable p) (hq : Testable q) : Testable fun v => p v ∧ q v :=
  (le (.const 2) (hp.indicator.add hq.indicator)).congr (by grind)

theorem or (hp : Testable p) (hq : Testable q) : Testable fun v => p v ∨ q v := (hp.not.and hq.not).not.congr (by grind)

theorem eq (hf : Elementary f) (hg : Elementary g) : Testable fun v => f v = g v :=
  ((le hf hg).and (le hg hf)).congr fun _ => le_antisymm_iff.symm

end Testable

open Classical in
theorem Elementary.count {p : Env → ℕ → Prop} (hf : Elementary f) (hp : Testable fun v => p v.tail v.head) :
    Elementary fun v => #{i ∈ range (f v) | p v i} :=
  (hf.sum (g := fun v i => if p v i then 1 else 0) hp.indicator).congr (by simp)

theorem Testable.exists_lt {p : Env → ℕ → Prop} (hf : Elementary f) (hp : Testable fun v => p v.tail v.head) :
    Testable fun v => ∃ i < f v, p v i :=
  (le (.const 1) (hf.count hp)).congr (by simp [filter_nonempty_iff])

/-- A number is found by counting the numbers below it. -/
theorem Elementary.search (p : Env → ℕ → Prop) (hg : Elementary g) (hp : Testable fun v => p v.tail v.head)
    (bound : ∀ v, f v ≤ g v) (below : ∀ v i, p v i ↔ i + 1 ≤ f v) : Elementary f := by
  classical
  refine (hg.count hp).congr fun v => ?_
  rw [show {i ∈ range (g v) | p v i} = range (f v) by have := bound v; grind, card_range]

namespace Elementary

theorem div (hf : Elementary f) (hg : Elementary g) : Elementary fun v => f v / g v := by
  have hg' := hg.outer (.tail .here)
  refine search (fun v i => 1 ≤ g v ∧ (i + 1) * g v ≤ f v) hf
    ((Testable.le (const 1) hg').and (.le ((head.add (const 1)).mul hg') (hf.outer (.tail .here))))
    (fun _ => Nat.div_le_self ..) fun v i => ?_
  rcases (g v).eq_zero_or_pos with zero | pos
  · simp [zero]
  · rw [Nat.le_div_iff_mul_le pos]; exact and_iff_right pos

theorem mod (hf : Elementary f) (hg : Elementary g) : Elementary fun v => f v % g v :=
  (hf.sub (hg.mul (hf.div hg))).congr fun _ => (Nat.mod_def ..).symm

theorem sqrt (hf : Elementary f) : Elementary fun v => (f v).sqrt :=
  search (fun v i => (i + 1) * (i + 1) ≤ f v) hf
    (.le ((head.add (const 1)).mul (head.add (const 1))) (hf.outer (.tail .here)))
    (fun _ => Nat.sqrt_le_self _) fun _ _ => Nat.le_sqrt.symm

end Elementary

/-- Prove that a formula is `Elementary` or `Testable` by following its shape, with the help of the hypotheses. -/
macro "loops" : tactic => `(tactic| repeat' with_reducible first
  | apply Elementary.const | apply Elementary.add | apply Elementary.sub | apply Elementary.mul | apply Elementary.div
  | apply Elementary.mod | apply Elementary.sqrt | apply Elementary.count
  | apply Testable.le | apply Testable.eq | apply Testable.not | apply Testable.and | apply Testable.or
  | apply Testable.exists_lt | apply Outer.here | apply Outer.tail | apply_assumption -exfalso -symm
  | apply Elementary.head.outer | (apply Elementary.outer; assumption))

end MatchingSDP.LogSpace
