import RamLinearTime.Automata.Scheme
import RamLinearTime.Grandjean.OnAdditionRAM.Terms

/-!
# A term of the addition RAM as a list of equations

A load is already an equation, with the memory as the unknown function. The other operations need gadgets, because equations have only
functions of one argument.

* "If `u = v` then `u' = v'`" says that some function takes `u` to `u'` and `v` to `v'`. Four of these make a conditional.
* For numbers less than `r²`, it is enough to check `a + b = c` modulo `2 r` and modulo `2 r + 1`. A pair of residues is one number
  less than `(2 r + 1)²`, so their sum can be looked up in a table.
-/

namespace RamLinearTime.Gadgets

open OnAdditionRAM

def modulus (r : ℕ) (odd : Bool) : ℕ := 2 * r + odd.toNat

/-- The number of constants. -/
def range (r : ℕ) : ℕ := (2 * r + 1) * (2 * r + 1)

/-- The functions whose values the reduction writes down. `cap` and `bit` fix the numbers less than `r²` and 2, and so test a range. -/
inductive Fixed | low (odd : Bool) | high (odd : Bool) | sum (odd : Bool) | cap | bit
deriving DecidableEq

def Fixed.eval (r c : ℕ) : Fixed → ℕ
  | low odd => c % modulus r odd
  | high odd => c / modulus r odd
  | sum odd => (c % modulus r odd + c / modulus r odd) % modulus r odd
  | cap => c % (r * r)
  | bit => c % 2

/-- The atoms whose values the reduction writes down. -/
inductive Given | const (c : ℕ) | length | index | row | entry (t : Fixed) | position | input
deriving DecidableEq

inductive Atom
  | known (k : Given)
  | value (e : Term)
  | residue (e : Term) (odd : Bool)
  /-- The residues of two terms, as one number. -/
  | pair (a b : Term) (odd : Bool)
  /-- 1 if the terms are equal, and otherwise 0. -/
  | equal (a b : Term)
deriving DecidableEq

inductive Symbol | table (t : Fixed) | memory | implies (u v u' v' : Atom)
deriving DecidableEq

abbrev number (c : ℕ) : Atom := .known (.const c)

/-- The atom that holds the value of a term. -/
def atom : Term → Atom
  | .const c => number c
  | .length => .known .length
  | .index => .known .index
  | e => .value e

/-- If `u = v` then `u' = v'`. -/
def implies (u v u' v' : Atom) : List (Symbol × Atom × Atom) := [(.implies u v u' v', u, u'), (.implies u v u' v', v, v')]

/-- The atom of `a + b` is right modulo one of the two moduli. -/
def congruence (a b : Term) (odd : Bool) : List (Symbol × Atom × Atom) :=
  [(.table (.low odd), atom a, .residue a odd), (.table (.low odd), .pair a b odd, .residue a odd),
    (.table (.low odd), atom b, .residue b odd), (.table (.high odd), .pair a b odd, .residue b odd),
    (.table (.low odd), atom (.add a b), .residue (.add a b) odd), (.table (.sum odd), .pair a b odd, .residue (.add a b) odd)]

def equations : Term → List (Symbol × Atom × Atom)
  | .const _ | .length | .index => []
  | .load a => equations a ++ [(.memory, atom a, atom (.load a))]
  | .add a b => equations a ++ equations b ++ congruence a b false ++ congruence a b true ++
    [a, b, .add a b].map fun e => (.table .cap, atom e, atom e)
  | .ifEq a b yes no => equations a ++ equations b ++ equations yes ++ equations no ++
    ((.table .bit, .equal a b, .equal a b) ::
      implies (atom a) (atom b) (.equal a b) (number 1) ++ implies (.equal a b) (number 1) (atom a) (atom b) ++
      implies (.equal a b) (number 1) (atom (.ifEq a b yes no)) (atom yes) ++
      implies (.equal a b) (number 0) (atom (.ifEq a b yes no)) (atom no))

variable {r : ℕ} {S : Scene}

/-! ## Every solution has the true value -/

/-- The Chinese remainder theorem, for two consecutive moduli. -/
theorem eq_of_residues {m u v : ℕ} (first : u % m = v % m) (second : u % (m + 1) = v % (m + 1)) (hu : u < m * (m + 1))
    (hv : v < m * (m + 1)) : u = v :=
  ((Nat.modEq_and_modEq_iff_modEq_mul (by simp)).1 ⟨first, second⟩).eq_of_lt_of_lt hu hv

theorem sound {val : Atom → ℕ} {F : Symbol → ℕ → ℕ} (pos : 0 < r) (numbers : ∀ c < range r, val (number c) = c)
    (length : val (.known .length) = S.x.length) (index : val (.known .index) = S.index)
    (tables : ∀ t, ∀ c < range r, F (.table t) c = t.eval r c) (cells : F .memory = memory S.x S.guess) (e : Term)
    (light : e.weight < range r) (holds : ∀ q ∈ equations e, Holds (range r) F val q) : val (atom e) = e.eval S := by
  have lookup {t u v} (h : Holds (range r) F val (.table t, u, v)) : t.eval r (val u) = val v := (tables t _ h.2.1).symm.trans h.1
  induction e with
  | const c => exact numbers c light
  | length => exact length
  | index => exact index
  | load a ih =>
    simp only [equations, List.forall_mem_append, List.forall_mem_cons, Term.weight] at holds light
    rw [Term.eval, ← ih (by omega) holds.1, ← cells]
    exact holds.2.1.1.symm
  | add a b iha ihb =>
    simp only [equations, List.forall_mem_append, List.forall_mem_map, Term.weight] at holds light
    obtain ⟨⟨⟨⟨ha, hb⟩, even⟩, odd⟩, capped⟩ := holds
    have small (e) (mem : e ∈ [a, b, .add a b]) : val (atom e) < r * r := lookup (capped e mem) ▸ Nat.mod_lt _ (Nat.mul_pos pos pos)
    have congruent {odd} (h : ∀ q ∈ congruence a b odd, Holds (range r) F val q) :
        val (atom (.add a b)) % modulus r odd = (val (atom a) + val (atom b)) % modulus r odd := by
      simp only [congruence, List.forall_mem_cons] at h
      obtain ⟨ha, low, hb, high, hc, sum, -⟩ := h
      have low := (lookup low).trans (lookup ha).symm
      have high := (lookup high).trans (lookup hb).symm
      have sum := (lookup hc).trans (lookup sum).symm
      simp only [Fixed.eval] at low high sum
      rw [sum, low, high, ← Nat.add_mod]
    simp only [List.forall_mem_cons] at small
    rw [Term.eval, ← iha (by omega) ha, ← ihb (by omega) hb]
    exact eq_of_residues (m := 2 * r) (congruent even) (congruent odd) (by linarith [small.2.2.1, (r * r).zero_le])
      (by linarith [small.1, small.2.1, (r * r).zero_le])
  | ifEq a b yes no iha ihb ihyes ihno =>
    simp only [equations, implies, List.forall_mem_append, List.forall_mem_cons, Term.weight] at holds light
    obtain ⟨⟨⟨⟨ha, hb⟩, hyes⟩, hno⟩, own⟩ := holds
    obtain ⟨⟨⟨⟨bit, ⟨h₁, -⟩, ⟨h₁', -⟩, -⟩, ⟨h₂, -⟩, ⟨h₂', -⟩, -⟩, ⟨h₃, -⟩, ⟨h₃', -⟩, -⟩, ⟨h₄, -⟩, ⟨h₄', -⟩, -⟩ := own
    have zero := numbers 0 (by omega)
    have one := numbers 1 (Nat.mul_lt_mul'' (a := 1) (b := 1) (by omega) (by omega))
    replace bit : val (.equal a b) % 2 = val (.equal a b) := lookup bit
    rw [Term.eval, ← iha (by omega) ha, ← ihb (by omega) hb, ← ihyes (by omega) hyes, ← ihno (by omega) hno]
    replace bit : val (.equal a b) = 0 ∨ val (.equal a b) = 1 := by omega
    clear * - h₁ h₁' h₂ h₂' h₃ h₃' h₄ h₄' zero one bit
    grind

/-! ## The true values are a solution -/

def trueValue (r : ℕ) (S : Scene) (given : Given → ℕ) : Atom → ℕ
  | .known k => given k
  | .value e => e.eval S
  | .residue e odd => e.eval S % modulus r odd
  | .pair a b odd => a.eval S % modulus r odd + modulus r odd * (b.eval S % modulus r odd)
  | .equal a b => if a.eval S = b.eval S then 1 else 0

def trueFunction (r : ℕ) (cells : ℕ → ℕ) (val : Atom → ℕ) : Symbol → ℕ → ℕ
  | .table t => (t.eval r ·)
  | .memory => cells
  | .implies u _ u' v' => fun c => if c = val u then val u' else val v'

/-- The given values are those of the scene, in which no number is above `N`. -/
structure Faithful (r : ℕ) (S : Scene) (given : Given → ℕ) (N : ℕ) : Prop where
  numbers : ∀ c < range r, given (.const c) = c
  length : given .length = S.x.length
  index : given .index = S.index
  bounded : S.AtMost N

variable {given : Given → ℕ} {N : ℕ}

theorem Faithful.value (h : Faithful r S given N) (e : Term) (light : e.weight * N < r * r) :
    trueValue r S given (atom e) = e.eval S ∧ e.eval S < r * r := by
  have lt := (e.eval_le h.bounded).trans_lt light
  refine ⟨?_, lt⟩
  cases e
  exacts [h.numbers _ (lt.trans_le (Nat.mul_le_mul (by omega) (by omega))), h.length, h.index, rfl, rfl, rfl]

theorem Faithful.complete (h : Faithful r S given N) (e : Term) (light : e.weight * N < r * r) :
    ∀ q ∈ equations e, Holds (range r) (trueFunction r (memory S.x S.guess) (trueValue r S given)) (trueValue r S given) q := by
  have pos : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt light)
  have room : r * r + 1 < range r := by unfold range; linarith [(r * r).zero_le]
  have value := h.value
  induction e with
  | const | length | index => exact List.forall_mem_nil _
  | load a ih =>
    have result := value _ light
    simp only [Term.weight, Nat.add_mul] at light
    have address := value a (by omega)
    simp only [equations, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨ih (by omega), congrArg (memory S.x S.guess) address.1, by dsimp only; omega⟩
  | add a b iha ihb =>
    have hc := value _ light
    simp only [Term.weight, Nat.add_mul] at light
    have ha := value a (by omega)
    have hb := value b (by omega)
    have congruent (odd) : ∀ q ∈ congruence a b odd,
        Holds (range r) (trueFunction r (memory S.x S.guess) (trueValue r S given)) (trueValue r S given) q := by
      have le : modulus r odd ≤ 2 * r + 1 := Nat.add_le_add_left odd.toNat_le _
      have digit (c : ℕ) : c % modulus r odd < modulus r odd := Nat.mod_lt _ (by unfold modulus; omega)
      have residue (c : ℕ) : c % modulus r odd < range r := (digit c).trans_le (le.trans (Nat.le_mul_self _))
      have pair : _ < range r := (Nat.add_mul_lt_mul_of_lt_of_lt (digit (a.eval S)) (digit (b.eval S))).trans_le (Nat.mul_le_mul le le)
      simp only [congruence, List.forall_mem_cons, Holds, ha.1, hb.1, hc.1]
      simp only [trueFunction, trueValue, Fixed.eval, two_digits_mod (digit _), two_digits_div (digit _), residue, pair, ← Nat.add_mod]
      simp only [Term.eval] at hc
      simp
      omega
    simp only [equations, List.forall_mem_append, List.forall_mem_map]
    refine ⟨⟨⟨⟨iha (by omega), ihb (by omega)⟩, congruent _⟩, congruent _⟩, fun e mem => ?_⟩
    have lt : trueValue r S given (atom e) < r * r := by clear * - mem ha hb hc; grind
    exact ⟨Nat.mod_eq_of_lt lt, by dsimp only; omega⟩
  | ifEq a b yes no iha ihb ihyes ihno =>
    have hc := value _ light
    simp only [Term.weight, Nat.add_mul] at light
    have ha := value a (by omega)
    have hb := value b (by omega)
    have hyes := value yes (by omega)
    have hno := value no (by omega)
    rw [equations, List.forall_mem_append]
    refine ⟨by simp only [List.forall_mem_append]; exact ⟨⟨⟨iha (by omega), ihb (by omega)⟩, ihyes (by omega)⟩, ihno (by omega)⟩, ?_⟩
    simp only [implies, List.forall_mem_append, List.forall_mem_cons, Holds, trueFunction, ha.1, hb.1, hc.1, hyes.1, hno.1]
    by_cases eq : a.eval S = b.eval S <;> simp [trueValue, Fixed.eval, h.numbers 0 (by omega), h.numbers 1 (by omega), eq] <;> omega

end RamLinearTime.Gadgets
