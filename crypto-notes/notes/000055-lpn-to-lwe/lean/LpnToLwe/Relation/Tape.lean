import LpnToLwe.Relation.Machine
import LpnToLwe.Relation.Stacks

/-!
# The columns along a run add up

The memory of the machine is a tape of `g` words, and a step takes two passes. The first applies the rule when it comes
to the right word, and the second goes back. Every state has a mask, and every possible move has a column, which is the
mask before the move minus the mask after it. Along a run the masks cancel, except for the first and the last.
-/

noncomputable section
namespace LpnToLwe.Relation
open Complexity Cryptography Finset

variable {G Col K Pub : Type} [AddCommGroup G] {d b g T : ℕ}

/-- The words of the tape. -/
def words (σ : Fin g × Fin b → F2) (n : ℕ) : Str b := if h : n < g then fun i => σ (⟨n, h⟩, i) else 0

/-- The move `j` of a pass. A flag in the control state says that the rule has been applied. -/
def move (I : Rule K (Fin g × Fin b) Pub) (pub : Pub → F2) (forward : Bool) (j : ℕ) (q : K × Bool) (v : Str b) :
    (K × Bool) × Str b :=
  if forward ∧ q.2 = false ∧ j + (I.register q.1).1.val + 1 = g then
    Prod.map (·, true) (Function.update v (I.register q.1).2) (I.act pub q.1 (v (I.register q.1).2))
  else (q, v)

/-- A mask for each step, direction, move, control state and pair of nodes. -/
abbrev Masks (K G : Type) (d b : ℕ) : Type := ℕ → Bool → ℕ → K × Bool → Fin d × Str b → Fin d × Str b → G

variable [NeZero d] (T) (μ : Masks K G d b) (exit : K → Fin d × Str b → G)

/-- The mask before the step `t`. After the last step it is `exit`. -/
def before (t : ℕ) (k : K) (a : Fin d × Str b) : G := if t < T then μ t true 0 (k, false) 0 a else exit k a

variable (g) in
/-- The mask after `j` moves of a pass. When the pass ends, the two stacks exchange their roles. -/
def after (t : ℕ) (forward : Bool) (j : ℕ) (q : K × Bool) (a₁ a₂ : Fin d × Str b) : G :=
  if j < g then μ t forward j q a₁ a₂ else if forward then μ t false 0 q 0 a₁ else before T μ exit (t + 1) q.1 a₁

variable (key : Tables d (Str b)) (rules : ℕ → Rule K (Fin g × Fin b) Pub) (pub : Pub → F2)

/-- The mask after a move that reads the word `v`, which was written in the pass `age`. -/
def outcome (age : ℕ) (v : Str b) (t : ℕ) (forward : Bool) (j : ℕ) (q : K × Bool) (a₁ a₂ : Fin d × Str b) : G :=
  pull key (age + 1) (move (rules t) pub forward j q v).2
    (after g T μ exit t forward (j + 1) (move (rules t) pub forward j q v).1 · a₂) a₁

/-- A move depends on at most one public bit. -/
theorem outcome_public (age v t forward j q a₁ a₂) : (outcome T μ exit key rules · age v t forward j q a₁ a₂) ∈
    affineIn (Set.range fun i (pub : Pub → F2) => pub i) G := by
  cases h : (rules t).publicBit q.1 with
  | none =>
    simpa only [outcome, move, Rule.act, h, Option.elim] using
      affineIn.const (outcome T μ exit key rules 0 age v t forward j q a₁ a₂)
  | some i =>
    simpa only [outcome, move, Rule.act, h, Option.elim] using
      affineIn.of_bit (Set.mem_range_self (f := fun i (pub : Pub → F2) => pub i) i)
        fun β => outcome T μ exit key rules (fun _ => β) age v t forward j q a₁ a₂

/-- Every move in one of the first `passes` passes has its column. -/
def HasColumns (col : Col → G) (passes : ℕ) : Prop := ∀ age < passes, ∀ t < T, ∀ j < g, ∀ v forward q a₁ a₂,
  Leads col 1 (pull key age v (μ t forward j q a₁) a₂) (outcome T μ exit key rules pub age v t forward j q a₁ a₂)

variable {T μ exit key rules pub} {col : Col → G} {passes age : ℕ}

/-- One step of the machine. -/
theorem HasColumns.step [NeZero g] (h : HasColumns T μ exit key rules pub col passes) {t : ℕ} (ht : t < T)
    (young : age + 2 ≤ passes) (s : K × (Fin g × Fin b → F2)) :
    Leads col (g * d ^ g + g * d ^ g) (stack key age (words s.2) g (before T μ exit t s.1))
      (stack key (age + 2) (words ((rules t).apply pub s).2) g
        (before T μ exit (t + 1) ((rules t).apply pub s).1)) := by
  set s' := (rules t).apply pub s
  set cell := ((rules t).register s.1).1
  let control (j : ℕ) := if j + cell.val < g then (s.1, false) else (s'.1, true)
  have moves (j n) (total : j + n + 1 = g) :
      move (rules t) pub true j (control j) (words s.2 n) = (control (j + 1), words s'.2 n) := by
    obtain rfl | other := eq_or_ne n cell.val
    · simp only [control, ite_eq_left (by omega : j + cell.val < g), ite_eq_right (by omega : ¬j + 1 + cell.val < g)]
      rw [move, ite_eq_left ⟨rfl, rfl, total⟩, words, words, dite_eq_left cell.2, dite_eq_left cell.2]
      exact Prod.ext rfl (funext fun i => by simp [s', cell, Rule.apply, Function.update_apply, Prod.ext_iff])
    have same : words s'.2 n = words s.2 n := by
      unfold words
      split_ifs
      exacts [funext fun i => Function.update_of_ne (fun e => other (congrArg (·.1.val) e)) _ _, rfl]
    rw [same, show control (j + 1) = control j from if_congr (by omega) rfl rfl]
    refine ite_eq_right ?_
    by_cases ahead : j + cell.val < g <;> simp only [control, ahead, ite_true, ite_false]
    exacts [fun e => other (by have : j + cell.val + 1 = g := e.2.2; omega), by simp]
  have forth := Leads.pass (col := col) (key := key) (age := age) (g := g) (σ := words s.2)
    (σ' := fun j => words s'.2 (g - (j + 1))) (fun j => after g T μ exit t true j (control j)) fun j n total a₁ a₂ => by
      have := h age (by omega) t ht j (by omega) (words s.2 n) true (control j) a₁ a₂
      rw [outcome, moves j n total] at this
      simpa only [show g - (j + 1) = n by omega, pull, after, ite_eq_left (by omega : j < g)] using this
  have back := Leads.pass (col := col) (key := key) (age := age + 1) (g := g) (σ := fun j => words s'.2 (g - (j + 1)))
    (σ' := words s'.2) (fun j => after g T μ exit t false j (s'.1, true)) fun j n total a₁ a₂ => by
      have := h (age + 1) young t ht j (by omega) (words s'.2 j) false (s'.1, true) a₁ a₂
      rw [outcome, move, ite_eq_right (by simp)] at this
      simpa only [show g - (n + 1) = j by omega, pull, after, ite_eq_left (by omega : j < g)] using this
  rw [show after g T μ exit t true 0 (control 0) 0 = before T μ exit t s.1 by
      ext; simp [after, before, control, NeZero.pos g, ht],
    show (after g T μ exit t true g (control g) · 0) = after g T μ exit t false 0 (s'.1, true) 0 by
      ext; simp [after, control, NeZero.pos g]] at forth
  simpa [after] using forth.trans back

/-- A whole run. -/
theorem HasColumns.run [NeZero g] (h : HasColumns T μ exit key rules pub col passes) (young : age + 2 * T ≤ passes)
    (s : K × (Fin g × Fin b → F2)) :
    Leads col (T * (g * d ^ g + g * d ^ g)) (stack key age (words s.2) g (before T μ exit 0 s.1))
      (stack key (age + 2 * T) (words (Rule.run rules pub s T).2) g (exit (Rule.run rules pub s T).1)) := by
  rw [show exit _ = before T μ exit T (Rule.run rules pub s T).1 from funext fun _ => (ite_eq_right (lt_irrefl T)).symm]
  exact Leads.chain (fun t => stack key (age + 2 * t) (words (Rule.run rules pub s t).2) g
    (before T μ exit t (Rule.run rules pub s t).1)) fun t ht => h.step ht (by omega) _

end LpnToLwe.Relation
