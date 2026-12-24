import Mathlib
import Shared.Complexity.Definitions.CounterMachine

/-!
# Counter machines (Section 4)

A machine with two counters is described by its rules `(q, op, q')`, and its counters are packed into the one integer
`N = 2^n₁ 3^n₂`. An operation then becomes a condition modulo 6 and a constant ratio.
-/

namespace MatrixMortality

open Complexity Relation

/-! ## Operations -/

/-- The six operations on two counters. -/
inductive Op | inc₁ | inc₂ | dec₁ | dec₂ | zero₁ | zero₂
deriving DecidableEq

instance : Fintype Op := derive_fintype% _

/-- The operation applies to the counters `c`, and changes them to `c'`. -/
inductive Op.Acts : Op → (c c' : ℕ × ℕ) → Prop
  | inc₁ (x y) : Acts .inc₁ (x, y) (x + 1, y)
  | inc₂ (x y) : Acts .inc₂ (x, y) (x, y + 1)
  | dec₁ (x y) : Acts .dec₁ (x + 1, y) (x, y)
  | dec₂ (x y) : Acts .dec₂ (x, y + 1) (x, y)
  | zero₁ (y) : Acts .zero₁ (0, y) (0, y)
  | zero₂ (x) : Acts .zero₂ (x, 0) (x, 0)

/-- The condition of an operation in the table (4.1). -/
def Op.Condition : Op → ℕ → Prop
  | inc₁, _ | inc₂, _ => True
  | dec₁, N => 2 ∣ N
  | dec₂, N => 3 ∣ N
  | zero₁, N => ¬2 ∣ N
  | zero₂, N => ¬3 ∣ N

/-- `b = ρ a`, where `ρ` is the ratio of the operation in the table (4.1). -/
def Op.Ratio : Op → (a b : ℕ) → Prop
  | inc₁, a, b => b = 2 * a
  | inc₂, a, b => b = 3 * a
  | dec₁, a, b => 2 * b = a
  | dec₂, a, b => 3 * b = a
  | zero₁, a, b | zero₂, a, b => b = a

/-- The counters as one integer. Its multiples `pack c * w` with `w` prime to 6 are said to represent `c`. -/
def pack (c : ℕ × ℕ) : ℕ := 2 ^ c.1 * 3 ^ c.2

variable {op : Op} {c c' : ℕ × ℕ}

theorem pack_pos (c : ℕ × ℕ) : 0 < pack c := by unfold pack; positivity

theorem pack_succ_left (x y : ℕ) : pack (x + 1, y) = 2 * pack (x, y) := by simp only [pack]; ring

theorem pack_succ_right (x y : ℕ) : pack (x, y + 1) = 3 * pack (x, y) := by simp only [pack]; ring

theorem eq_zero_of_pack_eq_one (h : pack c = 1) : c = (0, 0) := by
  rcases c with ⟨_ | x, _ | y⟩ <;> simp only [pack_succ_left, pack_succ_right] at h ⊢ <;> omega

theorem Op.Condition.congr {a b : ℕ} (h : op.Condition a) (same : a % 6 = b % 6) : op.Condition b := by
  cases op <;> simp only [Op.Condition] at h ⊢ <;> omega

theorem Op.Acts.ratio (h : op.Acts c c') : op.Ratio (pack c) (pack c') := by
  cases h <;> simp only [Op.Ratio, pack_succ_left, pack_succ_right]

theorem Op.Ratio.unique {a b b' : ℕ} (h : op.Ratio a b) (h' : op.Ratio a b') : b = b' := by
  cases op <;> simp only [Op.Ratio] at h h' <;> omega

/-- An operation applies if and only if its condition holds for a number that represents the counters. -/
theorem Op.condition_iff {w : ℕ} (hw : Nat.Coprime 6 w) : op.Condition (pack c * w) ↔ ∃ c', op.Acts c c' := by
  obtain ⟨x, y⟩ := c
  have two (x y) : 2 ∣ pack (x, y) * w ↔ x ≠ 0 := by
    cases x with
    | zero =>
      simpa [pack] using Nat.prime_two.coprime_iff_not_dvd.1
        ((Nat.Coprime.pow_right y (by decide : Nat.Coprime 2 3)).mul_right (hw.coprime_dvd_left (by decide)))
    | succ x => simp [pack_succ_left, mul_assoc]
  have three (x y) : 3 ∣ pack (x, y) * w ↔ y ≠ 0 := by
    cases y with
    | zero =>
      simpa [pack] using Nat.prime_three.coprime_iff_not_dvd.1
        ((Nat.Coprime.pow_right x (by decide : Nat.Coprime 3 2)).mul_right (hw.coprime_dvd_left (by decide)))
    | succ y => simp [pack_succ_right, mul_assoc]
  constructor
  · cases op <;> simp only [Op.Condition, two, three, not_not] <;> intro h
    · exact ⟨_, .inc₁ x y⟩
    · exact ⟨_, .inc₂ x y⟩
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      exact ⟨_, .dec₁ x y⟩
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      exact ⟨_, .dec₂ x y⟩
    · exact h ▸ ⟨_, .zero₁ y⟩
    · exact h ▸ ⟨_, .zero₂ x⟩
  · rintro ⟨c', h⟩
    cases h <;> simp [Op.Condition, two, three]

/-! ## Rules -/

/-- The states of a machine. The halting state is `none`. -/
abbrev State (M : CounterMachine 2) : Type := Option (Fin M.states)

/-- A triple `(q, op, q')`, in which `q` is not the halting state. -/
structure Rule (M : CounterMachine 2) where
  src : Fin M.states
  op : Op
  dst : State M
deriving Fintype

variable {M : CounterMachine 2} {r : Rule M} {n : ℕ}

/-- The one or two rules that start at the state `q`. -/
def rulesAt (M : CounterMachine 2) (q : Fin M.states) : List (Rule M) :=
  match M.instr q with
  | .inc 0 next => [⟨q, .inc₁, next⟩]
  | .inc 1 next => [⟨q, .inc₂, next⟩]
  | .dec 0 next ifZero => [⟨q, .dec₁, next⟩, ⟨q, .zero₁, ifZero⟩]
  | .dec 1 next ifZero => [⟨q, .dec₂, next⟩, ⟨q, .zero₂, ifZero⟩]

/-- The rules of the machine. -/
def rules (M : CounterMachine 2) : List (Rule M) := (List.finRange M.states).flatMap (rulesAt M)

theorem src_of_mem_rulesAt {q : Fin M.states} (h : r ∈ rulesAt M q) : r.src = q := by
  unfold rulesAt at h
  split at h <;> grind

theorem mem_rules : r ∈ rules M ↔ r ∈ rulesAt M r.src := by
  simp only [rules, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨fun ⟨q, h⟩ => src_of_mem_rulesAt h ▸ h, fun h => ⟨_, h⟩⟩

/-- One rule is applied to a state and the counters. -/
inductive Step (M : CounterMachine 2) : State M × ℕ × ℕ → State M × ℕ × ℕ → Prop
  | rule {r : Rule M} {c c' : ℕ × ℕ} : r ∈ rules M → r.op.Acts c c' → Step M (some r.src, c) (r.dst, c')

/-- On input `n`, the rules lead to the state `q` with the counters `c`. -/
def Reaches (M : CounterMachine 2) (n : ℕ) (q : State M) (c : ℕ × ℕ) : Prop :=
  ReflTransGen (Step M) (some M.start, n, 0) (q, c)

/-- A configuration, with its counters as a pair. -/
private def view (x : M.Config) : State M × ℕ × ℕ := (x.1, x.2 0, x.2 1)

/-- Until the machine halts, exactly one rule applies, and it makes the machine's step. -/
private theorem step_iff {q : Fin M.states} {c : Fin 2 → ℕ} {y : State M × ℕ × ℕ} :
    Step M (some q, c 0, c 1) y ↔ y = view (M.step (some q, c)) := by
  have unfolded (c) : Step M (some q, c) y ↔ ∃ r ∈ rulesAt M q, r.op.Acts c y.2 ∧ r.dst = y.1 := by
    constructor
    · rintro ⟨hr, acts⟩
      exact ⟨_, mem_rules.1 hr, acts, rfl⟩
    · obtain ⟨q', c'⟩ := y
      rintro ⟨r, hr, acts, rfl⟩
      obtain rfl := src_of_mem_rulesAt hr
      exact .rule (mem_rules.2 hr) acts
  obtain ⟨q', x', y'⟩ := y
  simp only [unfolded, rulesAt, CounterMachine.step]
  split <;> rename_i instr <;> simp [instr, view, CounterMachine.Instr.exec] <;>
    cases c 0 <;> cases c 1 <;> grind [Op.Acts]

private theorem reaches_run (t : ℕ) : ReflTransGen (Step M) (some M.start, n, 0) (view (M.run n t)) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rw [CounterMachine.run]
    generalize M.run n t = x at ih
    rcases x with ⟨_ | q, c⟩
    exacts [ih, ih.tail (step_iff.2 rfl)]

private theorem exists_run {x : State M × ℕ × ℕ} (h : ReflTransGen (Step M) (some M.start, n, 0) x) :
    ∃ t, x = view (M.run n t) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ step ih =>
    obtain ⟨t, rfl⟩ := ih
    use t + 1
    rw [CounterMachine.run]
    generalize M.run n t = x at step
    rcases x with ⟨_ | q, c⟩
    · cases step
    · exact step_iff.1 step

theorem reaches_of_haltsWith {c : Fin 2 → ℕ} (h : M.HaltsWith n c) : Reaches M n none (c 0, c 1) := by
  obtain ⟨t, h⟩ := h
  have := reaches_run (M := M) (n := n) t
  rwa [h] at this

theorem Reaches.halts (h : Reaches M n none c) : M.Halts n := by
  obtain ⟨t, h⟩ := exists_run h
  exact ⟨_, t, Prod.ext (congrArg Prod.fst h).symm rfl⟩

end MatrixMortality
