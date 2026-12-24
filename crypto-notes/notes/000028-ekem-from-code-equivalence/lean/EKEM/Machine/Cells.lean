import EKEM.Machine.Blocks
import EKEM.Background.Strings

/-! # Setting cells

One piece of program has to work in many situations `p : P`, so a memory here is a function of the situation. Nothing is
assumed about the old contents of a cell, because the attacker may come to the same query many times. -/

noncomputable section
namespace EKEM.Machine
open Shared.Quantum

variable {P Array Qubit ι : Type}

/-- The cells of some arrays. -/
def cells (arrays : ι → Array) : Set (Cell Array) := {c | ∃ i, arrays i = c.1}

/-- A table is kept in an array, or (`none`) is the input of the program. -/
def contents (place : Option Array) (input : ℕ → Bool) (M : Memory Array) : ℕ → Bool :=
  place.elim input fun a i => M (a, i)

/-- The instruction that reads a table. -/
def fetch (place : Option Array) (address : Register Array) (c : Cell Array) : Step Array Qubit :=
  place.elim (.input address c) fun a => .load a address c

theorem Changes.contents {arrays : ι → Array} {M M' : Memory Array} (h : Changes (cells arrays) M M')
    {place : Option Array} (apart : ∀ i, place ≠ some (arrays i)) (input : ℕ → Bool) :
    contents place input M' = contents place input M := by
  cases place with
  | none => rfl
  | some a => exact funext fun k => h (a, k) fun ⟨i, eq⟩ => apart i (congrArg some eq.symm)

/-- The hash function and the input in each situation. -/
structure Setting (P Qubit : Type) where
  hash : P → Hash
  input : P → ℕ → Bool

variable [Fintype Qubit] [DecidableEq Qubit] (E : Setting P Qubit)

/-- `t` classical instructions, which write only to `D`, turn the memory `m` into `m'`. -/
def Updates (t : ℕ) (D : Set (Cell Array)) (m m' : P → Memory Array) : Prop :=
  ∃ act, Block t D act (fun _ _ _ (ψ : Ket (Qubit → Bool)) => ψ) ∧ ∀ p, act (E.hash p) (E.input p) (m p) = m' p

/-- `t` instructions put the bit `v` in the cell `c`. -/
def Sets (t : ℕ) (m : P → Memory Array) (c : Cell Array) (v : P → Bool) : Prop :=
  ∃ m', Updates E t {c} m m' ∧ ∀ p, m' p c = v p

variable {E} {s t : ℕ} {D D' : Set (Cell Array)} {m m' m'' : P → Memory Array} {c : Cell Array} {v v' : P → Bool}

namespace Updates

theorem refl : Updates E t D m m := ⟨_, .skip, fun _ => rfl⟩

theorem mono (h : Updates E s D m m') (le : s ≤ t) (sub : D ⊆ D') : Updates E t D' m m' :=
  h.imp fun _ h => ⟨h.1.mono le sub, h.2⟩

theorem trans : Updates E s D m m' → Updates E t D m' m'' → Updates E (s + t) D m m''
  | ⟨_, h, eq⟩, ⟨_, h', eq'⟩ => ⟨_, h.seq h', fun p => (congrArg _ (eq p)).trans (eq' p)⟩

theorem changes (h : Updates E t D m m') (p : P) : Changes D (m p) (m' p) :=
  let ⟨_, h, eq⟩ := h
  eq p ▸ h.changes _ _ _

theorem hash (question answer : Register Array) (ha : question.length ≤ 2 * maxQuery)
    (hb : answer.length ≤ 2 * maxQuery) :
    Updates E (solverSteps (.query false question.length answer.length)) {c | c.1 = answer.array} m
      fun p => answer.write (E.hash p (question.read (m p))) (m p) :=
  ⟨_, Block.step (.hash question answer) trivial (by rintro _ _ _ ⟨⟩; exact ⟨ha, hb⟩)
    fun _ _ _ _ hc => ite_eq_right fun h => hc h.1, fun _ => rfl⟩

end Updates

namespace Sets

theorem step (o : Step Array Qubit) (value : ∀ p y, o.effect (E.input p) y (m p) c = v p)
    (changes : ∀ input y M, ∀ d ≠ c, o.effect input y M d = M d := by intros; simp [Instr.effect, *])
    (det : Deterministic o := by trivial) (elementary : o.operation = .elementary := by rfl)
    (classical : ∀ H ψ, o.act H false ψ = ψ := by intros; rfl) : Sets E 1 m c v := by
  have block := Block.step (D := {c}) o det (fits_of_elementary elementary) changes
  simp only [classical, price, elementary] at block
  exact ⟨_, ⟨_, block, fun _ => rfl⟩, fun p => value p _⟩

theorem andThen (h : Sets E s m c v)
    (next : ∀ m', (∀ p, Changes {c} (m p) (m' p)) → (∀ p, m' p c = v p) → Sets E t m' c v') : Sets E (s + t) m c v' :=
  let ⟨m', first, value⟩ := h
  (next m' first.changes value).imp fun _ h => ⟨first.trans h.1, h.2⟩

theorem fetch (place : Option Array) (r : Register Array)
    (h : ∀ p, contents place (E.input p) (m p) (r.address (m p)) = v p) : Sets E 1 m c v := by
  cases place with
  | none => exact step (.input r c) fun p _ => by simpa [Instr.effect, contents] using h p
  | some a => exact step (.load a r c) fun p _ => by simpa [Instr.effect, contents] using h p

/-- The first cell of an array is copied by one load. -/
theorem load (a : Array) (h : ∀ p, m p (a, 0) = v p) : Sets E 1 m c v := fetch (some a) ⟨a, 0, 0⟩ h

theorem clear : Sets E 1 m c fun _ => false := step (.cnot c c) (by simp [Instr.effect])

theorem one : Sets E 2 m c fun _ => true := clear.andThen fun _ _ h => step (.not c) (by simp [Instr.effect, h])

theorem copy (a : Cell Array) (ne : a ≠ c) (h : ∀ p, m p a = v p) : Sets E 2 m c v :=
  clear.andThen fun _ same zero => step (.cnot a c) fun p _ => by simp [Instr.effect, zero, same p a ne, h]

theorem products {k : ℕ} (a b : Fin k → Cell Array) (ha : ∀ i, a i ≠ c) (hb : ∀ i, b i ≠ c) :
    Sets E (k + 1) m c fun p => ∑ i, (if m p (a i) then 1 else 0) * (if m p (b i) then 1 else 0) = (1 : ZMod 2) := by
  induction k with
  | zero => exact clear
  | succ k ih =>
    refine (ih _ _ (fun i => ha i.succ) fun i => hb i.succ).andThen fun _ same value =>
      step (.toffoli (a 0) (b 0) c) fun p _ => ?_
    have add : ∀ (x : ZMod 2) (y z : Bool),
        (decide (x = 1) ^^ (y && z)) = decide ((if y then 1 else 0) * (if z then 1 else 0) + x = 1) := by decide
    simp only [Instr.effect, Function.update_self, value, same p _ (ha 0), same p _ (hb 0), add]
    rw [Fin.sum_univ_succ]

end Sets

/-- Set many cells, each to a value that does not depend on the others. -/
theorem Updates.fill [Fintype ι] {dst : ι → Cell Array} (inj : dst.Injective) {v : P → ι → Bool}
    (h : ∀ i m', (∀ p, Changes (Set.range dst) (m p) (m' p)) → Sets E t m' (dst i) (v · i)) :
    ∃ m', Updates E (Fintype.card ι * t) (Set.range dst) m m' ∧ ∀ p i, m' p (dst i) = v p i := by
  classical
  suffices ∀ I : Finset ι, ∃ m', Updates E (I.card * t) (Set.range dst) m m' ∧ ∀ p, ∀ i ∈ I, m' p (dst i) = v p i by
    simpa using this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨m, .refl, by simp⟩
  | insert i I hi ih =>
    obtain ⟨m', first, old⟩ := ih
    obtain ⟨m'', second, new⟩ := h i m' first.changes
    refine ⟨m'', ?_, fun p j hj => ?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
      exact first.trans (second.mono le_rfl (by simp))
    · rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [new p, (second.changes p _ fun eq => hi (inj eq ▸ hj)).trans (old p j hj)]

end EKEM.Machine
