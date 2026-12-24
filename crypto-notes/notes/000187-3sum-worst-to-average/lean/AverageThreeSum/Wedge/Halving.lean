import AverageThreeSum.Definitions.Problems
import MerklePuzzles.Cost.Search

/-!
# Finding a solution by halving

We keep three intervals of the list that together contain a solution. A round splits each of them in half and goes on
with three of the six halves. After `log n` rounds the intervals are the three positions of a solution.

The paper halves three separate lists. With one list, the three positions are different without further care.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles

/-- The first element with the property `p`, if there is one. -/
def someWith {K : Type} [Numbered K] (p : K → Prop) : Option K :=
  (first fun i => p (number.symm i)).map fun i => number.symm i

theorem someWith_spec {K : Type} [Numbered K] {p : K → Prop} (h : ∃ k, p k) : ∃ k, someWith p = some k ∧ p k := by
  obtain ⟨k, holds⟩ := h
  unfold someWith
  rcases found : first fun i => p (number.symm i) with _ | i
  · exact (first_eq_none.1 found (number k) (by simpa using holds)).elim
  · exact ⟨_, rfl, (first_eq_some.1 found).1⟩

namespace Halving

/-- The list is divided into intervals whose length is a power of two. These are the numbers of three of them. -/
abbrev Intervals (n : ℕ) : Type := Fin 3 → Fin (n + 1)

/-- For each of three new intervals, which old one it is a half of, and which half. -/
abbrev Choice : Type := Fin 3 → Fin 3 × Fin 2

variable {n e L : ℕ} (solution : Triple n → Prop) {b : Intervals n}

abbrev InOrder (b : Intervals n) : Prop := b 0 ≤ b 1 ∧ b 1 ≤ b 2

/-- The position `u` lies in one of the three intervals, if these have length `2 ^ e`. -/
def Inside (e : ℕ) (b : Intervals n) (u : Fin n) : Prop := ∃ r, u.val / 2 ^ e = (b r).val

/-- The three intervals are in order, and together they contain a solution. -/
def Encloses (e : ℕ) (b : Intervals n) : Prop := InOrder b ∧ ∃ I, solution I ∧ ∀ t, Inside e b (I.val t)

/-- Three of the six halves. -/
def halves (b : Intervals n) (choice : Choice) : Intervals n :=
  fun t => Fin.ofNat (n + 1) (2 * (b (choice t).1).val + (choice t).2.val)

/-- One round: go on with halves of length `2 ^ e` that contain a solution. -/
def narrow (e : ℕ) (b : Intervals n) : Intervals n :=
  (someWith fun choice => Encloses solution e (halves b choice)).elim b (halves b)

/-- The intervals after `t` of `L` rounds. At first, each of them is the whole list. -/
def narrowed (L : ℕ) : ℕ → Intervals n
  | 0 => fun _ => 0
  | t + 1 => narrow solution (L - (t + 1)) (narrowed L t)

/-- Three intervals of length one are a triple. -/
def toTriple (b : Intervals n) : Option (Triple n) :=
  if h : (∀ t, (b t).val < n) ∧ b 0 < b 1 ∧ b 1 < b 2 then some ⟨fun t => ⟨b t, h.1 t⟩, h.2⟩ else none

/-- The result of `L` rounds. -/
def result (L : ℕ) : Option (Triple n) := toTriple (narrowed solution L L)

variable {solution}

/-- A round can go on with the halves in which the three positions of the solution lie. -/
theorem Encloses.exists_halves (h : Encloses solution (e + 1) b) :
    ∃ choice, Encloses solution e (halves b choice) := by
  obtain ⟨-, I, solves, inside⟩ := h
  choose r interval using inside
  let choice : Choice := fun t => (r t, Fin.ofNat 2 ((I.val t).val / 2 ^ e))
  have half (t : Fin 3) : (halves b choice t).val = (I.val t).val / 2 ^ e := by
    simp only [halves, choice, Fin.val_ofNat, ← interval, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((Nat.div_le_self ..).trans (I.val t).2.le))
  refine ⟨choice, ?_, I, solves, fun t => ⟨t, (half t).symm⟩⟩
  simp only [InOrder, Fin.le_def, half]
  exact ⟨Nat.div_le_div_right I.2.1.le, Nat.div_le_div_right I.2.2.le⟩

theorem encloses_narrowed (short : n ≤ 2 ^ L) (solvable : ∃ I, solution I) {t : ℕ} (le : t ≤ L) :
    Encloses solution (L - t) (narrowed solution L t) := by
  induction t with
  | zero =>
    obtain ⟨I, solves⟩ := solvable
    exact ⟨⟨le_rfl, le_rfl⟩, I, solves, fun t => ⟨0, Nat.div_eq_of_lt ((I.val t).2.trans_le short)⟩⟩
  | succ t ih =>
    rw [show L - t = L - (t + 1) + 1 by omega] at ih
    obtain ⟨choice, found, encloses⟩ := someWith_spec (ih (by omega)).exists_halves
    simpa only [narrowed, narrow, found, Option.elim_some] using encloses

/-- Three single positions that are in order and contain a solution are that solution. -/
theorem Encloses.toTriple_solves (h : Encloses solution 0 b) : ∃ I ∈ toTriple b, solution I := by
  obtain ⟨⟨_, _⟩, I, solves, inside⟩ := h
  have among (t : Fin 3) : (I.val t).val = b 0 ∨ (I.val t).val = b 1 ∨ (I.val t).val = b 2 := by
    simpa [Inside, Fin.exists_fin_succ] using inside t
  have increasing := I.2
  have := among 0
  have := among 1
  have := among 2
  have same : ∀ t, (b t).val = I.val t := fun | 0 | 1 | 2 => by omega
  refine ⟨I, (dite_eq_left ⟨fun t => same t ▸ (I.val t).2, by omega⟩).trans ?_, solves⟩
  exact congrArg some (Subtype.ext (funext fun t => Fin.ext (same t)))

/-- If there is a solution, then halving finds one. -/
theorem result_solves (short : n ≤ 2 ^ L) (solvable : ∃ I, solution I) : ∃ I ∈ result solution L, solution I :=
  Encloses.toTriple_solves (Nat.sub_self L ▸ encloses_narrowed short solvable le_rfl)

end Halving
end AverageThreeSum
