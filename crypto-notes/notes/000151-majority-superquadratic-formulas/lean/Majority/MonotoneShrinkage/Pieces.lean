import Majority.Background.MonotoneSize
import Majority.Background.Segments

/-!
# Splitting a formula into pieces

A piece is a formula with a hole. We describe it by the subformulas that hang from the path to the hole, so that
`path π f` is the result of putting `f` into the hole of `π`. A whole formula F is the piece F ∨ (hole), with 0 in the
hole.
-/

namespace Majority.Pieces
open Complexity Finset

variable {ι : Type}

/-- **Definition 7.2.** -/
abbrev Piece (ι : Type) := List (Member ι)

/-- The number of leaves, not counting the hole. -/
def size (π : Piece ι) : ℕ := (π.map (·.formula.size)).sum

/-- No variable of the piece is negated. -/
def IsMonotone (π : Piece ι) : Prop := ∀ m ∈ π, m.formula.IsMonotone

theorem path_nil (f : BoolFn ι) : path [] f = f := rfl

theorem path_formula (F : DeMorganFormula ι) : path [⟨true, F⟩] (fun _ => false) = F.eval := by
  simp [path_cons, path_nil, gate_true]

theorem IsMonotone.monotone {π : Piece ι} (h : IsMonotone π) {f : BoolFn ι} (hf : Monotone f) : Monotone (path π f) := by
  induction π with
  | nil => exact hf
  | cons m π ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    exact path_cons m π f ▸ monotone_gate _ (monotone_of_isMonotone first) (ih rest)

theorem IsMonotone.Lmon_le [Fintype ι] [DecidableEq ι] {π : Piece ι} (h : IsMonotone π) (b : Bool) :
    Lmon (path π fun _ => b) ≤ size π := by
  induction π with
  | nil => exact (Lmon_const b).le
  | cons m π ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    rw [path_cons]
    exact (Lmon_gate_le _ (monotone_of_isMonotone first) (IsMonotone.monotone rest monotone_const)).trans
      (Nat.add_le_add (Lmon_le_size first) (ih rest))

/-- The piece `π` is put together from five parts, each used once. Three of them make a formula that hangs from the path
between the other two. -/
structure Splits (π : Piece ι) (part : Fin 5 → Piece ι) : Prop where
  isMonotone : ∀ k, IsMonotone (part k)
  sum_size : ∑ k, size (part k) = size π
  path_eq : ∃ c, ∀ f, path π f =
    path (part 0) (gate c (path (part 1) (path (part 2) (path (part 3) fun _ => false))) (path (part 4) f))

variable {h : ℕ}

/-- Walk down to the lowest gate of size greater than `h`. Its children are `D` and `E`, and `B` is the piece above
it. -/
private theorem exists_lowest_gate (h_pos : 0 < h) {F : DeMorganFormula ι} (mono : F.IsMonotone) (large : h < F.size) :
    ∃ (B : Piece ι) (c : Bool) (D E : DeMorganFormula ι), (IsMonotone B ∧ D.IsMonotone ∧ E.IsMonotone) ∧
      F.eval = path B (gate c D.eval E.eval) ∧ size B + D.size + E.size = F.size ∧
      D.size ≤ h ∧ E.size ≤ h ∧ h < D.size + E.size := by
  let P (f : BoolFn ι) (s : ℕ) : Prop := h < s → ∃ (B : Piece ι) (c : Bool) (D E : DeMorganFormula ι),
    (IsMonotone B ∧ D.IsMonotone ∧ E.IsMonotone) ∧ f = path B (gate c D.eval E.eval) ∧ size B + D.size + E.size = s ∧
    D.size ≤ h ∧ E.size ≤ h ∧ h < D.size + E.size
  have descend (c) {F G : DeMorganFormula ι} (mono : F.IsMonotone) (ih : P G.eval G.size) (large : h < G.size) :
      P (gate c F.eval G.eval) (F.size + G.size) := fun _ => by
    obtain ⟨B, c', D, E, ⟨monoB, monoDE⟩, eval, sum, sizes⟩ := ih large
    exact ⟨⟨c, F⟩ :: B, c', D, E, ⟨List.forall_mem_cons.2 ⟨mono, monoB⟩, monoDE⟩, by rw [path_cons, eval],
      show F.size + size B + _ + _ = _ by omega, sizes⟩
  have step (c) {F G : DeMorganFormula ι} (monoF : F.IsMonotone) (monoG : G.IsMonotone) (hF : P F.eval F.size)
      (hG : P G.eval G.size) : P (gate c F.eval G.eval) (F.size + G.size) := by
    obtain largeG | smallG := lt_or_ge h G.size
    · exact descend c monoF hG largeG
    obtain largeF | smallF := lt_or_ge h F.size
    · rw [gate_comm, add_comm]; exact descend c monoG hF largeF
    exact fun large => ⟨[], c, F, G, ⟨nofun, monoF, monoG⟩, rfl, by simp [size], smallF, smallG, large⟩
  suffices found : P F.eval F.size from found large
  clear large
  induction F with
  | const | lit => exact fun large => absurd large (by simp only [DeMorganFormula.size]; omega)
  | and F G hF hG => have := step false mono.1 mono.2 (hF mono.1) (hG mono.2); rwa [gate_false] at this
  | or F G hF hG => have := step true mono.1 mono.2 (hF mono.1) (hG mono.2); rwa [gate_true] at this

/-- A formula of size at most 2h is made of three pieces of size at most `h`. -/
private theorem split_formula (h_pos : 0 < h) {F : DeMorganFormula ι} (mono : F.IsMonotone) (small : F.size ≤ 2 * h) :
    ∃ B D E : Piece ι, (IsMonotone B ∧ IsMonotone D ∧ IsMonotone E) ∧ (size B ≤ h ∧ size D ≤ h ∧ size E ≤ h) ∧
      size B + size D + size E = F.size ∧ F.eval = path B (path D (path E fun _ => false)) := by
  obtain large | small := lt_or_ge h F.size
  · obtain ⟨B, c, D, E, mono, eval, sum, hD, hE, large⟩ := exists_lowest_gate h_pos mono large
    exact ⟨B, [⟨c, D⟩], [⟨true, E⟩], by simpa [IsMonotone] using mono, ⟨by omega, hD, hE⟩, sum,
      by rw [path_formula, path_cons, path_nil, eval]⟩
  · exact ⟨[], [], [⟨true, F⟩], by simpa [IsMonotone], by simpa [size], by simp [size], (path_formula F).symm⟩

private theorem exists_middle_member {π : Piece ι} (large : h < size π) :
    ∃ A m G, π = A ++ m :: G ∧ size G ≤ h ∧ h < m.formula.size + size G := by
  induction π with
  | nil => cases large
  | cons m π ih =>
    obtain large' | small := lt_or_ge h (size π)
    · obtain ⟨A, m', G, rfl, sizes⟩ := ih large'
      exact ⟨m :: A, m', G, rfl, sizes⟩
    · exact ⟨[], m, π, rfl, small, large⟩

/-- **Lemma 7.3.** A piece splits into five pieces of half the size. -/
theorem exists_splits {π : Piece ι} (mono : IsMonotone π) (large : h < size π) (small : size π ≤ 2 * h) :
    ∃ part, Splits π part ∧ ∀ k, size (part k) ≤ h := by
  obtain ⟨A, m, G, rfl, hG, middle⟩ := exists_middle_member large
  obtain ⟨monoA, rest⟩ := List.forall_mem_append.1 mono
  obtain ⟨monoF, monoG⟩ := List.forall_mem_cons.1 rest
  have total : size (A ++ m :: G) = size A + (m.formula.size + size G) := by simp [size]
  obtain ⟨B, D, E, ⟨monoB, monoD, monoE⟩, ⟨hB, hD, hE⟩, sum, eval⟩ := split_formula (h := h) (by omega) monoF (by omega)
  refine ⟨![A, B, D, E, G], ⟨fun k => ?_, ?_, m.label, fun f => ?_⟩, fun k => ?_⟩
  · fin_cases k
    exacts [monoA, monoB, monoD, monoE, monoG]
  · simp only [Fin.sum_univ_five, Matrix.cons_val]
    omega
  · exact (decisionList_append A _ f).trans (congrArg (path A) ((path_cons m G f).trans (by rw [eval]; rfl)))
  · fin_cases k
    exacts [show size A ≤ h by omega, hB, hD, hE, hG]

end Majority.Pieces
