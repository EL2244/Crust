import SatTimeSpace.HidingTheInput.Composition.Segments
/-!
# Replaying segments without the input (Lemma 8.4)

For each segment, guess how it starts and the hidden bits that it reads. Then it can be replayed
without X, and the guessed bits are compared with X afterwards.
-/
namespace SatTimeSpace.Hiding

variable {α : Type} [Enc α] (M : Machine α) (x r : α → ℕ)

/-- What is guessed for a segment: its first configuration, the blocks whose hidden bit it reads as
1, its last configuration, and all blocks whose hidden bit it reads. -/
abbrev Row := (Tree × Bool) × List ℕ × Tree × List ℕ

/-- A bound on the size of a row. -/
def rowSize (p : α) : ℕ := 2 * M.size p + 2 * (readLimit M p * (2 * x p + 1)) + 5

/-- The second half of the row is the value of the paper's function J on the first half. This does
not depend on X. -/
def Replays (p : α × List ℕ) (row : Row) : Prop :=
  sz ((row.1.1, row.2.1), row.2.2) ≤ rowSize M x p.1 ∧
    (hiddenStep M x r p fun i => decide (i ∈ row.2.1))^[2 ^ r p.1] (row.1.1, []) = row.2.2

/-- The next row starts where this one ends, and the guessed bits are those of `X`. -/
def Consistent (S : ℕ) (X : ℕ → Bool) (row next : Row) : Prop :=
  next.1 = (row.2.2.1, row.1.2 || decide (S ≤ row.2.2.2.length)) ∧
    ∀ i ∈ row.2.2.2, (i ∈ row.2.1 ↔ X i = true)

/-- The right guess for the segment that starts in `C`. -/
def trueRow (p : α × List ℕ) (X : ℕ → Bool) (C : Tree × Bool) : Row :=
  letI result := (hiddenStep M x r p X)^[2 ^ r p.1] (C.1, [])
  (C, result.2.filter X, result)

variable {M x r} {p : α × List ℕ} {X : ℕ → Bool} {C : Tree × Bool}

theorem trueRow_replays (fits : sz C.1 ≤ M.size p.1) :
    sz (trueRow M x r p X C) ≤ rowSize M x p.1 ∧ Replays M x r p (trueRow M x r p X C) := by
  obtain ⟨last, few, short⟩ := hiddenStep_short M x r p X (2 ^ r p.1) C.1
  have read := sz_numbers few short
  have ones := sz_numbers ((List.length_filter_le X _).trans few)
    fun i mem => short i (List.mem_filter.1 mem).1
  have flag := sz_bool C.2
  have pair : ∀ {β γ : Type} [Enc β] [Enc γ] (z : β × γ), sz z = sz z.1 + sz z.2 + 1 := fun _ => rfl
  refine ⟨?_, ?_, depends_on_reads _ _ fun i mem => Bool.eq_iff_iff.2 ?_⟩
  · simp only [trueRow, rowSize, pair]; omega
  · simp only [trueRow, rowSize, pair]; omega
  · exact decide_eq_true_iff.trans (List.mem_filter.trans (and_iff_right mem))

/-- Any guess that passes both checks gives the right next configuration. -/
theorem Replays.segment_eq {row next : Row} (replays : Replays M x r p row)
    (consistent : Consistent (readLimit M p.1) X row next) : segment M x r p X row.1 = next.1 := by
  have same : (hiddenStep M x r p X)^[2 ^ r p.1] (row.1.1, []) = row.2.2 :=
    (depends_on_reads _ _ fun i mem => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact (consistent.2 i (replays.2 ▸ mem)).symm).trans replays.2
  simp only [segment, runOrAbandon, same, consistent.1]

variable (M x r p X) in
/-- 2^k segments lead from `C` to `D` if and only if some array of rows passes the checks. -/
theorem segments_iff (k : ℕ) (D : Tree × Bool) (fits : sz C.1 ≤ M.size p.1) :
    (segment M x r p X)^[2 ^ k] C = D ↔
      ∃ B : BitArray, B.logLength = rowDepth k (rowSize M x p.1) ∧
        letI row : ℕ → Row := B.row (rowSize M x p.1)
        (((row 0).1 = C ∧ (row (2 ^ k)).1 = D) ∧
          ∀ j < 2 ^ k, Consistent (readLimit M p.1) X (row j) (row (j + 1))) ∧
        ∀ j < 2 ^ k, Replays M x r p (row j) := by
  constructor
  · intro leads
    have right := fun j => trueRow_replays (x := x) (r := r) (X := X) (segments_fit M x r p X j fits)
    have := Nat.two_pow_pos k
    obtain ⟨B, length, rows⟩ := BitArray.exists_rows
      (fun j => trueRow M x r p X ((segment M x r p X)^[j] C)) k _ (2 ^ k + 1)
      (by rw [Nat.pow_succ]; omega) fun j _ => (right j).1
    refine ⟨B, length, ⟨⟨by rw [rows 0 (by omega)]; rfl, by rw [rows _ (by omega)]; exact leads⟩,
      fun j hj => ?_⟩, fun j hj => ?_⟩
    · rw [rows j (by omega), rows (j + 1) (by omega), Function.iterate_succ_apply']
      exact ⟨rfl, fun i mem => List.mem_filter.trans (and_iff_right mem)⟩
    · rw [rows j (by omega)]
      exact (right j).2
  · intro ⟨B, _, ⟨⟨first, last⟩, consistent⟩, replays⟩
    rw [← first, ← last]
    exact iterate_of_chain (r := fun j => (B.row (rowSize M x p.1) j : Row).1)
      (fun j hj => (replays j hj).segment_eq (consistent j hj)) _ le_rfl

end SatTimeSpace.Hiding
