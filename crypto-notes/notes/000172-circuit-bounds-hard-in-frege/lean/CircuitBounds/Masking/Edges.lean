import CircuitBounds.Masking.Rounds
/-!
# Moving a value without knowing where it is

A value is hidden in a row of decoys, at a pointer that is the sum of `q` shares. Along an edge of the circuit it moves to a
new pointer and gets new decoys, and neither pointer is ever computed. The row is held as a sum of rows `Vⱼ`, and the noise
that refreshes the decoys as a sum of rows `Wⱼ`. Round `l` shifts all of them, using only the shares of index `l`, and adds
masks that cancel in the sums. For symmetry there is also a row `W₀`, which the paper omits.
-/
namespace CircuitBounds.Masking
variable {q : ℕ} {P : Type} [AddCommGroup P] [DecidableEq P]

/-- The row with `value` at the pointer. Each decoy is named by its distance from the pointer. -/
def hide (pointer : P) (value : Bool) (decoys : P → Bool) (σ : P) : Bool :=
  if σ = pointer then value else decoys (σ - pointer)

/-- The lane `(j, false)` carries the row `Vⱼ`, and `(j, true)` carries `Wⱼ`. The rows `V₀` and `W₀` have no index. -/
abbrev Lane (q : ℕ) := Option (Fin q) × Bool

/-- The lane of `V₀`, the only row that depends on the true value. -/
def Lane.main : Lane q := (none, false)

/-- All that an edge is given, apart from the true value. It is determined by the keys and the input. -/
structure Edge (q : ℕ) (P : Type) where
  sourceShare : Fin q → P
  targetShare : Fin q → P
  oldDecoys : P → Bool
  /-- The pseudorandom rows that are added to the decoys, one for each index. -/
  noise : Fin q → P → Bool
  /-- The pseudorandom rows from which the masks of each round are made. -/
  pad : Fin q → Lane q → P → Bool

namespace Edge
variable (E E' : Edge q P) (y : Bool)

/-! ## The computation -/

def sourcePointer : P := ∑ l, E.sourceShare l

def pointer : P := ∑ l, E.targetShare l

/-- At first `V₀` is the row of the source, and `Wⱼ` is the noise of index `j` with a 0 in position 0. -/
def start : Lane q → P → Bool
  | (none, false) => hide E.sourcePointer y E.oldDecoys
  | (some j, true) => hide 0 0 (E.noise j)
  | _ => fun _ => 0

/-- The rows `Vⱼ` move from the old pointer to the new one, and the rows `Wⱼ` from 0 to the new one. -/
def shift (lane : Lane q) (l : Fin q) : P := (if lane.2 then 0 else E.sourceShare l) - E.targetShare l

/-- In round `l` each row is masked by its own pad, except that the row of index `l` is masked by all the others. -/
def padsOf (l : Fin q) (j : Option (Fin q)) : Finset (Option (Fin q)) := if j = some l then Finset.univ.erase j else {j}

def mask (lane : Lane q) (l : Fin q) (σ : P) : Bool := ∑ j ∈ padsOf l lane.1, E.pad l (j, lane.2) σ

/-- The row in a lane after `t` rounds, if the true value is `y`. -/
def row (lane : Lane q) (t : ℕ) : P → Bool := rounds (E.start y lane) (E.shift lane) (E.mask lane) t

/-- The row `Vⱼ + Wⱼ` after the last round. -/
def part (j : Option (Fin q)) (σ : P) : Bool := E.row y (j, false) q σ + E.row y (j, true) q σ

/-- The row `A_e` that the edge delivers. -/
def result (σ : P) : Bool := ∑ j, E.part y j σ

def newDecoys (δ : P) : Bool := E.oldDecoys δ + ∑ l, E.noise l δ

/-! ## It does what it should -/

omit [AddCommGroup P] [DecidableEq P] in
theorem masks_cancel (b : Bool) (l : Fin q) (σ : P) : ∑ j, E.mask (j, b) l σ = 0 := by
  have others : ∑ j ∈ Finset.univ.erase (some l), E.mask (j, b) l σ = E.mask (some l, b) l σ := by
    rw [mask, padsOf, ite_eq_left rfl]
    exact Finset.sum_congr rfl fun j mem => by simp [mask, padsOf, Finset.ne_of_mem_erase mem]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (some l)), others, BooleanRing.add_self]

/-- So the sum of the `Vⱼ`, and the sum of the `Wⱼ`, are only shifted. -/
theorem sum_rows (b : Bool) (σ : P) :
    ∑ j, E.row y (j, b) q σ = ∑ j, E.start y (j, b) (σ + ∑ l, E.shift (none, b) l) := by
  have same (j) : E.shift (j, b) = E.shift (none, b) := rfl
  have cancel : ∑ j, ∑ l, E.mask (j, b) l (σ + shiftAfter (E.shift (none, b)) l) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ => E.masks_cancel b l _
  rw [← add_zero (∑ j, E.start y (j, b) _), ← cancel, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [row, rounds_all, same j]

/-- **Equation (11.1).** The edge delivers the true value at the new pointer, among new decoys. -/
theorem result_eq (σ : P) : E.result y σ = hide E.pointer y E.newDecoys σ := by
  have moveValue : σ + ∑ l, E.shift (none, false) l = E.sourcePointer + (σ - E.pointer) := by
    simp only [shift, Bool.false_eq_true, ite_false, Finset.sum_sub_distrib, sourcePointer, pointer]
    abel
  have moveNoise : σ + ∑ l, E.shift (none, true) l = σ - E.pointer := by
    simp [shift, pointer, sub_eq_add_neg]
  simp only [result, part, Finset.sum_add_distrib, sum_rows, moveValue, moveNoise]
  by_cases atPointer : σ = E.pointer <;> simp [Fintype.sum_option, start, hide, newDecoys, sub_eq_zero, atPointer]

/-- Only `V₀` depends on the true value, -/
theorem row_of_ne_main {lane : Lane q} (ne : lane ≠ .main) (t : ℕ) : E.row y lane t = E.row false lane t := by
  have same : E.start y lane = E.start false lane := by
    rcases lane with ⟨_ | j, _ | _⟩
    exacts [(ne rfl).elim, rfl, rfl, rfl]
  rw [row, same, row]

/-- and so it differs from the result by a constant. -/
theorem main_sub_result (σ : P) : E.row y .main q σ - E.result y σ = E.row false .main q σ - E.result false σ := by
  have others (j : Fin q) : E.part y (some j) σ = E.part false (some j) σ := by
    rw [part, part, E.row_of_ne_main y (by simp [Lane.main]), E.row_of_ne_main y (by simp [Lane.main])]
  simp only [result, Fintype.sum_option, others]
  simp only [part, Lane.main, E.row_of_ne_main y (lane := (none, true)) (by simp [Lane.main])]
  abel

/-! ## What can be seen without the index `i` -/

/-- The tag of a position (Definition 11.3) holds the last entries of the lanes that avoid `i`, with `V₀ + A_e` in place of
`V₀`. In the two places that are left over it holds the pads that round `i` does not use. -/
def tag (i : Fin q) (σ : P) (lane : Lane q) : Bool :=
  if lane.1 = some i then E.pad i lane (σ + shiftAfter (E.shift lane) i)
  else E.row false lane q σ - if lane = .main then E.result false σ else 0

theorem row_eq_tag {i : Fin q} {lane : Lane q} (avoids : lane.1 ≠ some i) (σ : P) :
    E.row y lane q σ = E.tag i σ lane + if lane = .main then E.result y σ else 0 := by
  rw [tag, ite_eq_right avoids]
  split
  next main => rw [main, ← E.main_sub_result y, sub_add_cancel]
  next other => rw [E.row_of_ne_main y other, sub_add_cancel]

/-- The tag and the result give every `Vⱼ + Wⱼ`, even for `j = i`. -/
theorem exists_parts_of_tag (i : Fin q) : ∃ ψ : (Lane q → Bool) → Bool → Option (Fin q) → Bool,
    ∀ (E : Edge q P) y σ j, E.part y j σ = ψ (E.tag i σ) (E.result y σ) j := by
  let entry (tag : Lane q → Bool) (result : Bool) (lane : Lane q) := tag lane + if lane = .main then result else 0
  let seen (tag result j) := entry tag result (j, false) + entry tag result (j, true)
  refine ⟨fun tag result j => if j = some i then result - ∑ j ∈ Finset.univ.erase (some i), seen tag result j
    else seen tag result j, fun E y σ j => ?_⟩
  have others (j) (ne : j ≠ some i) : E.part y j σ = seen (E.tag i σ) (E.result y σ) j :=
    congrArg₂ (· + ·) (E.row_eq_tag y ne σ) (E.row_eq_tag y ne σ)
  dsimp only
  split
  next own =>
    rw [← Finset.sum_congr rfl fun j mem => others j (Finset.ne_of_mem_erase mem), own, eq_sub_iff_add_eq]
    exact Finset.add_sum_erase _ (E.part y · σ) (Finset.mem_univ _)
  next ne => exact others j ne

/-- The two edges differ only in the noise and the pads of index `i`. -/
structure SameBut (i : Fin q) : Prop where
  sourceShare : E'.sourceShare = E.sourceShare
  targetShare : E'.targetShare = E.targetShare
  oldDecoys : E'.oldDecoys = E.oldDecoys
  noise : ∀ l ≠ i, E'.noise l = E.noise l
  pad : ∀ l ≠ i, E'.pad l = E.pad l

variable {E E'} {i : Fin q}

omit [AddCommGroup P] [DecidableEq P] in
theorem SameBut.newDecoys_eq_iff (same : E.SameBut E' i) (δ : P) :
    E'.newDecoys δ = E.newDecoys δ ↔ E'.noise i δ = E.noise i δ := by
  rw [newDecoys, newDecoys, same.oldDecoys, add_right_inj]
  exact Finset.sum_eq_sum_iff_single (Finset.mem_univ i) fun l _ ne => congrFun (same.noise l ne) δ

/-- The triangular system of **Lemma 11.5**: a new decoy amounts to one bit of the noise of index `i`, and given the decoy,
each bit of the tag amounts to one bit of a pad of index `i`. -/
theorem SameBut.tag_eq_iff (same : E.SameBut E' i) {σ : P}
    (decoy : E'.newDecoys (σ - E.pointer) = E.newDecoys (σ - E.pointer)) (lane : Lane q) :
    E'.tag i σ lane = E.tag i σ lane ↔
      E'.pad i lane (σ + shiftAfter (E.shift lane) i) = E.pad i lane (σ + shiftAfter (E.shift lane) i) := by
  have shifts : E'.shift lane = E.shift lane := by unfold shift; rw [same.sourceShare, same.targetShare]
  by_cases own : lane.1 = some i
  · rw [tag, tag, ite_eq_left own, ite_eq_left own, shifts]
  have results : E'.result false σ = E.result false σ := by
    rw [result_eq, result_eq, show E'.pointer = E.pointer by rw [pointer, same.targetShare, pointer], hide, hide, decoy]
  have starts : E'.start false lane = E.start false lane := by
    rcases lane with ⟨_ | j, _ | _⟩ <;> simp only [start, sourcePointer, same.sourceShare, same.oldDecoys]
    rw [same.noise j (by simpa using own)]
  rw [tag, tag, ite_eq_right own, ite_eq_right own, results, sub_left_inj, row, row, rounds_all, rounds_all, starts, shifts,
    add_right_inj, Finset.sum_eq_sum_iff_single (Finset.mem_univ i) fun l _ ne => by rw [mask, mask, same.pad l ne]]
  simp [mask, padsOf, own]

end Edge
end CircuitBounds.Masking
