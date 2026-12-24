import TensorIsomorphism.Basic.Fields
import TensorIsomorphism.Definitions.ThreeLadders

/-!
# The schedule of the ladder of tensors

There are `n² + n` formats, and the schedule goes round them in a cycle, with one Drop in each turn. The *place* of a
format counts the levels since that Drop. Level `0` has the place `n - 1`.
-/

noncomputable section
namespace TensorIsomorphism.Schedule

variable {F : GF} {n : ℕ} {f : Format}

/-- The move from the format `f` contains a Drop. -/
abbrev DropsAt (n : ℕ) (f : Format) : Prop := f.n₁ ≤ n ∧ 2 * n ≤ f.n₂

/-- The number of Drops above level `j`. -/
def drops (n j : ℕ) : ℕ := (j + n - 1) / (n ^ 2 + n)

/-- Each new row takes `n` levels, and each plain Cut takes one. -/
def place (n : ℕ) (f : Format) : ℕ := n * (f.n₂ - n) + (2 * n - 1 - f.n₁)

/-- The format that has the place `p`. -/
def formatAt (n p : ℕ) : Format := ⟨2 * n - 1 - p % n, n + p / n, n⟩

/-! ## One step -/

theorem place_lt (mem : f ∈ formats n) : place n f < n ^ 2 + n := by
  obtain ⟨_, _, _, _, columns⟩ := mem
  have := Nat.mul_le_mul_left n (show f.n₂ - n ≤ n by omega)
  rw [place, sq]
  omega

theorem formatAt_place (mem : f ∈ formats n) : formatAt n (place n f) = f := by
  obtain ⟨n₁, n₂, n₃⟩ := f
  obtain ⟨_, _, _, _, _⟩ : n ≤ n₁ ∧ n₁ < 2 * n ∧ n ≤ n₂ ∧ n₂ ≤ 2 * n ∧ n₃ = n := mem
  have lt : 2 * n - 1 - n₁ < n := by omega
  simp only [formatAt, place, Nat.mul_add_mod, Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.mod_eq_of_lt lt,
    Nat.div_eq_of_lt lt, Format.mk.injEq]
  omega

theorem next_format (mem : f ∈ formats n) : (tensorStep F n f).1 =
    if n < f.n₁ then ⟨f.n₁ - 1, f.n₂, n⟩ else if f.n₂ < 2 * n then ⟨2 * n - 1, f.n₂ + 1, n⟩ else ⟨2 * n - 1, n, n⟩ := by
  obtain ⟨_, _, _, _, columns⟩ := mem
  unfold tensorStep
  split_ifs <;> simp only [Format.mk.injEq, true_and] <;> omega

theorem next_mem (mem : f ∈ formats n) : (tensorStep F n f).1 ∈ formats n := by
  rw [next_format mem]
  obtain ⟨_, _, _, _, columns⟩ := mem
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> dsimp only <;> omega

/-- The place goes up by one, except that a Drop takes it back to zero. -/
theorem place_next (mem : f ∈ formats n) :
    place n f + 1 = (n ^ 2 + n) * (if DropsAt n f then 1 else 0) + place n (tensorStep F n f).1 := by
  rw [next_format mem]
  obtain ⟨_, _, _, _, columns⟩ := mem
  by_cases cuts : n < f.n₁
  · simp only [place, ite_eq_left cuts, ite_eq_right (show ¬DropsAt n f by unfold DropsAt; omega)]
    omega
  by_cases rows : f.n₂ < 2 * n
  · simp only [place, ite_eq_right cuts, ite_eq_left rows, ite_eq_right (show ¬DropsAt n f by unfold DropsAt; omega),
      show f.n₂ + 1 - n = f.n₂ - n + 1 by omega, Nat.mul_add]
    omega
  · simp only [place, ite_eq_right cuts, ite_eq_right rows, ite_eq_left (show DropsAt n f by unfold DropsAt; omega),
      show f.n₂ - n = n by omega, Nat.sub_self, sq]
    omega

/-! ## All levels -/

variable (F) (pos : 1 ≤ n)
include pos

theorem format_mem : ∀ j, tensorFormat F n j ∈ formats n
  | 0 => ⟨le_rfl, show n < 2 * n by omega, le_rfl, show n ≤ 2 * n by omega, rfl⟩
  | j + 1 => next_mem (format_mem j)

private theorem advance {j : ℕ} (h : j + n - 1 = (n ^ 2 + n) * drops n j + place n (tensorFormat F n j)) :
    drops n (j + 1) = drops n j + (if DropsAt n (tensorFormat F n j) then 1 else 0) ∧
      (j + 1 + n - 1) % (n ^ 2 + n) = place n (tensorFormat F n (j + 1)) := by
  have step : _ = _ + place n (tensorFormat F n (j + 1)) := place_next (format_mem F pos j)
  refine (Nat.div_mod_unique (by omega)).2 ⟨?_, place_lt (format_mem F pos _)⟩
  rw [Nat.mul_add]
  omega

theorem place_format : ∀ j, place n (tensorFormat F n j) = (j + n - 1) % (n ^ 2 + n)
  | 0 => by rw [Nat.mod_eq_of_lt (by omega)]; simp only [place, tensorFormat, Nat.sub_self]; omega
  | j + 1 => (advance F pos (by rw [place_format j, drops, Nat.div_add_mod])).2.symm

theorem drops_succ (j : ℕ) : drops n (j + 1) = drops n j + if DropsAt n (tensorFormat F n j) then 1 else 0 :=
  (advance F pos (by rw [place_format F pos j, drops, Nat.div_add_mod])).1

theorem drops_zero : drops n 0 = 0 := Nat.div_eq_of_lt (by omega)

/-- The ladder ends just after the `n`-th Drop. -/
theorem drops_length : drops n (tensorLadder F n).L = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Nat.div_eq_of_eq_mul_left (by omega) ?_
  show m * ((m + 1) ^ 2 + (m + 1)) + (m + 1) ^ 2 + 1 + m = _
  ring

theorem format_eq (j : ℕ) : tensorFormat F n j = formatAt n ((j + n - 1) % (n ^ 2 + n)) := by
  rw [← place_format F pos, formatAt_place (format_mem F pos j)]

/-- Every format occurs in the first pass. -/
theorem exists_level (mem : f ∈ formats n) : ∃ j ∈ Set.Icc 1 (n ^ 2 + n), tensorFormat F n j = f := by
  have lt := place_lt mem
  simp only [format_eq F pos]
  by_cases late : n ≤ place n f
  · exact ⟨place n f - n + 1, ⟨by omega, by omega⟩, by
      rw [show place n f - n + 1 + n - 1 = place n f by omega, Nat.mod_eq_of_lt lt, formatAt_place mem]⟩
  · exact ⟨place n f + n ^ 2 + 1, ⟨by omega, by omega⟩, by
      rw [show place n f + n ^ 2 + 1 + n - 1 = place n f + (n ^ 2 + n) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt lt,
        formatAt_place mem]⟩

omit pos in
/-- For `n = 0` the ladder is of no use, but its formats can still be computed. -/
theorem format_of_zero : ∀ j, tensorFormat F 0 j = ⟨0, 0, min j 1⟩
  | 0 => rfl
  | j + 1 => by rw [tensorFormat, format_of_zero j]; exact congrArg (Format.mk 0 0) (show min j 1 - 1 + 1 = _ by omega)

end TensorIsomorphism.Schedule
