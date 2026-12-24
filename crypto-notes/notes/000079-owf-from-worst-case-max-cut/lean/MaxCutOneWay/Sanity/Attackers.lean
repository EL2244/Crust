import MaxCutOneWay.Cuts.Security
import MerklePuzzles.Models.Programs

/-!
# Every circuit and every program is an attacker

The statements describe an attacker by the distribution of the input that it proposes. No circuit is left out, because
every string of the right length is an input. A program may print something else, and is covered by one that cuts or
pads what it prints.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter
open Complexity.WordRAM (Machine)

section
variable {X Y : Type} [Written X] [Written Y] [AllBits X]

/-- Any randomized circuit with the right numbers of input and output wires carries out some algorithm. -/
theorem inSize_of_circuit {C : BitString (Written.length Y) → Law (BitString (Written.length X))} {S : ℝ}
    (small : HasRandomCirc C ⌊S⌋₊) : InSize (fun y : Y => (C (wires y)).map (ofWires X)) S :=
  ⟨C, small, fun y => Law.ext' fun φ => by simp only [Law.ex_map, wires_ofWires]⟩

variable (X) in
/-- Any list of words can be read as a string of the right length. -/
def ofCells (output : List ℕ) : X := ofWires X fun i => output.getD i 0 = 1

theorem ofCells_cells (x : X) : ofCells X (cells x) = x := by
  have : (fun i : Fin (Written.length X) => decide ((cells x).getD i 0 = 1)) = wires x := funext fun i => by
    simp [cells, wires]
  rw [ofCells, this, ofWires_wires]

end

section
variable [Scale] {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] [∀ N, AllBits (X N)] {a b : ℝ}

/-- What a program has printed after `T` steps. -/
def printedBy (M : Machine) (input : List ℕ) (T : ℝ) : Law (List ℕ) :=
  M.program.outputLaw (M.wordLength input) input ⌊T⌋₊

open Programs in
/-- Any larger exponent leaves time to run the program and to read what it has printed. -/
theorem inTime_ofCells (M : Machine) (hY : Limit (fun N => Written.length (Y N)) a)
    (hX : Limit (fun N => Written.length (X N)) a) (nonneg : 0 ≤ a) (lt : a < b)
    (halts : ∀ᶠ N in atTop, ∀ y : Y N, M.HaltsWithin (N :: scale N :: cells y) ⌊(scale N : ℝ) ^ a⌋₊) :
    InTime scale (fun N (y : Y N) => (printedBy M (N :: scale N :: cells y) ((scale N : ℝ) ^ a)).map (ofCells (X N)))
      fun N => (scale N : ℝ) ^ b := by
  obtain ⟨c, lower, upper⟩ := exists_between lt
  let _ := programs
  obtain ⟨t, param, grows, enough⟩ := exists_param_between nonneg lower
  have ht : Limit t c := KnownLength.limit ⟨param.runs, grows⟩
  have hX := hX.mono lower.le
  have hY := hY.mono lower.le
  have hr := (ht.mul (hY.wordLength M)).mono (add_zero c).le
  have bits := Timed.take hX (fun _ (x : Words) i => if x i = 1 then 1 else 0) (.instant (by fast))
  have timed := bits.comp ((Timed.ofList hX).comp (Timed.simulate M hY ht))
  refine inTime_of_routine hY hX hr timed upper ?_
  filter_upwards [halts] with N halts y
  have later : M.OutputsLaw _ _ (t N) :=
    Complexity.WordRAM.Machine.OutputsLaw.mono ⟨halts y, rfl⟩ (Nat.floor_le_of_le (enough N).2)
  have output := (law_simulate M N y).trans later.2
  have array := congrArg (Law.map · fun l => Words.ofBits (wires (ofCells (X N) l))) output
  simp only [law, Law.map_map] at array
  simp only [printedBy, Law.map_map]
  refine Eq.trans (congrArg law (funext fun coins => funext fun i => ?_)) array
  by_cases h : i < Written.length (X N) <;> simp [Words.take, Words.ofBits, ofCells, Programs.ofList, h]
  split_ifs <;> simp_all

end

set_option synthInstance.maxSize 4096 in
open Exponential in
/-- So the conclusion of Theorem 1.1 holds for every program that halts in time, whatever it may print. -/
theorem OneWayForPrograms.whatever_is_printed {σ : ℚ} {C : ℕ} (nonneg : 0 ≤ σ) (le_one : σ ≤ 1) (C_pos : 0 < C)
    {ε' ε : ℝ} (secure : OneWayForPrograms (2 ^ ·) (cutFunction σ C) (exponential ε)) (pos : 0 ≤ ε') (lt : ε' < ε)
    (M : Machine)
    (halts : ∀ᶠ N in atTop, ∀ y : Fin (cutParameters σ C N).copies → (cutParameters σ C N).Puzzle,
      M.HaltsWithin (N :: 2 ^ N :: cells y) ⌊exponential ε' N⌋₊) :
    ∀ᶠ N in atTop, ((unif _).ex fun z =>
      (printedBy M (N :: 2 ^ N :: cells (cutFunction σ C N z)) (exponential ε' N)).pr fun output =>
        ∃ z', output = cells z' ∧ cutFunction σ C N z' = cutFunction σ C N z) < 1 / exponential ε N := by
  let _ := programs
  have : CutConstants σ C := ⟨nonneg, le_one, C_pos⟩
  have sizes := cutParameters.sizes σ C
  have inputs := (Parameters.passable_input _ sizes.vertices (mul_zero 2).le).readable.known.limit.mono pos
  have outputs := (Parameters.passable_output _ sizes.vertices (mul_zero 2).le).readable.known.limit.mono pos
  have fast := inTime_ofCells M outputs inputs pos lt (by simp only [scale_rpow]; exact halts)
  simp only [scale_rpow] at fast
  refine (secure _ fast).mono fun N small => lt_of_le_of_lt (Law.ex_mono _ fun z => Law.pr_mono _ ?_) small
  rintro _ ⟨z', rfl, same⟩
  exact (congrArg _ (ofCells_cells z')).trans same

end MaxCutOneWay
