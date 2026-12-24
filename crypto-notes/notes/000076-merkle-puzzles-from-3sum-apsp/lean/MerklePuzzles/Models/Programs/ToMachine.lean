import MerklePuzzles.Models.Programs.Lists

/-!
# From a routine to a program

The program reads its input into an array, tosses the coins, runs the routine, and prints the result. A slightly larger
exponent absorbs the logarithmic factors in its time.
-/

noncomputable section
namespace MerklePuzzles.Programs
open Complexity Words Filter

variable [Scale] {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {a b : ℝ} {r : ℕ → ℕ}

/-- What a program is given. -/
structure Input (X : ℕ → Type) where
  N : ℕ
  x : X N

/-- The list that it reads. -/
def Input.list (i : Input X) : List ℕ := i.N :: scale i.N :: cells i.x

instance : WordRAM.Stored (Input X) := .comap Input.list

/-- Some coins, together with their number. -/
abbrev Tosses : Type := Σ r, BitString r

/-- A sampler of the shared library gives a machine. -/
theorem exists_machine {T : ℕ → ℕ} {μ : Input X → Law (List ℕ)} (h : WordRAM.Samples (fun i : Input X => T i.N) μ)
    (grows : Grows T a) (reads : ∀ N, Written.length (X N) + 2 ≤ T N)
    (writes : ∀ i, ∀ y ∈ (μ i).support, y.length ≤ T i.N) (lt : a < b) :
    ∃ M : WordRAM.Machine, ∀ᶠ N in atTop, ∀ x,
      M.OutputsLaw (N :: scale N :: cells x) (μ ⟨N, x⟩) ⌊(scale N : ℝ) ^ b⌋₊ := by
  obtain ⟨k, poly⟩ := exists_le_pow grows.poly
  obtain ⟨M, c, runs⟩ := WordRAM.Samples.exists_machine (input := Input.list) h
    (fun i => le_trans (by simp [Input.list]) (reads i.N)) writes
    ⟨k + 1, fun i => poly _ _ (by rw [Input.list, scale_input]; omega)⟩
  have log : Small fun N => (max (Written.length (X N) + 2) (scale N) + 2).log2 :=
    small_log2 ((Poly.infer fun N => T N + scale N + 2).of_le fun N => by have := reads N; omega)
  have time : Grows (fun N => (T N + 1) * ((max (Written.length (X N) + 2) (scale N) + 2).log2 + 1) ^ c) a :=
    have := grows.nonneg
    .infer
  refine ⟨M, (time.le b lt).mono fun N le x => (runs ⟨N, x⟩ _ ?_).1⟩
  rw [Input.list, scale_input]
  exact Nat.le_floor le

/-- Toss `r` coins, and apply `g` to them and the input. -/
theorem Timed.tossing {g : ℕ → List ℕ × Tosses → List ℕ} (hg : Timed a g) (hr : Limit r a) :
    ∃ T, Grows T a ∧ WordRAM.Samples (fun i : Input X => T i.N) fun i =>
      (unif (BitString (r i.N))).map fun coins => g i.N (cells i.x, ⟨_, coins⟩) := by
  obtain ⟨_, grows, enough, hg⟩ := hg.covering hr.grows
  obtain ⟨T, grows, le, hr⟩ := (hr.timed.mono grows.nonneg).covering grows
  have list : WordRAM.Fast (fun i : Input X => T i.N) Input.list := WordRAM.Fast.self.same
  have length : WordRAM.Fast (fun i : Input X => T i.N) fun i => Length.mk i.N :=
    ((list.headD (.const 0)).pair (list.tail.headD (.const 0))).same
  have input : WordRAM.Fast (fun i : Input X => T i.N) fun i => cells i.x := list.tail.tail
  have count : WordRAM.Fast (fun i : Input X => T i.N) fun i => r i.N :=
    hr.call (fun i : Input X => (Length.mk i.N, ())) (length.pair .unit) fun _ => le_rfl
  refine ⟨T, grows, (WordRAM.Samples.unifArray count .coin fun _ => (enough _).trans (le _)).map ?_⟩
  exact hg.call (fun p : Σ i : Input X, BitString (r i.N) => (Length.mk p.1.N, cells p.1.x, ⟨r p.1.N, p.2⟩))
    (length.weaken.pair (input.weaken.pair (count.weaken.sigmaMk .var))) fun _ => le _

/-- Laying out the input and the coins as a routine expects them. -/
theorem exists_layout (hX : Limit (fun N => Written.length (X N)) a) (hr : Limit r a) :
    ∃ layout : ℕ → List ℕ × Tosses → Words, Timed a layout ∧
      ∀ N (x : X N) (coins : BitString (r N)), layout N (cells x, ⟨_, coins⟩) = withCoins (wires x) coins := by
  have arrays := ((Timed.ofList hX).after fun p : List ℕ × Tosses => p.1).withInput.map fun p => (p.2, p.1.2)
  have merge := Timed.take ((hX.add hr).add (hX.add hr)) (fun _ (p : Words × Tosses) => interleave p.1 (ofBits p.2.2))
    (.instant (by unfold interleave ofBits; fast))
  refine ⟨_, merge.comp arrays, fun N x coins => ?_⟩
  dsimp only
  rw [List.take_of_length_le (length_cells x).le, ofList_cells]
  exact take_withCoins (wires x) coins (by omega)

/-- **A routine of the model is a program.** -/
theorem inTime_of_routine {A : ∀ N, X N → Law (Y N)} {F : Routine} (hX : Limit (fun N => Written.length (X N)) a)
    (hY : Limit (fun N => Written.length (Y N)) a) (hr : Limit r a) (hF : Timed a F) (lt : a < b)
    (realizes : ∀ᶠ N in atTop, ∀ x,
      (law fun coins : BitString (r N) => F N (withCoins (wires x) coins)) = (A N x).map fun y => ofBits (wires y)) :
    InTime scale A fun N => (scale N : ℝ) ^ b := by
  obtain ⟨layout, timed, laidOut⟩ := exists_layout hX hr
  obtain ⟨T, grows, samples⟩ := ((Timed.toList hY).comp (hF.comp timed)).tossing (X := X) hr
  -- Allow time for reading and printing.
  have time : Grows (fun N => T N + (Written.length (X N) + Written.length (Y N) + 2)) a :=
    have := hX.grows
    have := hY.grows
    have := grows.nonneg
    .infer
  obtain ⟨M, runs⟩ := exists_machine (samples.mono fun _ => Nat.le_add_right ..) time (fun N => by omega)
    (fun i y printed => by
      obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 printed
      rw [length_toList]
      omega) lt
  refine ⟨M, ?_⟩
  filter_upwards [runs, realizes] with N runs realizes x
  have printed := congrArg (Law.map · (toList (Written.length (Y N)))) (realizes x)
  simp only [law, Law.map_map, toList_wires] at printed
  simpa only [laidOut, printed] using runs x

end MerklePuzzles.Programs
