import MerklePuzzles.Cost.Computes
import MerklePuzzles.Definitions.Problems
import MerklePuzzles.Models.Reading

/-!
# Solving a problem in a model

An algorithm on arrays of words gives an algorithm that reads and writes bits, as the statements require. Conversely, an
attacker on bits can be called by a reduction. Each reduction ends by showing that its problem is `Solvable`.
-/

noncomputable section
namespace MerklePuzzles
open Filter

theorem word_bitString {m : ℕ} (s : BitString m) : word s = Words.ofBits s :=
  calc word s = word fun i : Fin m => (s i).toNat := rfl
    _ = word fun i : Fin m => Words.ofBits s i := by simp [Words.ofBits]
    _ = Words.ofBits s := (word_array ..).trans (Words.take_eq_self fun _ h => dite_eq_right (not_lt.2 h))

theorem word_withCoins {m r : ℕ} (s : BitString m) (coins : BitString r) : word (s, coins) = Words.withCoins s coins :=
  congrArg₂ Words.interleave (word_bitString s) (word_bitString coins)

variable [Scale] [Model] {X Y U V : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)]
  [∀ N, Stored (U N)] [∀ N, Stored (V N)] {a b s t : ℝ} {good : Filter ℕ}

/-! ## From words to bits -/

/-- A fast map of the bits of the input and of fair coins is an algorithm on bits. -/
theorem Realized.of_fast {r : ℕ → ℕ} (coins : KnownLength r a) (g : ∀ N, Spelled (X N) × BitString (r N) → Y N)
    (h : Fast a fun N p => wires (g N p)) : Realized a fun N x => law fun coins => g N (⟨x⟩, coins) := by
  obtain ⟨F, runs, spec⟩ := h.routine
  refine ⟨r, F, coins, runs, .of_forall fun N x => ?_⟩
  simp only [law, Law.map_map]
  refine congrArg _ (funext fun coins => ?_)
  rw [← word_withCoins, ← word_bitString]
  exact spec N (⟨x⟩, coins)

/-- A sampler, between a fast reading of the input and a fast writing of the answer, is within a negligible distance of
an algorithm on bits. -/
theorem Samples.realized_through {A : ∀ N, U N → Law (V N)} {read : ∀ N, X N → U N} {answer : ∀ N, V N → Y N}
    (h : Samples a A) (reading : Fast a fun N (x : Spelled (X N)) => read N x.val)
    (writing : Fast a fun N v => wires (answer N v)) :
    ∃ (A' : ∀ N, X N → Law (Y N)) (ε : ℕ → ℝ), Realized a A' ∧ Negligible ε ∧
      ∀ N x, Close (ε N) ((A N (read N x)).map (answer N)) (A' N x) :=
  let ⟨_, g, ε, param, grows, fast, small, close⟩ := (h.comp reading).sampler
  ⟨_, ε, .of_fast ⟨param.runs, grows⟩ (fun N p => answer N (g N p)) (writing.comp fast), small,
    fun N x => (close N ⟨x⟩).map (answer N)⟩

section
variable [∀ N, Stored (X N)] [∀ N, Stored (Y N)]

/-- The same for a sampler between types that can be read and written. -/
theorem Samples.realized {A : ∀ N, X N → Law (Y N)} [hX : Readable X s] [hY : Readable Y t] (h : Samples a A)
    (le : max s t ≤ a := by exponents) :
    ∃ (A' : ∀ N, X N → Law (Y N)) (ε : ℕ → ℝ), Realized a A' ∧ Negligible ε ∧ ∀ N x, Close (ε N) (A N x) (A' N x) :=
  h.realized_through (read := fun _ x => x) (answer := fun _ y => y)
    (hX.read.fast (hX.known.mono (max_le_iff.1 le).1).spelled h.input)
    (hY.write.fast h.output (hY.known.mono (max_le_iff.1 le).2).sized)

/-- Without random choices there is no error. -/
theorem Fast.realized {f : ∀ N, X N → Y N} [hX : Readable X s] [hY : Readable Y t] (h : Fast a f)
    (le : max s t ≤ a := by exponents) : Realized a fun N x => Law.pure (f N x) := by
  have noCoins : KnownLength (fun _ => 0) a := .infer h.nonneg
  have reading : Fast a fun N (p : Spelled (X N) × BitString 0) => p.1.val :=
    (hX.read.comp Local.id.fst).fast ((hX.known.mono (max_le_iff.1 le).1).spelled.prod noCoins.sized) h.input
  have writing := hY.write.fast h.output (hY.known.mono (max_le_iff.1 le).2).sized
  simpa [law] using Realized.of_fast noCoins (fun N p => f N p.1.val) (writing.comp (h.comp reading))

end

/-! ## Calling an attacker -/

/-- A sampler may do anything at finitely many lengths. -/
theorem Fast.samples_eventually {r : ℕ → ℕ} {g : ∀ N, U N × BitString (r N) → V N} {A : ∀ N, U N → Law (V N)}
    (h : Fast a g) (coins : KnownLength r a) (input : Sized U a)
    (same : ∀ᶠ N in atTop, ∀ x, (law fun coins => g N (x, coins)) = A N x) : Samples a A := by
  obtain ⟨N₀, same⟩ := eventually_atTop.1 same
  have small : Negligible fun N => if N₀ ≤ N then 0 else 1 :=
    Negligible.zero.of_eventually_le ((eventually_ge_atTop N₀).mono fun _ large => (ite_eq_left large).le)
  refine ⟨⟨r, g, _, coins.param, coins.grows, h, small, fun N x => ?_⟩, input⟩
  by_cases large : N₀ ≤ N
  · rw [same N large, ite_eq_left large]
    exact .refl _
  · rw [ite_eq_right large]
    exact close_one _ _

/-- An algorithm on bits can be called on arrays. Its answer is a string of bits. -/
theorem Realized.samples [∀ N, Stored (X N)] {A : ∀ N, X N → Law (Y N)} (h : Realized a A)
    (writing : Fast a fun N (x : X N) => wires x) (output : KnownLength (fun N => Written.length (Y N)) a) :
    Samples a fun N x => (A N x).map wires := by
  obtain ⟨r, F, coins, runs, same⟩ := h
  have := output.param
  have := output.grows
  -- Write the input, run the routine, and read its words as bits.
  have sized := writing.input.prod coins.sized
  have input := (writing.comp (Local.id.fst.fast sized writing.input)).pair (Local.id.snd.fast sized coins.sized)
  have call : Fast a fun N (p : BitString (Written.length (X N)) × BitString (r N)) (i : Fin (Written.length (Y N))) =>
      F N (word p) i :=
    { input := input.output
      output := .infer
      routine := ⟨_, (Width.known ⟨output.runs, output.grows⟩ runs).runs, fun _ _ => (word_array ..).symm⟩ }
  have bits := (call.comp input).step (hZ := output.sized) (fun _ _ y i => decide (y i = 1)) (le := le_rfl)
  refine bits.samples_eventually coins writing.input (same.mono fun N same x => ?_)
  have back (y : Y N) (i : Fin (Written.length (Y N))) : decide (Words.ofBits (wires y) i = 1) = wires y i := by
    simp [Words.ofBits]
  simpa only [law, Law.map_map, back, ← word_withCoins]
    using congrArg (Law.map · fun y (i : Fin (Written.length (Y N))) => decide (y i = 1)) (same x)

/-! ## Solving a problem -/

/-- An algorithm of cost `n ^ (a + o(1))` solves the problem at the large `good` lengths. -/
structure Solvable (good : Filter ℕ) (a : ℝ) (P : ℕ → Problem) : Prop where
  input : KnownLength (fun N => Written.length (P N).Input) a
  output : KnownLength (fun N => Written.length (P N).Output) a
  algorithm : ∃ A : ∀ N, (P N).Input → Law (P N).Output, Realized a A ∧ ∀ᶠ N in good ⊓ atTop, (P N).SolvedBy (A N)

/-- Read the input, compute `f`, and write an answer. -/
theorem Solvable.of_reduction {P : ℕ → Problem} {f : ∀ N, U N → V N} (h : Computes good a f)
    (read : ∀ N, (P N).Input → U N) (answer : ∀ N, V N → (P N).Output)
    (input : KnownLength (fun N => Written.length (P N).Input) a)
    (output : KnownLength (fun N => Written.length (P N).Output) a)
    (reading : Local fun N (x : Spelled (P N).Input) => read N x.val) (writing : Local fun N v => wires (answer N v))
    (correct : ∀ᶠ N in atTop, ∀ x, (P N).valid x → (P N).correct x (answer N (f N (read N x)))) :
    Solvable good a P := by
  obtain ⟨A, ε, samples, small, likely⟩ := h.algorithm
  obtain ⟨A', δ, realized, small', close⟩ :=
    samples.realized_through (read := read) (reading.fast input.spelled h.input) (writing.fast h.output output.sized)
  refine ⟨input, output, A', realized, ?_⟩
  -- The error of the computation and that of the sampling are together below 1/3.
  filter_upwards [likely.filter_mono inf_le_left, correct.filter_mono inf_le_right,
    ((small.add small').eventually_le (p := 1 / 3) (by norm_num)).filter_mono inf_le_right]
    with N likely correct small x valid
  have near := (close N x).pr_le ((P N).correct x)
  have right : (A N (read N x)).pr (· = f N (read N x)) ≤ ((A N (read N x)).map (answer N)).pr ((P N).correct x) :=
    (A N (read N x)).pr_mono (E' := fun v => (P N).correct x (answer N v)) fun _ eq => eq ▸ correct x valid
  linarith [likely (read N x), (A N (read N x)).pr_not (· = f N (read N x))]

/-- It is enough to compute a correct output. -/
theorem Solvable.of_computes [∀ N, Stored (X N)] [∀ N, Stored (Y N)] {f : ∀ N, X N → Y N} (h : Computes good a f)
    {valid : ∀ N, X N → Prop} {correct : ∀ N, X N → Y N → Prop}
    (spec : ∀ᶠ N in atTop, ∀ x, valid N x → correct N x (f N x)) [hX : Readable X s] [hY : Readable Y t]
    (le : max s t ≤ a := by exponents) :
    Solvable good a fun N => { Input := X N, Output := Y N, valid := valid N, correct := correct N } :=
  .of_reduction h (fun _ x => x) (fun _ y => y) (hX.known.mono (max_le_iff.1 le).1) (hY.known.mono (max_le_iff.1 le).2)
    hX.read hY.write spec

end MerklePuzzles
