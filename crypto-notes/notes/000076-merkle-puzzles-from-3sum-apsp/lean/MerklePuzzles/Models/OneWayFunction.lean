import MerklePuzzles.Models.BothModels
import MerklePuzzles.Models.Codes
import MerklePuzzles.Models.SamplingError

/-!
# From the analysis of a function to the statements

The analysis concerns a function `f` on inputs that are drawn from some distribution. The one-way function of the
statements takes the coins of this draw as its input, and writes the value of `f` as a string of bits.
-/

noncomputable section
namespace MerklePuzzles
open Filter

variable [Scale] {X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] {problems : Set (ℕ → Problem)}
  {a e t x τ μ E : ℝ}

attribute [local instance] circuitsAndPrograms

/-- Suppose that drawing an input and evaluating `f` cost `n ^ (a + o(1))`, and that an inverter of cost
`n ^ (e + o(1))` solves the problems at the cost `n ^ (t + o(1))`, wherever it succeeds with probability `n ^ (-x)`.
Then hardness above `n ^ t` gives every security exponent below `e / a`. -/
theorem givesOneWayFunction_of_reduction {draw : ∀ N, Law (X N)} {f : ∀ N, X N → Y N}
    (drawing : Samples a fun N (_ : Unit) => draw N) (evaluating : Fast a f) (sendable : Sendable Y a)
    (reduction : ∀ Q ∈ problems, ∀ _ : Model, ∀ inverter : ∀ N, Y N → Law (X N), Samples e inverter → ∀ good ≤ atTop,
      (∀ᶠ N in good, (scale N : ℝ) ^ (-x) ≤ (draw N).ex fun z => (inverter N (f N z)).pr (f N · = f N z)) →
        Solvable good t Q)
    (lt : a < μ) (one : 1 ≤ E) (weaker : μ * E < e) (faster : t < τ) (pos : 0 < x) :
    GivesOneWayFunction scale problems τ E := by
  have nonneg := drawing.nonneg
  have le : a ≤ e := by linarith [le_mul_of_one_le_right (nonneg.trans lt.le) one]
  obtain ⟨r, g, ε, _, _, fast, small, close⟩ := drawing.sampler
  obtain ⟨x', pos', absorbs⟩ := small.exists_room (nonneg.trans_lt lt) pos
  obtain ⟨_, l, known, ⟨encode, decode, same, _, _⟩⟩ := sendable
  have := known.param
  have := known.grows
  -- The function is explicit.
  have input : Fast a fun N coins => g N ((), coins) := fast.comp .of_local
  have encoding : Fast a encode := .of_local
  have coins : Realized a fun N (_ : Unit) => unif (BitString (r N)) :=
    .of_fast (r := r) .infer (fun _ p => p.2) ((Readable.write.comp Local.id.snd).fast
      ((KnownLength.spelled .written).prod .infer) (KnownLength.sized .written))
  refine ⟨μ, nonneg.trans_lt lt, x', pos', r, l, fun N coins => encode N (f N (g N ((), coins))),
    coins.explicit .written .written lt, (encoding.comp (evaluating.comp input)).realized.explicit .written .written lt,
    fun Q problem => ?_⟩
  simp only [← Real.rpow_mul (Nat.cast_nonneg _)]
  -- The reduction writes out a value for the inverter, and draws an input with the coins that it returns.
  have values : KnownLength (fun N => Written.length (BitString (l N))) e := .written
  have preimages : KnownLength (fun N => Written.length (BitString (r N))) e := .written
  have writing : Fast e fun N (s : BitString (l N)) => wires s := Readable.write.fast .infer values.sized
  have reading : Fast e fun N (p : BitString (l N) × BitString (r N * 1)) => g N ((), fun i => bitAt p.2 i.val) :=
    (fast.mono le).comp .of_local
  have encoding := encoding.mono le
  refine secureUnder_of_reduction (mul_nonneg (by linarith) (by linarith)) weaker faster fun model larger =>
    ⟨values.weaken larger, preimages.weaken larger, fun inverter cheap good large succeeds => ?_⟩
  have calls := ((cheap.samples (writing.weaken larger) (preimages.weaken larger)).map
    (g := fun N _ s => g N ((), fun i => bitAt s i.val)) (reading.weaken larger)).comp (encoding.weaken larger)
  refine reduction Q problem model (fun N y => (inverter N (encode N y)).map fun coins => g N ((), coins))
    (calls.of_eq fun N y => by simp only [Law.map_map, bitAt_bitString]) good large ?_
  -- The success differs by at most the sampling error.
  filter_upwards [succeeds, absorbs.filter_mono large] with N succeeds absorbs
  have near := (abs_sub_le_iff.1 ((close N ()).abs_ex_sub_le
    (φ := fun z => (inverter N (encode N (f N z))).pr fun coins => f N (g N ((), coins)) = f N z)
    (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..)).2
  simp only [inversion, (Function.LeftInverse.injective (same N)).eq_iff] at succeeds
  simp only [law, Law.ex_map, Law.pr_map] at near ⊢
  linarith

end MerklePuzzles
