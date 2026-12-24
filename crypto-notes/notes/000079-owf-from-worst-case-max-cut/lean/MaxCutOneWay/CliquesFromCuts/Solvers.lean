import MaxCutOneWay.Background.Enlarge
import MaxCutOneWay.Background.OtherLengths
import MaxCutOneWay.CliquesFromCuts.Search
import MaxCutOneWay.Definitions.Hardness
import MerklePuzzles.Models.BothModels

/-!
# Using a solver for a slightly larger length

Suppose that Zero-Weight Clique is solved at some length between `n` and `2 n`. An instance of length `n` can be
enlarged to that length. A circuit may know which length it is, and a program has to consider them all.
-/

noncomputable section
namespace MaxCutOneWay.CliquesFromCuts
open MerklePuzzles Filter

variable {k c : ℕ}

theorem solves_enlarged {n m W : ℕ} [NeZero n] {A : Weights k m (m ^ c) → Law Bool}
    (solves : (zeroWeightClique k c m).SolvedBy A) (le : n ≤ m) (weights : W ≤ n ^ c) (w : Weights k n W) :
    2 / 3 ≤ (A (enlarge k m (m ^ c) w)).pr (· = hasZeroClique w) :=
  have same := exists_clique_enlarge le_rfl (NeZero.pos n) le (weights.trans (Nat.pow_le_pow_left le c)) w
  (solves (enlarge k m (m ^ c) w) trivial).trans <| (A _).pr_mono fun _ correct =>
    Bool.eq_iff_iff.2 ((Iff.trans correct same).trans decide_eq_true_iff.symm)

/-- Longer instances have more bits. -/
theorem length_weights_mono {m m' : ℕ} (le : m ≤ m') :
    Written.length (Weights k m (m ^ c)) ≤ Written.length (Weights k m' (m' ^ c)) :=
  have bits : (2 * m ^ c).size ≤ (2 * m' ^ c).size := Nat.size_le_size (by gcongr)
  Nat.mul_le_mul_left k (Nat.mul_le_mul_left k (Nat.mul_le_mul le (Nat.mul_le_mul le bits)))

/-- The parts have `n` vertices, where `n` has the exponent `ρ` in the scale. The exponent `a` covers the cost `n ^ τ`
of the solver, and the `n ^ 2` edges of its input. -/
structure Covers (a ρ τ : ℝ) : Prop where
  pos : 0 < τ
  time : τ * ρ < a
  graphs : 2 * ρ ≤ a

variable [Scale] {n W : ℕ → ℕ} {a ρ τ : ℝ} {good : Filter ℕ}

/-- An enlarged instance can be written out, also when its length `m` is part of the input. -/
theorem spells_enlarge [Model] [Param n] {Z : ℕ → Type} [∀ N, Stored (Z N)] {m : ∀ N, Z N → ℕ}
    {w : ∀ N, Z N → Weights k (n N) (W N)} (le : ∀ N z, m N z ≤ 2 * n N) (hm : Local m) (hw : Local w) :
    Spells fun N z => enlarge k (m N z) (m N z ^ c) (w N z) := by
  have := local_extendedWeight (fun _ => k) n W
  have top : Poly fun N => (2 * n N) ^ c := Param.poly
  have bound : Local fun N z => m N z ^ c := .pow top fun N z => Nat.pow_le_pow_left (le N z) c
  let entry (N : ℕ) (z : Z N) (p p' u v : ℕ) := toBounded (m N z ^ c) (extendedWeight (w N z) p p' u v)
  have number : Spells fun N (x : (((Z N × ℕ) × ℕ) × ℕ) × ℕ) => entry N x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2 :=
    .bounded top (fun N _ => Nat.pow_le_pow_left (le N _) c) (by locality) (by simp only [entry, toBounded]; locality)
  -- The instance is an array of four dimensions.
  have row := number.array (fun N (x : ((Z N × ℕ) × ℕ) × ℕ) v => entry N x.1.1.1 x.1.1.2 x.1.2 x.2 v)
    (hm.comp Local.id.fst.fst.fst)
  have square := row.array (fun N (x : (Z N × ℕ) × ℕ) u (v : Fin (m N x.1.1)) => entry N x.1.1 x.1.2 x.2 u v)
    (hm.comp Local.id.fst.fst)
  have part := square.array (fun N (x : Z N × ℕ) p' (u v : Fin (m N x.1)) => entry N x.1 x.2 p' u v) (.param fun _ => k)
  have whole := part.array (fun N z p (p' : Fin k) (u v : Fin (m N z)) => entry N z p p' u v) (.param fun _ => k)
  exact whole

variable [vertices : Grows n ρ] (covers : Covers a ρ τ)
include covers

variable (k c n) in
/-- One computable bound exceeds the length of the input and the cost of the solver, at all lengths up to `2 n`. -/
theorem exists_clock [Model] [Param n] : ∃ t, Param t ∧ Grows t a ∧ (∀ N, 0 < t N) ∧
    ∀ᶠ N in atTop, ∀ m ≤ 2 * n N, m ≤ t N ∧ Written.length (Weights k m (m ^ c)) + 2 ≤ t N ∧ power τ m ≤ t N := by
  obtain ⟨pos, time, graphs⟩ := covers
  have := vertices.nonneg
  obtain ⟨b, above, below⟩ := exists_between time
  obtain ⟨steps, _, _, enough⟩ := exists_param_between ((mul_nonneg pos.le vertices.nonneg).trans above.le) below
  obtain ⟨bits, known, long⟩ :
      ∃ bits, KnownLength bits a ∧ ∀ N, ∀ m ≤ 2 * n N, Written.length (Weights k m (m ^ c)) ≤ bits N :=
    ⟨_, .written (X := fun N => Weights k (2 * n N) ((2 * n N) ^ c)), fun _ _ => length_weights_mono⟩
  have := known.param
  have := known.grows
  have twice : Grows (fun N => 2 * n N) ρ := .infer
  refine ⟨fun N => steps N + 2 * n N + bits N + 2, inferInstance, .infer, fun _ => Nat.succ_pos _, ?_⟩
  filter_upwards [twice.le (b / τ) ((lt_div_iff₀' pos).2 above)] with N bound m le
  have := long N m le
  refine ⟨by omega, by omega, ?_⟩
  calc power τ m ≤ ((scale N : ℝ) ^ (b / τ)) ^ τ :=
        Real.rpow_le_rpow m.cast_nonneg ((Nat.cast_le.2 le).trans bound) pos.le
    _ = (scale N : ℝ) ^ b := by rw [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ pos.ne']
    _ ≤ _ := (enough N).2.trans (Nat.cast_le.2 (by omega))

/-! ## Programs -/

section
attribute [local instance] programs
variable [Param n] {A : ∀ m, Weights k m (m ^ c) → Law Bool} (program : InTime id A (power τ))
  (large : ∀ m, ∀ᶠ N in atTop, m ≤ n N)
include program large

variable (W) in
/-- Given `i`, enlarge the instance to the length `n + i` and run the program. -/
theorem samples_enlarged :
    Samples a fun N (z : Fin (n N) × Weights k (n N) (W N)) => A (n N + z.1.val) (enlarge k _ _ z.2) := by
  have := vertices.nonneg
  have := covers.graphs
  have sized : Sized (fun N => Fin (n N) × Weights k (n N) (W N)) a := .infer
  obtain ⟨t, _, _, positive, enough⟩ := exists_clock k c n covers
  have length : Local fun N (z : Fin (n N) × Weights k (n N) (W N)) => n N + z.1.val := by locality
  have near (N) (z : Fin (n N) × Weights k (n N) (W N)) : n N + z.1.val ≤ 2 * n N := by omega
  have calls := samples_at_length sized t program (fun N z => n N + z.1.val) (fun N z => enlarge k _ _ z.2)
    length length (spells_enlarge (c := c) near length Local.id.snd)
    (fun m => (large m).mono fun _ le _ => le.trans (Nat.le_add_right ..))
    (enough.mono fun N enough z => ⟨(enough _ (near N z)).1, enough _ (near N z)⟩)
  refine (calls.step fun _ _ answer => bitAt answer 0).of_eq fun N z => Law.ext' fun φ => ?_
  simp only [Law.ex_map, bitAt_of_lt _ (positive N)]
  rfl

variable [∀ N, NeZero (n N)] (weights : ∀ᶠ N in good, W N ≤ n N ^ c)
include weights

/-- A program that is right at the length `n` itself. -/
theorem computes_of_program (solves : ∀ᶠ N in good, (zeroWeightClique k c (n N)).SolvedBy (A (n N))) :
    Computes good a fun N (w : Weights k (n N) (W N)) => hasZeroClique w := by
  have := vertices.nonneg
  have := covers.graphs
  have calls := (samples_enlarged W covers program large).call
    fun N (w : Weights k (n N) (W N)) => ((⟨0, NeZero.pos _⟩ : Fin (n N)), w)
  refine computes_of_likely calls ?_
  filter_upwards [weights, solves] with N weights solves using solves_enlarged solves le_rfl weights

/-- **A program that is right at an unknown length** costs a further factor `n ^ 2`. -/
theorem computes_of_program_near
    (solves : ∀ᶠ N in good, ∃ m ∈ Set.Ico (n N) (2 * n N), (zeroWeightClique k c m).SolvedBy (A m)) :
    Computes good (2 * ρ + a) fun N (w : Weights k (n N) (W N)) => hasZeroClique w := by
  refine computes_of_some_solver (samples_enlarged W covers program large) covers.graphs ?_
  filter_upwards [weights, solves] with N weights ⟨m, ⟨le, lt⟩, solves⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨⟨i, by omega⟩, solves_enlarged solves le weights⟩

end

/-! ## Circuits -/

attribute [local instance] circuits
variable [Param n]

variable (W) in
/-- A circuit can call a circuit for any length `m` up to `2 n`, since `m` is built into it. -/
theorem samples_circuit {m : ℕ → ℕ} (le : ∀ N, m N ≤ 2 * n N) {A : ∀ N, Weights k (m N) (m N ^ c) → Law Bool}
    (small : ∀ N, InSize (A N) (power τ (m N))) :
    Samples a fun N (w : Weights k (n N) (W N)) => A N (enlarge k _ _ w) := by
  have := vertices.nonneg
  have := covers.graphs
  have grows : Grows m ρ := (.infer : Grows (fun N => 2 * n N) ρ).of_le le
  have : Param m := ⟨Circuits.HasCircuits.single grows.poly, grows.poly⟩
  have input : KnownLength (fun N => Written.length (Weights k (m N) (m N ^ c))) a := .written
  have output : KnownLength (fun _ => Written.length Bool) a := .written
  obtain ⟨t, param, clock, -, enough⟩ := exists_clock k c n covers
  have realized : Realized a A := circuits_measures.realized (T := fun N => power τ (m N)) input output
    (.of_forall small) ⟨param.runs, clock⟩ (enough.mono fun N enough => (enough _ (le N)).2.2)
  have calls := (realized.samples (Readable.write.fast .infer input.sized) output).call _
    (local_enlarge (fun _ => k) n W (fun _ => k) m fun N => m N ^ c)
  exact calls.step fun _ _ answer => bitAt answer 0

/-- **A circuit for any of these lengths** costs nothing more. -/
theorem computes_of_circuits [∀ N, NeZero (n N)] (weights : ∀ᶠ N in good, W N ≤ n N ^ c)
    (solves : ∀ᶠ N in good,
      ∃ m ∈ Set.Ico (n N) (2 * n N), ∃ A, InSize A (power τ m) ∧ (zeroWeightClique k c m).SolvedBy A) :
    Computes good a fun N (w : Weights k (n N) (W N)) => hasZeroClique w := by
  -- At each `N`, take a length and a circuit that work, if there are any.
  let Solved (N : ℕ) := ∃ m ∈ Set.Ico (n N) (2 * n N), ∃ A, InSize A (power τ m) ∧ (zeroWeightClique k c m).SolvedBy A
  have best (N : ℕ) : ∃ m ≤ 2 * n N, ∃ A : Weights k m (m ^ c) → Law Bool,
      InSize A (power τ m) ∧ (Solved N → n N ≤ m ∧ (zeroWeightClique k c m).SolvedBy A) := by
    by_cases solved : Solved N
    · obtain ⟨m, near, A, small, solves⟩ := solved
      exact ⟨m, near.2.le, A, small, fun _ => ⟨near.1, solves⟩⟩
    · exact ⟨0, Nat.zero_le _, _, inSize_const false _, fun yes => absurd yes solved⟩
  choose m le A small right using best
  refine computes_of_likely (samples_circuit W covers le small) ?_
  filter_upwards [weights, solves] with N weights solved
  exact solves_enlarged (right N solved).2 (right N solved).1 weights

end MaxCutOneWay.CliquesFromCuts
