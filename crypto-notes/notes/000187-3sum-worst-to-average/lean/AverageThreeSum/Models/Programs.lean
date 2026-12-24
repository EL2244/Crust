import AverageThreeSum.Models.Header
import AverageThreeSum.Models.Implements
import AverageThreeSum.Models.Rescale
import MerklePuzzles.Models.Programs

/-!
# The model `programs` implements time

To call the solver, a program of the model replaces the header `N, scale N` of the input by the size `n N`. To run a
program of the model, we compute the scale once, at the start, and put it into the header.
-/

namespace AverageThreeSum
open MerklePuzzles MerklePuzzles.Programs Complexity Filter

attribute [local instance low] Written.same
attribute [local instance] programs

variable [Scale] {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {A : ∀ N, X N → Law (Y N)} {n T T' : ℕ → ℕ}
  {K a b : ℝ}

private theorem mul_log_le (t N c : ℕ) : t * Nat.log 2 N ^ c ≤ t * logScale N ^ c :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ_of_le (Nat.log_mono_right (le_scale N))) c)

/-- A program that expects the size `n N` in front of its input can be called in the model. -/
theorem InTimeGiven.realized (h : InTimeGiven (fun N => [n N]) A T) (power : ScaleIsPower K) (known : Param n)
    (time : Grows T b) (lt : b < a) (input : KnownLength (fun N => Written.length (X N)) a) : Realized a A := by
  obtain ⟨T', quick, computed⟩ := (KnownLength.limit ⟨known.runs, known.poly.choose_spec⟩).timed
  have rewrites : Rewrites (fun N => [N, scale N]) (fun N => [n N]) T' := fun _ _ N _ given =>
    have length : WordRAM.Fast (fun i => T' (N i)) fun i => Length.mk (N i) :=
      ((given.headD (.const 0)).pair (given.tail.headD (.const 0))).same
    (computed.comp (length.pair (.unit (u := fun _ => ()))) fun _ => le_rfl).cons given.tail.tail
  -- The clock `t` covers the rewriting and the run.
  have := time.nonneg
  obtain ⟨t, clock, enough⟩ := exists_clock (Grows.infer (f := fun N => 3 + T' N + T N)) lt
  have total : KnownLength (fun N => t N + Written.length (X N)) a := (clock.add input).mono
  have slower := h.mono (T' := fun N => t N + Written.length (X N)) (enough.mono (by omega))
  obtain ⟨c, rewritten⟩ := slower.rewrite rewrites (by simp)
    (enough.mono fun _ _ => by simp only [List.length_cons, List.length_nil]; omega)
    ((power.exists_le_pow (total.grows.poly.add Grows.scale.poly)).imp fun _ poly =>
      poly.mono fun N _ => by have := le_scale N; simp; omega)
  have inTime : InTime scale A fun N => ((t N + Written.length (X N)) * Nat.log 2 N ^ c : ℕ) := by
    simpa only [InTime, Nat.floor_natCast] using! rewritten
  have overhead : KnownLength (fun N => logScale N ^ c) 0 := .infer
  obtain ⟨r, F, coins, routine, same⟩ := exists_routine input.limit ((total.mul overhead).mono (b := a)).limit inTime
    (.of_forall fun N => Nat.cast_le.2 (mul_log_le ..))
  exact ⟨r, F, ⟨RunsAsProgram.of_number coins.timed, coins.grows⟩, routine, same⟩

/-- A routine of the model is a program that is told only `N`, if the scale can be computed from `N`. -/
theorem inTimeGiven_of_realized (h : Realized a A) (power : ScaleIsPower K) (computed : WordRAM.Fast T' scale)
    (quick : Grows T' a) (lt : a < b) (input : KnownLength (fun N => Written.length (X N)) a)
    (output : KnownLength (fun N => Written.length (Y N)) a) : ∃ T, Grows T b ∧ InTimeGiven (fun N => [N]) A T := by
  have rewrites : Rewrites (fun N => [N]) (fun N => [N, scale N]) T' := fun _ _ N _ given =>
    have length : WordRAM.Fast (fun i => T' (N i)) N := given.headD (.const 0)
    length.cons ((computed.comp length fun _ => le_rfl).cons given.tail)
  have inTime : InTimeGiven (fun N => [N, scale N]) A fun N => ⌊(scale N : ℝ) ^ b⌋₊ :=
    programs_measures.cost input output h lt
  obtain ⟨T, time, enough⟩ : ∃ T, Grows T b ∧ ∀ N, T N = 3 + T' N + Written.length (X N) + ⌊(scale N : ℝ) ^ b⌋₊ :=
    have := quick.nonneg
    have := input.grows
    have := grows_floor_rpow Grows.scale (quick.nonneg.trans lt.le)
    ⟨_, .infer, fun _ => rfl⟩
  obtain ⟨c, rewritten⟩ := (inTime.mono (T' := T) (.of_forall fun N => by simp [enough])).rewrite rewrites (by simp)
    (.of_forall fun N => by simp only [enough, List.length_cons, List.length_nil]; omega)
    ((power.exists_le_pow (time.poly.add Grows.length.poly)).imp fun _ poly => poly.mono fun N _ => by simp; omega)
  exact ⟨_, (Grows.infer (f := fun N => T N * logScale N ^ c)).of_le fun _ => mul_log_le .., rewritten⟩

theorem programs_implement (power : ScaleIsPower K) (computed : WordRAM.Fast T scale)
    (linear : @Grows .polynomial T 1) : @Implements .polynomial power.model .time := by
  refine @Implements.mk .polynomial power.model _ ?_ ?_
  · rintro X Y _ _ A n ϑ a b ⟨machine, runs⟩ known large time lt input
    have cheap : InTimeGiven (fun N => [n N]) (fun N => A (n N)) fun N => ⌊(n N : ℝ) ^ ϑ⌋₊ :=
      ⟨machine, large.eventually runs⟩
    exact power.realized_iff.2 (cheap.realized power (power.param_iff.1 known) (power.grows_iff.2 time)
      (div_lt_div_of_pos_right lt power.pos) (power.knownLength_iff.1 input))
  · intro X Y _ _ A a τ realized one lt input output
    obtain ⟨b, above, below⟩ := exists_between lt
    obtain ⟨T', time, cheap⟩ := inTimeGiven_of_realized (power.realized_iff.1 realized) power computed
      ((power.grows_iff.2 linear).mono (div_le_div_of_nonneg_right one power.pos.le))
      (div_lt_div_of_pos_right above power.pos) (power.knownLength_iff.1 input) (power.knownLength_iff.1 output)
    obtain ⟨-, le⟩ := power.grows_iff.1 time
    exact cheap.mono ((le τ below).mono fun _ => Nat.le_floor)

end AverageThreeSum
