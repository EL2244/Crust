import MaxCutOneWay.Background.OtherLengths
import MaxCutOneWay.Padding.AllLengths

/-!
# The padded function is one-way against programs

A program may succeed at only one of the lengths that belong to `N`, and the reduction does not know which. The paper
tries them all. Here we try a random one, which costs a polynomial factor in the chance of success instead of the time.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter Exponential

/-! ## Trying a random length -/

/-- The number of lengths that belong to `N`. The first of them is `N ^ e`. -/
abbrev lengthCount (e N : ℕ) : ℕ := (N + 1) ^ e - N ^ e

variable {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {e : ℕ}

section
variable [NeZero e] [∀ N, AllBits (X N)]

instance (N : ℕ) : NeZero (lengthCount e N) :=
  ⟨(Nat.sub_pos_of_lt (Nat.pow_lt_pow_left N.lt_succ_self (NeZero.ne e))).ne'⟩

theorem nthRoot_eq_iff {n N : ℕ} : e.nthRoot n = N ↔ ∃ i : Fin (lengthCount e N), n = N ^ e + i := by
  have lower := Nat.le_nthRoot_iff (a := N) (b := n) (NeZero.ne e)
  have upper := Nat.nthRoot_lt_iff (a := n) (b := N + 1) (NeZero.ne e)
  unfold lengthCount
  exact ⟨fun eq => ⟨⟨n - N ^ e, by omega⟩, by dsimp only; omega⟩, fun ⟨i, eq⟩ => by omega⟩

variable (X Y e) in
/-- Pad the value `y` to a random length that belongs to `N`, and read a preimage off the answer of `A`. -/
def atRandomLength (A : ∀ n, Str n → Law (Str n)) (N : ℕ) (y : Y N) : Law (X N) :=
  (unif (Fin (lengthCount e N))).bind fun i => (A (N ^ e + i) (resize _ y)).map fun z => resize (X N) z

/-- It is enough that `A` succeeds at one of these lengths. -/
theorem FitIn.inversion_le [∀ N, Finite (X N)] [∀ N, Nonempty (X N)] (fit : FitIn X Y e) (f : ∀ N, X N → Y N)
    (A : ∀ n, Str n → Law (Str n)) : ∀ᶠ N in atTop, ∀ n, e.nthRoot n = N →
      inversion (onAllLengths f e n) (A n) ≤ lengthCount e N * inversion (f N) (atRandomLength X Y e A N) := by
  filter_upwards [fit.inversion_eq f] with N same n belongs
  obtain ⟨i, rfl⟩ := nthRoot_eq_iff.1 belongs
  let success (i : Fin (lengthCount e N)) : ℝ :=
    inversion (f N) fun y => (A (N ^ e + i) (resize _ y)).map fun z => resize (X N) z
  calc _ = success i := same _ belongs _
    _ ≤ ∑ i, success i :=
      Finset.single_le_sum (f := success) (fun _ _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) (Finset.mem_univ i)
    _ = lengthCount e N * (unif _).ex success := by rw [sum_eq_card_mul_ex_unif, Fintype.card_fin]
    _ = _ := congrArg _ (Law.ex_comm ..)

/-! ## Its cost -/

theorem param_two_pow_sqrt [Model] : Param fun N => 2 ^ N.sqrt :=
  have : Param Nat.sqrt := .least (fun N => N + 1) (fun N i => N < (i.val + 1) * (i.val + 1))
    (fun N => N.sqrt_le_self.trans N.le_succ) fun _ i =>
      ⟨fun le => ⟨i, le_rfl, Nat.sqrt_lt.1 (Nat.lt_succ_of_le le)⟩,
        fun ⟨_, le, lt⟩ => (Nat.le_of_lt_succ (Nat.sqrt_lt.2 lt)).trans le⟩
  Param.pow (m := fun _ => 2) (k := Nat.sqrt) small_two_pow_sqrt.grows.poly

variable [∀ N, Stored (X N)] [∀ N, Stored (Y N)]

/-- A value can be padded to any length that is easy to compute. -/
theorem spells_resize [Model] {Z : ℕ → Type} [∀ N, Stored (Z N)] {a : ℝ} (h : Readable Y a) {n : ∀ N, Z N → ℕ}
    {y : ∀ N, Z N → Y N} (length : Local n) (value : Local y) : Spells fun N z => resize (Str (n N z)) (y N z) := by
  have := h.known.param
  have := h.write
  refine ⟨length.of_eq fun _ _ => (length_str _).symm,
    .formula (fun N p => if p.2 < n N p.1 then bitAt (wires (y N p.1)) p.2 else false) fun N p => ?_⟩
  split_ifs with lt
  · exact (bitAt_resize _ (lt.trans_eq (length_str _).symm)).symm
  · exact (bitAt_of_le _ ((length_str _).trans_le (not_lt.1 lt))).symm

attribute [local instance] programs in
/-- If `A` takes time `2 ^ √N`, then the reduction takes time `2 ^ o(N)`. -/
theorem samples_atRandomLength (input : Passable X 0) (output : Passable Y 0) {A : ∀ n, Str n → Law (Str n)}
    (program : InTime (fun n => 2 ^ (e.nthRoot n).sqrt) A fun n => 2 ^ (e.nthRoot n).sqrt) :
    Samples 0 (atRandomLength X Y e A) := by
  have := input.sized
  have := input.readable.known.param
  have := output.sized
  have := param_two_pow_sqrt
  have := small_two_pow_sqrt
  have belongs {N : ℕ} (i : Fin (lengthCount e N)) : e.nthRoot (N ^ e + i) = N := nthRoot_eq_iff.2 ⟨i, rfl⟩
  -- One bound `t` covers the length and the time of every call.
  obtain ⟨t, _, _, time, long⟩ : ∃ t, Param t ∧ Grows t 0 ∧ (∀ N, 2 ^ N.sqrt ≤ t N) ∧
      ∀ N (i : Fin (lengthCount e N)), N ^ e + i + 2 ≤ t N :=
    ⟨fun N => (N + 1) ^ e + 2 + 2 ^ N.sqrt, inferInstance, inferInstance, fun _ => Nat.le_add_left ..,
      fun N i => Nat.le_add_right_of_le (by have : i < (N + 1) ^ e - N ^ e := i.2; omega)⟩
  -- Pad the value, and call the program.
  have length : Local fun N (p : Y N × Fin (lengthCount e N)) => N ^ e + p.2.val := by locality
  have large (m : ℕ) : ∀ᶠ N in atTop, ∀ p : Y N × Fin (lengthCount e N), m ≤ N ^ e + p.2.val :=
    (eventually_ge_atTop m).mono fun N le _ => Nat.le_add_right_of_le (le.trans (Nat.le_self_pow (NeZero.ne e) N))
  have call := samples_at_length (a := 0) (output.sized.prod inferInstance) t program _ _ length
    ((Local.param fun N => 2 ^ N.sqrt).of_eq fun _ p => by rw [belongs])
    (spells_resize output.readable length Local.id.fst) large <| .of_forall fun N p => by
      simp only [belongs, length_str]
      exact ⟨(Nat.le_add_right ..).trans (long N p.2), time N, long N p.2, by exact_mod_cast time N⟩
  -- Cut off its answer, which comes padded to `t` bits.
  have cut : Local fun N (s : BitString (t N)) (i : Fin (Written.length (X N))) => bitAt s i.val := by locality
  have answer := call.step (fun N _ s => ofWires (X N) fun i => bitAt s i.val)
    ((local_ofWires input.readable).comp (cut.comp Local.id.snd))
  refine Samples.draw (answer.of_eq fun N p => ?_)
  refine (Law.map_map ..).trans (congrArg _ (funext fun z => congrArg (ofWires (X N)) (funext fun i => ?_)))
  rcases lt_or_ge i.val (t N) with lt | ge
  · exact bitAt_of_lt _ lt
  · have := long N p.2
    exact (bitAt_of_le _ ge).trans (bitAt_of_le _ ((length_str _).trans_le (by omega))).symm

end

/-! ## Security -/

attribute [local instance] programs

variable [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Finite (X N)] [∀ N, Nonempty (X N)] {f : ∀ N, X N → Y N} {ε : ℝ}
  (secure : OneWayForPrograms (2 ^ ·) f (exponential ε)) (pos : 0 < ε) (input : Passable X 0) (output : Passable Y 0)
include secure pos input output

/-- Fair coins cannot draw a length exactly uniformly. But a program comes negligibly close to the reduction, so the
reduction rarely inverts `f` either. -/
theorem OneWayForPrograms.of_samples {B : ∀ N, Y N → Law (X N)} (cheap : Samples 0 B) :
    ∀ᶠ N in atTop, inversion (f N) (B N) < 2 / exponential ε N := by
  obtain ⟨B', δ, realized, negligible, close⟩ :=
    cheap.realized (hX := output.readable) (hY := input.readable) (max_self 0).le
  have program := programs_measures.cost output.readable.known input.readable.known realized pos
  simp only [scale_rpow] at program
  filter_upwards [secure B' program, negligible ε] with N rarely small
  rw [scale_rpow, exponential_neg] at small
  calc _ ≤ inversion (f N) (B' N) + δ N :=
        (Law.ex_mono _ fun x => (close N (f N x)).pr_le _).trans_eq (by rw [Law.ex_add, Law.ex_const, inversion])
    _ < 1 / exponential ε N + 1 / exponential ε N := add_lt_add_of_lt_of_le rarely small
    _ = _ := by ring

/-- Exponential security in terms of `N` is subexponential security in terms of the length. -/
theorem OneWayForPrograms.padded [∀ N, AllBits (X N)] (fit : FitIn X Y e) :
    ∃ δ > (0 : ℝ), OneWayForPrograms (fun n => 2 ^ ⌊power δ n⌋₊) (onAllLengths f e) fun n => 2 ^ ⌊power δ n⌋₊ := by
  have : NeZero e := ⟨fit.pos.ne'⟩
  have := small_two_pow_sqrt
  obtain ⟨δ, δ_pos, root⟩ := exists_power_eq_sqrt fit.pos
  refine ⟨δ, δ_pos, ?_⟩
  simp only [power, root]
  intro A program
  refine eventually_nthRoot (p := fun N n => inversion (onAllLengths f e n) (A n) < 1 / 2 ^ N.sqrt) fit.pos ?_
  have loss : Small fun N => lengthCount e N * 2 * 2 ^ N.sqrt := inferInstance
  filter_upwards [secure.of_samples pos input output (samples_atRandomLength input output program),
    fit.inversion_le f A, loss.grows.le ε pos] with N rarely guess loss n belongs
  calc _ ≤ lengthCount e N * inversion (f N) (atRandomLength X Y e A N) := guess n belongs
    _ < lengthCount e N * (2 / exponential ε N) := mul_lt_mul_of_pos_left rarely (Nat.cast_pos.2 (NeZero.pos _))
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ (exponential_pos ε N) (pow_pos two_pos _), one_mul, ← scale_rpow]
      exact le_of_eq_of_le (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]) loss

end MaxCutOneWay
