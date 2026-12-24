import OneWayActions.OneOracle.Hardness
import OneWayActions.OneOracle.Encodings
import OneWayActions.Towers.AllParameters

/-!
# What the oracle of a family of towers hides

This is the hardness in our variant of Theorem 6.3. Against circuits of size `S`, the encodings of a tower whose hashes go up to
about `100 log S` bits give away no more than these hashes do. We ask that `S` be superpolynomial, where the paper also allows a
large polynomial. We ask for a bound on the value of a game at every level, where the paper takes its value at the top. The paper
allows a bounded number of games for each `n`. We allow exponentially many, which gives one-wayness at all points at once.
-/

noncomputable section
namespace OneWayActions.Towers
open Complexity Cryptography Classical Filter Shared

variable {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (T : Towers Ω)

/-- The towers are high enough for the hardness `S`, which exceeds every polynomial. -/
structure Resists (S : ℕ → ℝ) : Prop where
  superpolynomial : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ S n
  high : ∀ᶠ n in atTop, S n ^ 101 ≤ 2 ^ (T.tower n).height

/-- A game on the positions of one parameter, as a game on all positions. -/
def liftGame {n : ℕ} (g : Game (Ω n) (Str (T.length n))) : Game T.hashing.Position (List Bool) :=
  { g with shown := fun c i => ⟨n, g.shown c i⟩, input := fun c y => g.input c fun i => strOfList _ (y i) }

/-- The keys of the other parameters are independent, and so do not help the player. -/
theorem valueAtMost_liftGame {n s : ℕ} (fits : T.length n ≤ s) {g : Game (Ω n) (Str (T.length n))} {v : ℝ}
    (value : g.ValueAtMost (T.hashAt s n).keys (T.hashAt s n).hash v) :
    (T.liftGame g).ValueAtMost (T.hashing.voters s) id v := by
  intro encode A
  have mem := T.mem_parameters.2 fits
  -- Fix the other keys. Then the encodings depend only on the hash of this parameter.
  refine (Law.ex_pi_update (fun n : T.parameters s => (T.hashAt s n).keys) ⟨n, mem⟩ _).trans_le
    (Law.ex_le_const _ fun others => ?_)
  let π (ω : (T.hashAt s n).Key) := T.hashWith (Function.update others ⟨n, mem⟩ ω)
  let encoded (ω) (z : Ω n) := strOfList (T.length n) (encode (π ω) (π ω ⟨n, z⟩))
  have factors (ω) : (encoded ω).FactorsThrough ((T.hashAt s n).hash ω) := fun z z' same => by
    simp only [encoded, π, hashWith, dite_eq_left mem, Function.update_self, ((T.hashAt s n).rep_eq_rep ω).2 same]
  have bound := value (fun ω => Function.extend ((T.hashAt s n).hash ω) (encoded ω) 0) fun ω => A (π ω)
  simp only [fun ω => (factors ω).extend_apply] at bound
  exact bound

variable {T} {S : ℕ → ℝ}

theorem Resists.eventually_le (resists : T.Resists S) {f : ℕ → ℕ} (poly : PolyBounded f) :
    ∀ᶠ n in atTop, f n ≤ S n := by
  obtain ⟨c, bound⟩ := polyBounded_iff_eventually.1 poly
  filter_upwards [bound, resists.superpolynomial c] with n bound large
  exact le_trans (by exact_mod_cast bound) large

theorem Resists.eventually_pos (resists : T.Resists S) : ∀ᶠ n in atTop, 0 < S n :=
  (resists.superpolynomial 0).mono fun _ le => lt_of_lt_of_le (by simp) le

@[fun_prop] theorem polyBounded_length (T : Towers Ω) : PolyBounded T.length := by
  unfold length poly
  fun_prop

/-- Circuits of size `S` are compared with the quotient for queries of size `S ^ 50`. A high tower has that level. -/
theorem level_le_height {S : ℝ} {height : ℕ} (large : (2 ^ 16 : ℕ) ≤ S) (high : S ^ 101 ≤ 2 ^ height) :
    levelOfSize (⌊S⌋₊ ^ 50) ≤ height := by
  have nonneg : 0 ≤ S := (Nat.cast_nonneg _).trans large
  have pos : 0 < ⌊S⌋₊ ^ 50 := Nat.pow_pos (lt_of_lt_of_le (by decide) (Nat.le_floor large))
  have floor := Nat.floor_le nonneg
  refine (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).1 ?_
  calc (2 : ℝ) ^ levelOfSize (⌊S⌋₊ ^ 50)
      ≤ (2 ^ 16 : ℕ) * ((⌊S⌋₊ : ℝ) ^ 50) ^ 2 := by exact_mod_cast two_pow_levelOfSize_le pos
    _ ≤ S * (S ^ 50) ^ 2 := mul_le_mul large (by gcongr) (by positivity) nonneg
    _ = S ^ 101 := by ring
    _ ≤ 2 ^ height := high

/-- **Games stay hard** (a variant of the hardness in Theorem 6.3). Let these games have value at most `v n` at every level. In
almost all worlds, for all large `n`, no circuit of size `S n` wins any of them with probability above `v n + 1 / (4 S n)`. -/
theorem Resists.eventually_hard (resists : T.Resists S) {ι : ℕ → Type} [∀ n, Finite (ι n)]
    (game : ∀ n, ι n → Game (Ω n) (Str (T.length n))) {size : ℕ → ℕ} (poly : PolyBounded size)
    (few : ∀ n, Nat.card (ι n) ≤ 2 ^ size n) (fits : ∀ n i, (game n i).Fits (size n)) {v : ℕ → ℝ}
    (value : ∀ᶠ n in atTop, ∀ i, ∀ j ≤ (T.tower n).height,
      (game n i).ValueAtMost ((T.tower n).level j).keys ((T.tower n).level j).hash (v n)) :
    ∀ᶠ w in T.hashing.worlds, ∀ᶠ n in atTop, ∀ i A, w.oracle.HasCircuit (S n) A →
      (game n i).success (T.encode w n) A ≤ v n + 1 / (4 * S n) := by
  have large := resists.eventually_le (f := fun _ => 2 ^ 16) (by fun_prop)
  suffices hard : ∀ᶠ w in T.hashing.worlds, ∀ᶠ n in atTop,
      ¬∃ i, Hashing.CircuitExceeds (T.liftGame (game n i)) (v n) ⌊S n⌋₊ w.services w.table by
    filter_upwards [hard] with w hard
    filter_upwards [hard, large] with n hard large i A circuit
    rw [Nat.cast_pow, Nat.cast_ofNat] at large
    have rounding : 1 / (8 * ⌊S n⌋₊ : ℝ) ≤ 1 / (4 * S n) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [Nat.lt_floor_add_one (S n)])
    exact (not_le.1 fun wins => hard ⟨i, A, circuit, wins⟩).le.trans (add_le_add le_rfl rounding)
  refine Hashing.eventually_hard T.predictable _ ?_
  filter_upwards [value, large, resists.high, resists.eventually_le (f := fun n => n + size n + T.length n) (by fun_prop)]
    with n value large high room
  replace room : n + size n + T.length n ≤ ⌊S n⌋₊ := Nat.le_floor room
  have level := level_le_height large high
  refine ⟨by omega, (few n).trans (Nat.pow_le_pow_right two_pos (by omega)), fun i => ⟨?_, fun _ _ => ?_, ?_⟩⟩
  · exact Game.Fits.mono (S := size n) (fits n i) (by omega)
  · exact show T.length n ≤ _ by omega
  · refine T.valueAtMost_liftGame (le_trans (by omega) (Nat.le_self_pow (by decide) ⌊S n⌋₊)) ?_
    rw [hashAt, ite_eq_left level]
    exact value i _ level

/-- So games of value `1 / (2 S)` have hardness `S`. -/
theorem Resists.eventually_hardToWin (resists : T.Resists S) {ι : ℕ → Type} [∀ n, Finite (ι n)]
    (game : ∀ n, ι n → Game (Ω n) (Str (T.length n))) {size : ℕ → ℕ} (poly : PolyBounded size)
    (few : ∀ n, Nat.card (ι n) ≤ 2 ^ size n) (fits : ∀ n i, (game n i).Fits (size n))
    (value : ∀ᶠ n in atTop, ∀ i, ∀ j ≤ (T.tower n).height,
      (game n i).ValueAtMost ((T.tower n).level j).keys ((T.tower n).level j).hash (1 / (2 * S n))) :
    ∀ᶠ w in T.hashing.worlds, ∀ᶠ n in atTop, ∀ i A, w.oracle.HasCircuit (S n) A →
      (game n i).success (T.encode w n) A ≤ 1 / S n := by
  filter_upwards [resists.eventually_hard game poly few fits value] with w hard
  filter_upwards [hard, resists.eventually_pos] with n hard pos i A circuit
  calc _ ≤ 1 / (2 * S n) + 1 / (4 * S n) := hard i A circuit
    _ = 3 / 4 * (1 / S n) := by ring
    _ ≤ 1 / S n := mul_le_of_le_one_left (by positivity) (by norm_num)

end OneWayActions.Towers
