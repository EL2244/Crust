import ThreeXors.PostQuantum.AgainstGates
import ThreeXors.PostQuantum.FixingAnswers.Definitions
import ThreeXors.PostQuantum.TwoDefinitionsOfGates
import ThreeXors.Statements.PostQuantumInFull
import Bridges.ThreeXors.Conclusions
import Shared.Cryptography.ExtraGates.Indist
import Shared.LinearAlgebra.GrowthTactic
import Shared.Quantum.Circuits.Indist

/-! # The obfuscators resist quantum circuits

A small circuit samples the obfuscation of a fixed description. So if the gates G simulate quantum distinguishers, then
security against G gives security against quantum circuits. -/

noncomputable section
namespace ThreeXors.PostQuantum
open Filter Complexity Cryptography Shared.Quantum Bridges
open InFull (ComputedByCircuits ShortInputObfuscatorsExist PerfectObfuscatorsExist)
variable {G : GateSet} {Q : Set QGate} {advice : Advice} {l t : ℕ} {O : CircuitObfuscation.Obfuscator l t}

/-- With the description hardwired, the circuit of the obfuscator samples its obfuscations. -/
theorem hasSampler_obfuscation {T w : ℕ} (small : ComputedByCircuits O T) (le : T ≤ w) (c : Str (4 * (l + t + t) ^ 2)) :
    HasSampler (X := Str O.len) (law fun ρ : Str O.coins => O.obf (append c ρ)) w := by
  obtain ⟨inputs, outputs, circuit⟩ := small.1
  have wires : IsProj (β := Str (4 * (l + t + t) ^ 2 + O.coins)) fun ρ : Str O.coins => append c ρ :=
    IsProj.pi (δ := fun _ => F2) (f := fun ρ : Str O.coins => append c ρ) fun i => by
      by_cases h : i.val < 4 * (l + t + t) ^ 2
      · exact (congrArg (IsProj (β := F2)) (funext fun _ => dite_eq_left h)).mpr (IsProj.const (c ⟨i, h⟩))
      · exact (congrArg (IsProj (β := F2)) (funext fun _ => dite_eq_right h)).mpr (IsProj.apply (δ := fun _ => F2) _)
  exact ⟨by simpa using outputs.trans le, O.coins, by omega, _,
    (((hasCircuit_iff _).1 circuit).comp_proj wires).mono le, rfl⟩

/-- Security at 2^(4t) leaves room for any polynomial. -/
theorem room_for_polynomial (a : ℕ) : ∀ᶠ t : ℕ in atTop, 4 * (2 ^ t + (t ^ a + a)) ≤ 2 ^ (4 * t) := by
  filter_upwards [(by growth : ∀ᶠ t : ℕ in atTop, t ^ a + a ≤ 2 ^ t), eventually_ge_atTop 1] with t small pos
  have := Nat.pow_le_pow_right two_pos (show t + 3 ≤ 4 * t by omega)
  rw [pow_add] at this
  omega

variable (simulates : Simulates G Q advice)
include simulates

/-- An obfuscator of size T with security 4 (S + T) against the gates has security S against quantum circuits. -/
theorem hides_of_simulates {T S S' : ℕ} (small : ComputedByCircuits O T) (h : AgainstGates.Hides G O S') (pos : 0 < S)
    (room : 4 * (S + T) ≤ S') : Hides Q advice O S := fun c c' same => by
  have half {n : ℕ} (le : 2 * S ≤ n) : (1 / n : ℝ) ≤ 1 / S / 2 := by
    rw [div_div, mul_comm]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)
  have withGates := (fools_iff (describes_bits O.coins) (describes_bits O.coins) _ _).1 (h c c' same)
  refine (simulates (w := 2 * (S + T)) (by omega) (hasSampler_obfuscation small (by omega) c)
    (hasSampler_obfuscation small (by omega) c') (withGates.mono (by omega) le_rfl)).mono (by omega) ?_
  exact (add_le_add (half (by omega)) (half (by omega))).trans_eq (add_halves _)

/-- The obfuscators for logarithmically many inputs resist quantum circuits of polynomial size. -/
theorem short_input_obfuscators (h : ShortInputObfuscatorsExist (AgainstGates.Hides G)) :
    ShortInputObfuscatorsExist (Hides Q advice) := by
  obtain ⟨a, h⟩ := h
  refine ⟨a, fun A => (h A).imp fun O ⟨correct, secure⟩ => ⟨correct, fun j => eventually_atTop.1 ?_⟩⟩
  filter_upwards [eventually_atTop.2 (secure (j + a + 1)), eventually_ge_atTop 8] with t ⟨small, hides⟩ large
  refine ⟨small, hides_of_simulates simulates small hides (Nat.pow_pos (by omega)) ?_⟩
  have first : t ^ j ≤ t ^ (j + a) := Nat.pow_le_pow_right (by omega) (by omega)
  have second : t ^ a ≤ t ^ (j + a) := Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_left (t ^ (j + a)) large
  rw [pow_succ]
  omega

/-- The perfectly correct obfuscators that are given by circuits have quantum security 2^t. -/
theorem perfect_obfuscators (h : PerfectObfuscatorsExist fun O S => AgainstGates.Hides G O (S ^ 4)) :
    PerfectObfuscatorsExist (Hides Q advice) := by
  obtain ⟨O, a, N, small, correct, secure⟩ := h
  obtain ⟨N', room⟩ := eventually_atTop.1 (room_for_polynomial a)
  exact ⟨O, a, N + N', small, correct, fun t large => hides_of_simulates simulates (small t) (secure t (by omega))
    (Nat.two_pow_pos t) ((room t (by omega)).trans_eq (pow_mul' 2 4 t))⟩

/-- So has the obfuscator with a common random string, for every good string. -/
theorem setup_obfuscator (h : AgainstGates.SetupObfuscator G) : SetupObfuscatorExists Q advice := by
  obtain ⟨U, a, N, obf, eval, secure⟩ := h
  obtain ⟨N', room⟩ := eventually_atTop.1 (room_for_polynomial a)
  refine ⟨U, N + N', obf, eval, fun t large => ?_⟩
  obtain ⟨small, rare⟩ := secure t (by omega)
  have room := room t (by omega)
  replace rare := ((describes_bits (U t).pub).prob_le_iff _ _).1 rare
  refine le_trans (Law.pr_mono _ ?_) (rare.trans_eq (by push_cast; rfl))
  exact fun w bad good => bad ⟨good.1, hides_of_simulates simulates (small w) good.2 (Nat.two_pow_pos t) (by omega)⟩

/-- So has the obfuscator without setup. -/
theorem plain_obfuscator (h : AgainstGates.PlainObfuscator G) : PlainObfuscatorExists Q advice := by
  obtain ⟨O, a, N, obf, eval, secure⟩ := h
  obtain ⟨N', room⟩ := eventually_atTop.1 (room_for_polynomial a)
  refine ⟨O, N + N', obf, eval, fun t large => ?_⟩
  obtain ⟨small, correct, hides⟩ := secure t (by omega)
  have room := room t (by omega)
  exact ⟨correct, hides_of_simulates simulates small hides (Nat.two_pow_pos t) (by omega)⟩

end ThreeXors.PostQuantum
