import ThreeXors.PostQuantum.AgainstGates
import ThreeXors.PostQuantum.ChosenCiphertexts.Simulations
import Bridges.ThreeXors.Conclusions

/-! # Chosen ciphertexts with classical queries (Section 30.5)

An attacker that keeps a quantum state from one query to the next is not a gate, so classical security against extra
gates says nothing about it. Punctured keys turn the game into a single indistinguishability, and that does carry over.
The steps are in the folder beside this file.

1. `game_is_distinguisher`: whoever holds a view can play the challenger, so attacker and challenger are one quantum
   circuit.
2. `ideal_view_is_secure`: if the session key is uniform, then no attacker with few queries wins, whatever its power.
3. `good_simulation_is_secure`: so for a good public string, no small quantum attacker wins.

It remains to average over the public string. -/

noncomputable section
namespace ThreeXors.PostQuantum
open Filter Complexity Cryptography Shared.Quantum Bridges

variable {G : GateSet} {Q : Set QGate} {advice : Advice} {E : Scheme} {S T : ℕ}

/-- The average over a list of outcomes is the mean under the distribution that it describes. -/
theorem cast_avg {α : Type} {l : List α} {μ : Law α} (h : Describes l μ) (f : α → ℚ) :
    (_root_.Quantum.avg l f : ℝ) = μ.ex fun a => f a := by
  obtain ⟨total, nonzero, sum⟩ := h
  have length : (l.length : ℝ) = total := by simpa using sum fun _ => 1
  rw [_root_.Quantum.avg, Rat.cast_div, Rat.cast_natCast, Rat.cast_list_sum, List.map_map, length, sum]
  exact mul_div_cancel_left₀ _ nonzero

/-- **Punctured keys give security against quantum chosen-ciphertext attacks.** This is the heart of
Proposition 30.12. -/
theorem secure_of_punctured (hQ : IsUniversal Q) (simulates : Simulates G Q advice)
    (punctured : AgainstGates.Punctured G E T) (hS : 0 < S) (hT : 10000 * S ^ 2 ≤ T) :
    PostQuantumCCA Q advice (toEncryption E) S (1 / S) := by
  intro A size allowed
  obtain ⟨σ, mostlyGood, faithful⟩ := punctured
  have keys := describes_bits E.coins
  have range (b : F2) (x) : playChallenger A b x ∈ Set.Icc 0 1 :=
    A.playWith_mem_Icc hQ.isUnitary (Interactive.isState_of_allows allowed) ..
  let simulated (b : F2) (ρ : Str E.coins) : ℝ :=
    (unif (Str (σ ρ).coins)).ex fun ω => playChallenger A b ((σ ρ).challenger ((σ ρ).real ω))
  -- The true challenger is close to a mixture of simulated ones,
  have near (b : F2) : |A.accepts (toEncryption E) b - (unif (Str E.coins)).ex (simulated b)| ≤ 1 / T := by
    have close : _root_.Close (1 / T)
        (((unif (Str E.coins)).prod (unif (Str E.encCoins))).map fun x => AgainstGates.challenger E x.1 x.2)
        ((unif (Str E.coins)).bind fun ρ => (unif (Str (σ ρ).coins)).map fun ω => (σ ρ).challenger ((σ ρ).real ω)) :=
      fun P => le_of_eq_of_le (congrArg₂ (|· - ·|) ((keys.pairs (describes_bits E.encCoins)).prob_eq _).symm
        ((cast_avg keys _).trans (Law.ex_congr _ fun ρ => (describes_bits (σ ρ).coins).prob_eq _)).symm)
        ((close_iff _ _ _).1 (faithful P))
    refine le_of_eq_of_le (congrArg (|· - _|) ?_) (close.abs_ex_sub_le (fun x => (range b x).1) fun x => (range b x).2)
    exact Law.ex_congr (unif (Str E.coins)) fun ρ => A.play_map hQ.isUnitary (unif (Str E.encCoins)) b (E.key ρ)
      (fun r m => E.ct (fun _ => m) ρ r) ((toEncryption E).dec ρ)
  -- and almost all of these are good.
  have secure : |(unif (Str E.coins)).ex (simulated 0) - (unif (Str E.coins)).ex (simulated 1)| ≤
      1 / S / 4 + 1 / T := by
    have rare := (keys.prob_le_iff _ _).1 mostlyGood
    push_cast at rare
    refine (Law.abs_ex_sub_le _ fun _ => le_rfl).trans (le_trans ?_ (add_le_add le_rfl rare))
    refine Law.ex_le_add_pr _ (by positivity) (fun ρ => ?_) fun ρ good =>
      good_simulation_is_secure hQ simulates (not_not.1 good) hS hT A size allowed
    have low (b : F2) : 0 ≤ simulated b ρ := Law.ex_nonneg _ _ fun _ => (range b _).1
    have high (b : F2) : simulated b ρ ≤ 1 := Law.ex_le_const _ fun _ => (range b _).2
    exact abs_le.2 ⟨by linarith [low 0, high 1], by linarith [low 1, high 0]⟩
  -- The three losses of 1/T and the advantage 1/(4S) add up to at most 1/S.
  have small : (1 / T : ℝ) ≤ 1 / S / 4 := by
    have := Nat.le_self_pow two_ne_zero S
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast show S * 4 ≤ T by omega)
  obtain ⟨_, _⟩ := abs_le.1 (near 0)
  obtain ⟨_, _⟩ := abs_le.1 (near 1)
  obtain ⟨_, _⟩ := abs_le.1 secure
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Correctness does not involve the attacker, and only has to be restated in the terms of the shared library. -/
theorem correctForMostKeys_of_correct (h : AgainstGates.Correct E T) : (toEncryption E).CorrectForMostKeys (1 / T) := by
  have rare := ((describes_bits E.coins).prob_le_iff _ _).1 h
  push_cast at rare
  refine le_trans (Law.pr_mono (unif (Str E.coins)) fun ρ ⟨m, errs⟩ => ?_) rare
  by_contra right
  refine errs (Law.pr_eq_zero_iff.2 fun c hc wrong => wrong ?_)
  obtain ⟨r, rfl⟩ := mem_support_law.1 hc
  have dec : E.dec (append ρ (E.ct (fun _ => m) ρ r)) = append (fun _ => 1) fun _ => m :=
    not_not.1 fun h => right ⟨_, _, h⟩
  exact (congrArg answer dec).trans rfl

/-! ## All large security parameters -/

/-- Correctness and punctured keys at 10000 S² give correctness and quantum security at S. -/
theorem correct_and_secure (hQ : IsUniversal Q) (simulates : Simulates G Q advice)
    (h : AgainstGates.Correct E T ∧ AgainstGates.Punctured G E T) (hS : 0 < S) (hT : 10000 * S ^ 2 ≤ T) :
    (toEncryption E).CorrectForMostKeys (1 / S) ∧ PostQuantumCCA Q advice (toEncryption E) S (1 / S) :=
  have le : S ≤ T := (Nat.le_self_pow two_ne_zero S).trans (by omega)
  ⟨le_trans (correctForMostKeys_of_correct h.1) (one_div_le_one_div_of_le (Nat.cast_pos.2 hS) (Nat.cast_le.2 le)),
    secure_of_punctured hQ simulates h.2 hS hT⟩

/-- Punctured keys against every polynomial give quantum security against every polynomial. -/
theorem polynomial_encryption (hQ : IsUniversal Q) (simulates : Simulates G Q advice)
    (h : AgainstGates.PuncturedEncryption G fun j t => t ^ j) :
    PostQuantumCCAEncryptionExists Q advice Polynomially := by
  obtain ⟨E, key, encrypt, decrypt, secure⟩ := h
  refine ⟨_, _, _, _, isEfficient_toEncryption key encrypt decrypt .self, fun j => ?_⟩
  filter_upwards [eventually_atTop.2 (secure (j * 2 + 1)), eventually_ge_atTop 10000] with t secure large
  refine correct_and_secure hQ simulates secure (Nat.pow_pos (by omega)) ?_
  calc 10000 * (t ^ j) ^ 2 ≤ t * (t ^ j) ^ 2 := Nat.mul_le_mul_right _ large
    _ = t ^ (j * 2 + 1) := by rw [← pow_mul, pow_succ']

/-- Punctured keys at 2^(4t) give quantum security at 2^t. -/
theorem subexponential_encryption (hQ : IsUniversal Q) (simulates : Simulates G Q advice)
    (h : AgainstGates.PuncturedEncryption G fun _ t => 2 ^ (4 * t)) :
    PostQuantumCCAEncryptionExists Q advice (AtSize (2 ^ ·)) := by
  obtain ⟨E, key, encrypt, decrypt, secure⟩ := h
  refine ⟨_, _, _, _, isEfficient_toEncryption key encrypt decrypt .self, ?_⟩
  filter_upwards [eventually_atTop.2 (secure 0), eventually_ge_atTop 7] with t secure large
  refine correct_and_secure hQ simulates secure (Nat.two_pow_pos t) ?_
  calc 10000 * (2 ^ t) ^ 2 ≤ 2 ^ 14 * (2 ^ t) ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ (14 + t * 2) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (4 * t) := Nat.pow_le_pow_right two_pos (by omega)

end ThreeXors.PostQuantum
