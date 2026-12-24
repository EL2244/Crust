import PermutablePRP.Tests
import Shared.Cryptography.PublicKey.Obfuscation

/-!
# The obfuscator `iO(1^λ, 1^s, ·)`

The assumption is about circuits with equally many inputs, gates and outputs. Padding turns it into an obfuscator for programs
on `n` bits with at most `s` gates.
-/

noncomputable section
namespace PermutablePRP.Trapdoor
open Complexity Cryptography Shared

/-- `PerfectObfuscationExists`, against the tests `C`. -/
def ObfuscationAgainst (C : Tests) (L : Level) : Prop :=
  ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n n (Str (p n))), Obfuscator.IsEfficient O ∧ (∀ n, (O n).Correct 0) ∧
    L fun n S ε => ∀ D D', D.run = D'.run → C.Indist S ε ((O n).obf D) ((O n).obf D')

/-- The tests `C` cannot tell apart the obfuscations of two circuits for one function, each with at most `s` gates. -/
def HidesCircuit (C : Tests) {n : ℕ} {P : Type} [Bits P] (O : ProgramObfuscator (Str n) (Str n) P) (s S : ℕ) (ε : ℝ) : Prop :=
  ∀ D D' (f : Str n → Str n), D.1 ≤ s → D'.1 ≤ s → Implements D f → Implements D' f → C.Indist S ε (O.obf D) (O.obf D')

theorem HidesCircuit.mono {C : Tests} {n s S T : ℕ} {P : Type} [Bits P] {O : ProgramObfuscator (Str n) (Str n) P} {ε δ : ℝ}
    (h : HidesCircuit C O s S ε) (hS : T ≤ S) (hε : ε ≤ δ) : HidesCircuit C O s T δ :=
  fun D D' f le le' eq eq' => (h D D' f le le' eq eq').mono hS hε

theorem HidesCircuit.of_le {C : Tests} {n s t S : ℕ} {P : Type} [Bits P] {O : ProgramObfuscator (Str n) (Str n) P} {ε : ℝ}
    (h : HidesCircuit C O s S ε) (ht : t ≤ s) : HidesCircuit C O t S ε :=
  fun D D' f le le' => h D D' f (le.trans ht) (le'.trans ht)

theorem ObfuscationAgainst.programs {C : Tests} {L : Level} [L.IsStandard] (h : ObfuscationAgainst C L) {s : ℕ → ℕ}
    (hs : PolyBounded s) : ∃ (p : ℕ → ℕ) (O : ∀ n, ProgramObfuscator (Str n) (Str n) (Str (p n))),
      ProgramObfuscator.IsEfficient O ∧ (∀ n, (O n).Correct (s n) 0) ∧ L fun n => HidesCircuit C (O n) (s n) := by
  obtain ⟨p, O, efficient, correct, hides⟩ := h
  obtain ⟨N, hN, large⟩ := (pbound_of_polyBounded (hs.add .id)).exists_ptime
  have gates (n) : s n ≤ N n := (Nat.le_add_right ..).trans (large n)
  have inputs (n) : n ≤ N n := (Nat.le_add_left ..).trans (large n)
  have space : PSpace enc Str := by ptime
  have positions := space.idx
  have read := space.read
  refine ⟨_, fun n => (O (N n)).programs (Str n) (Str n), ⟨?_, ?_⟩,
    fun n => ((correct _).programs (by simpa using inputs n) (by simpa using inputs n)).of_le (gates n), ?_⟩
  · dsimp only [Obfuscator.programs]
    efficient [efficient.obf.call]
  · dsimp only [Obfuscator.programs]
    efficient [efficient.eval.call₂]
  refine Level.imp (Level.comp (k := N) (c := 1) hides (by monotonic) (.of_forall (by simpa using inputs))) (by monotonic)
    (.of_forall fun n S ε h D D' f le le' eq eq' => h _ _ (funext fun z => ?_))
  obtain ⟨x, hx⟩ := LinearBits.surj (α := Str n) (Padding.read z)
  rw [Padding.run_circuit (le.trans (gates n)), Padding.run_circuit (le'.trans (gates n)), ← hx]
  exact congrArg _ ((eq x).trans (eq' x).symm)

end PermutablePRP.Trapdoor
