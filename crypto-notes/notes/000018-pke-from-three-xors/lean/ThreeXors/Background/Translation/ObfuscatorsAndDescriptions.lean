import ThreeXors.Background.Circuits.PlacementOnUniversalTopology
import ThreeXors.Background.Translation.EquivalenceOfIndistinguishability
import ThreeXors.PublicKeys.PathHiding.MonotonicityOfEncodings
import ThreeXors.Statements.LocalGenerators
import Foundations.Bridge.Written
import Foundations.Math.Diagonal
import Foundations.PolyTime.Bridge.Regime
import Foundations.Machines

/-! # From the library's obfuscators to the working definitions

An obfuscator (Definition 12.49) in the library's sense is one in the working definitions, with the same correctness,
size and security. The file ends by passing from path-hiding encodings whose sizes are powers of two to ones whose sizes
are powers of t. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitObfuscation
open ThreeXors ThreeXors.Bridge Pke Pke.Obf Filter

/-- A description computes the same map in both definitions. -/
theorem run_eq {l t : Nat} (c : Code l t) : run c = Notions.Description.run (n := l) (s := t) (m := t) c :=
  funext fun x => funext fun o => (wire_eq (n := l) (s := t) (m := t) c x _).symm

/-- The library's obfuscator at the size t, as an obfuscator of the working definitions. -/
def toWorkingObfuscator {l : ℕ → ℕ} (O : Notions.Obfuscator l) (t : ℕ) : Obfuscator (l t) t :=
  ⟨O.coins t, O.len t, O.obf t, O.eval t⟩

/-- Perfect correctness carries over. -/
theorem toWorkingObfuscator_keeps {l : ℕ → ℕ} {O : Notions.Obfuscator l} {t : ℕ}
    (h : ∀ (c : Notions.Description (l t) t t) ρ x, O.eval t (Fin.append (O.obf t (Fin.append c ρ)) x) = c.run x) :
    (toWorkingObfuscator O t).Keeps := fun c ρ x => by
  rw [append_fun, run_eq]
  exact h c ρ x

/-- Security at S carries over. -/
theorem toWorkingObfuscator_hides {l : ℕ → ℕ} {O : Notions.Obfuscator l} {t S : ℕ}
    (h : ∀ c c' : Notions.Description (l t) t t, c.run = c'.run →
      Notions.Indistinguishable (fun ρ => O.obf t (Fin.append c ρ)) (fun ρ => O.obf t (Fin.append c' ρ)) S) :
    (toWorkingObfuscator O t).Hides S := fun c c' e => by
  rw [append_fun]
  rw [run_eq, run_eq] at e
  exact (LPN.ind_iff (full_bits _) (full_bits _)).2 (h c c' e)

/-- A bound on the inputs, outputs and gates of a map carries over, and may be increased. -/
theorem working_size_of_library {p q : ℕ} {f : Notions.Bits (Fin p) → Notions.Bits (Fin q)} {S T : ℕ} (le : S ≤ T)
    (h : p ≤ S ∧ q ≤ S ∧ Notions.HasCircuit f S) : Size (a := p) (b := q) f T :=
  let ⟨s, hs, r⟩ := hasCircuit h.2.2
  ⟨h.1.trans le, h.2.1.trans le, s, hs.trans le, r⟩

/-- Obfuscation for all circuits, of polynomial size and 2^t-secure, carries over. One polynomial bounds both the
obfuscator and the evaluator. -/
theorem working_obfuscation_of_library (h : Notions.Obfuscation) : Obfuscation := by
  obtain ⟨O, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, correct, secure⟩ := h
  obtain ⟨N, secure⟩ := eventually_atTop.1 secure
  -- One polynomial bounds the sizes of both maps.
  have up {i : ℕ} (hi : i ≤ a + b) (t : ℕ) : Crypto.poly i t ≤ t ^ (a + b + 1) + (a + b + 1) := by
    unfold Crypto.poly
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · have : 0 ^ i ≤ 1 := by cases i <;> simp
      omega
    · have := Nat.pow_le_pow_right pos (show i ≤ a + b + 1 by omega)
      omega
  exact ⟨toWorkingObfuscator O, a + b + 1, N,
    fun t => ⟨working_size_of_library (up (by omega) t) (ha t), working_size_of_library (up (by omega) t) (hb t)⟩,
    fun t => toWorkingObfuscator_keeps (correct t), fun t ht => toWorkingObfuscator_hides (secure t ht)⟩

/-- Obfuscation for circuits with A log t inputs, of a size that does not depend on A, carries over. -/
theorem working_shortObfuscation_of_library (h : Notions.ShortInputObfuscation) : ShortObfuscation := by
  obtain ⟨a, h⟩ := h
  refine ⟨a, fun A => ?_⟩
  obtain ⟨O, ⟨-, ⟨g, C, val, small, -⟩, correct, secure⟩, eval⟩ := h A
  refine ⟨toWorkingObfuscator O, fun t => toWorkingObfuscator_keeps (correct t), fun j => eventually_atTop.1 ?_⟩
  filter_upwards [small, eval, secure j] with t small eval secure
  -- The bound on the obfuscator's circuit covers the inputs and outputs of both maps as well.
  have small' : 4 * (A * t.log2 + t + t) ^ 2 + O.coins t + g.eval t + O.len t ≤ t ^ a := small
  have sq : A * t.log2 + t + t ≤ (A * t.log2 + t + t) ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨⟨working_size_of_library le_rfl
    ⟨?_, ?_, g.eval t + O.len t, by omega, C t, fun k => .inr (.inr (Fin.natAdd _ k)), fun x k => val t x k⟩,
    working_size_of_library le_rfl ⟨?_, ?_, eval⟩⟩, toWorkingObfuscator_hides secure⟩
  · show 4 * (A * t.log2 + t + t) ^ 2 + O.coins t ≤ _
    omega
  · show O.len t ≤ _
    omega
  · show O.len t + A * t.log2 ≤ _
    omega
  · omega

/-- Tree programs of depth and size 2^m have path-hiding encodings of size 2^(cm) that are secure at level β. -/
abbrev Enc (c m β : ℕ) : Prop := HasEncodings (2 ^ m) (2 ^ (c * m)) (2 ^ β) (1 / ((2 ^ β : ℕ) : ℝ))

/-- For m = D log t, these give S-secure encodings of size t^(cD) for the programs of size t^j, if 2j ≤ D and S ≤
2^β. -/
theorem hasEncodings_of_atLevel {c D j β S t : ℕ} (h : Enc c (D * Nat.log 2 t) β) (hD : 2 * j ≤ D)
    (large : 1 ≤ Nat.log 2 t) (pos : 0 < t) (hS : 0 < S) (le : S ≤ 2 ^ β) :
    HasEncodings (t ^ j) (t ^ (c * D)) S (1 / (S : ℝ)) := by
  refine h.mono (pow_le_two_pow_mul_log hD large) ?_ le
    (one_div_le_one_div_of_le (by exact_mod_cast hS) (by exact_mod_cast le))
  rw [← mul_assoc, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos.ne') _

end CircuitObfuscation
