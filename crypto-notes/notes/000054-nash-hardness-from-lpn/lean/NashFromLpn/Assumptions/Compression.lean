import NashFromLpn.Assumptions.Circuits
import NashFromLpn.Assumptions.Companions
import Shared.Complexity.PolyTime.Calculus.Budget
import Shared.Cryptography.Efficient

/-!
# The obfuscators of Theorem 10.5 are compressing

At the scale `m` their circuits have at most `2 ^ (k m)` gates, where `k` does not depend on the number `l` of inputs. So for
`l = (k + 1) m` they are smaller than the truth table by a factor of `2 ^ m`, and the loss `2 ^ l` in their security is only
polynomial.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography PathHiding

variable {hardness : Hardness} {m₀ : ℕ}

/-- What is written down in time `2 ^ O(m)` has the size `2 ^ O(m)`. -/
theorem exists_work_le {setup : ∀ t : Sizes m₀, Law (CircuitObfuscator t.l t.s)} (fast : PSample Sizes.code setup) :
    ∃ k, ∀ t, ∀ O ∈ (setup t).support, O.work ≤ 2 ^ (k * t.m) := by
  obtain ⟨coins, O, few, fast, drawn⟩ := fast
  have hl : PTime (Sizes.code (m₀ := m₀)) fun t => t.l := Sizes.ptime.snd.fst
  have hs : PTime (Sizes.code (m₀ := m₀)) fun t => t.s := Sizes.ptime.snd.snd.fst
  have work : PTime (ext Sizes.code fun t => Str (coins t)) fun p => (O p.1 p.2).work := by unfold CircuitObfuscator.work; ptime
  obtain ⟨M, polynomial, bound⟩ := work.pbound.exists_forall_le (by ptime)
  have short (t : Sizes m₀) : t.code.size ≤ 15 * 2 ^ t.m := by
    have := t.fit
    have := t.m.lt_two_pow_self
    change (enc t.m).size + ((enc t.l).size + ((enc t.s).size + (enc (2 ^ t.m)).size + 1) + 1) + 1 ≤ _
    simp only [size_enc_nat]
    omega
  have table : PTime (fun t : Sizes m₀ => enc (2 ^ t.m)) fun t => 2 ^ t.m := PTree.self
  obtain ⟨k, power⟩ := (polynomial.pull_of_size id (((PBound.const 15).mul table.pbound).of_le short)).exists_le_pow
    fun t => Nat.le_self_pow (by have := t.fit; omega) 2
  refine ⟨k, fun t _ possible => ?_⟩
  obtain ⟨w, rfl⟩ := mem_support_law.1 (drawn t ▸ possible)
  exact (bound ⟨t, w⟩).trans ((power t).trans (pow_mul' ..).ge)

/-- Either kind of hardness has `k m` bits to spare. -/
theorem Hardness.Holds.with_margin {Secure : ℕ → ℕ → Prop} (holds : hardness.Holds Secure) (k : ℕ) :
    hardness.Holds fun m β => β ≤ 2 ^ m ∧ Secure m (β + k * m) :=
  holds.reduce (k + 1) 0 fun m _ β small secure => ⟨small, secure m le_rfl _ (by grind)⟩

/-- For `s` gates we take `l = k m` inputs. The scale `m` is `log s`, plus a constant that takes care of small `s`. -/
theorem exists_scale (m₀ k : ℕ) : ∃ (m : ℕ → ℕ) (fit : ∀ s, m₀ < m s ∧ k * m s ≤ 2 ^ m s ∧ s ≤ 2 ^ m s) (c : ℕ),
    (∀ s, k * m s ≤ c * Nat.log 2 s + c) ∧ PTree enc fun s => Sizes.code ⟨m s, k * m s, s, fit s⟩ := by
  obtain ⟨m₁, few⟩ := Filter.eventually_atTop.1 (show ∀ᶠ m : ℕ in .atTop, k * m ≤ 2 ^ m by growth)
  have log : PTime enc fun s => (Nat.log 2 s, 2 ^ Nat.log 2 s) := ptree_budget_log
  have scale := log.fst.addNat (.const (m₀ + m₁ + 1))
  have table : PTime enc fun s => 2 ^ (Nat.log 2 s + (m₀ + m₁ + 1)) := (log.snd.mulNat (.const _)).congr fun _ => pow_add ..
  refine ⟨fun s => Nat.log 2 s + (m₀ + m₁ + 1), fun s => ⟨by grind, few _ (by grind), ?_⟩, k * (m₀ + m₁ + 1),
    fun s => by grind, scale.pair (((PTime.const k).mulNat scale).pair (PTime.self.pair table))⟩
  exact (Nat.lt_pow_succ_log_self one_lt_two s).le.trans (Nat.pow_le_pow_right two_pos (by grind))

/-- **Proposition 10.6,** the obfuscator. -/
theorem Hardness.Obfuscators.compressing (obfuscators : hardness.Obfuscators) : CompressingObfuscatorExists hardness.level := by
  obtain ⟨m₀, _, Secure, obfuscators, holds⟩ := obfuscators
  obtain ⟨setup, fast, good⟩ := exists_setup obfuscators
  obtain ⟨k, work⟩ := exists_work_le fast
  obtain ⟨m, fit, c, logarithmic, known⟩ := exists_scale m₀ (k + 1)
  let sizes (s : ℕ) : Sizes m₀ := ⟨m s, (k + 1) * m s, s, fit s⟩
  refine ⟨c, fun s => (k + 1) * m s, fun s => setup (sizes s), (Sizes.ptime.pull sizes known).snd.fst.polyTime, logarithmic,
    samplable_iff.2 (fast.pull sizes known), (holds.with_margin (k + 1)).level ?monotonic m (fun s => (fit s).2.2) ?_⟩
  case monotonic =>
    exact fun _ _ _ _ _ h hS hε => (Law.pr_mono _ fun _ => mt fun ⟨compressing, correct, hides⟩ =>
      ⟨compressing, correct, fun c c' same => (hides c c' same).mono hS hε⟩).trans (h.trans hε)
  intro s pos β secure
  have compressing (O) (possible : O ∈ (setup (sizes s)).support) : (O.work : ℝ) ≤ 2 ^ ((k + 1) * m s) / s := by
    rw [le_div_iff₀ (Nat.cast_pos.2 pos), add_one_mul, pow_add]
    exact_mod_cast Nat.mul_le_mul (work _ O possible) (fit s).2.2
  have loss : (2 ^ ((k + 1) * m s) / 2 ^ (β + (k + 1) * m s) : ℝ) = 1 / (2 ^ β : ℕ) := by rw [pow_add]; push_cast; field_simp
  have rare : (1 / 2 ^ 2 ^ m s : ℝ) ≤ 1 / (2 ^ β : ℕ) := by
    exact_mod_cast one_div_natCast_le β.two_pow_pos (Nat.pow_le_pow_right two_pos secure.1)
  refine le_trans (Law.pr_mono_support _ fun O possible => mt fun ⟨correct, hides⟩ => ?_) ((good (sizes s) _ secure.2).trans rare)
  exact ⟨compressing O possible, correct,
    fun c c' same => (hides c c' same).mono (Nat.pow_le_pow_right two_pos (β.le_add_right _)) loss.le⟩

end NashFromLpn
