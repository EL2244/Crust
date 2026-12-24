import LpnObfuscation.General.Covers
import LpnObfuscation.General.Obfuscators
import LpnObfuscation.General.Schemes
import LpnObfuscation.General.Weaker

/-! # The construction resists all attackers that the extra gates cover (Section 12, Step 4)

Correctness and running time do not refer to attackers. The security of an obfuscator compares two laws that circuits of size
`2 ^ O(n₁)` draw, so it passes from the gates to the attackers with a loss of `O(n₁)` levels. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography
open ThreeXors.PostQuantum (HasSampler)
open Generic (Large)

variable {G : GateSet} {V : Attackers} {κ c₀ c : ℕ}

theorem Covers.hides {l t p β s : ℕ} {O : Obfuscator l t t (Str p)} (covers : Covers G V c)
    (small : ∀ C, HasSampler (O.obf C) (2 ^ s)) (h : HidesWith G O (2 ^ (c * (β + s + 1))) (1 / 2 ^ (c * (β + s + 1)))) :
    V.Hides O (2 ^ β) (1 / 2 ^ β) := fun C C' same =>
  have small (C) := sampler_mono (small C) (two_pow_le (show s ≤ β + s + 1 by omega))
  (covers.indist (by omega) (small C) (small C') (h C C' same)).mono (two_pow_le (by omega)) (inv_two_pow_le (by omega))

theorem HidesWith.mono {l t p S S' : ℕ} {ε ε' : ℝ} {O : Obfuscator l t t (Str p)} (h : HidesWith G O S ε) (hS : S' ≤ S)
    (hε : ε ≤ ε') : HidesWith G O S' ε' := fun C C' same => (h C C' same).mono hS hε

/-- Circuits of size `2 ^ O(n₁)` draw the obfuscations, with or without the string. -/
theorem exists_samplers {O : ∀ q : Task, SetupObfuscator q.l q.t} (h : SetupObfuscator.Computed (Task.code κ) O)
    (large : Large κ c₀) : ∃ d, ∀ q : Task, q.Fits c₀ →
      (∀ w C, HasSampler (((O q).given w).obf C) (2 ^ (d * q.P.coordinates κ))) ∧
        ∀ C, HasSampler ((O q).plain.obf C) (2 ^ (d * q.P.coordinates κ)) := by
  obtain ⟨s, hs, given⟩ := sampler_of_psample (f := fun q (x : Str (O q).stringLength × _) => ((O q).given x.1).obf x.2) h.obf
    ((PSpace.cube h.string).bounded.prod h.circuits)
  obtain ⟨s', hs', plain⟩ := sampler_of_psample (f := fun q => (O q).plain.obf) h.plain_obf h.circuits
  obtain ⟨d, le⟩ := Task.exists_exponent (hs.add hs') large
  exact ⟨d, fun q fits => ⟨fun w C => sampler_mono (given q (w, C)) ((Nat.le_add_right ..).trans (le q fits)),
    fun C => sampler_mono (plain q C) ((Nat.le_add_left ..).trans (le q fits))⟩⟩

/-- **Theorem 8.6 for the attackers `V`.** -/
theorem Covers.construction (covers : Covers G V c) (large : Large κ c₀) (h : Quoted.Construction G κ c₀) :
    ∃ loss, Construction V G κ c₀ loss := by
  obtain ⟨a₀, a, encrypts, obfuscates⟩ := h
  obtain ⟨O, computed, good⟩ := exists_obfuscators (κ := κ) (c₀ := c₀) obfuscates
  obtain ⟨d, sampled⟩ := exists_samplers computed large
  -- For the level `β` against `V`, we ask for a level `γ` against `G`.
  obtain ⟨loss, pos, level⟩ : ∃ loss > 0, ∀ (P : Parameters) (β l : ℕ), P.Valid c₀ → ∃ γ,
      c * (β + d * P.coordinates κ + 1) < γ ∧ β ≤ γ ∧ γ + l ≤ loss * (β + l + P.coordinates κ) ∧
        a * (γ + l + P.coordinates κ) ≤ loss * (β + l + P.coordinates κ) := by
    refine ⟨(a + 1) * (c * (d + 1) + 2), by positivity, fun P β l valid => ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, P.coordinates κ = n + 1 := ⟨P.coordinates κ - 1, by have := valid.le_coordinates large; omega⟩
    have linear : c * (β + d * (n + 1) + 1) + β + 1 + l + (n + 1) ≤ (c * (d + 1) + 2) * (β + l + (n + 1)) :=
      Nat.le.intro (k := c * (d * (β + l) + l + n) + β + l + n) (by ring)
    rw [hn, mul_assoc]
    exact ⟨c * (β + d * (n + 1) + 1) + β + 1, by omega, by omega, le_trans (by omega) (Nat.le_mul_of_pos_left _ a.succ_pos),
      Nat.mul_le_mul a.le_succ linear⟩
  refine ⟨loss, large, pos, ?encryption, ?withSetup, ?plain⟩
  case encryption =>
    intro T P affordable
    obtain ⟨E, fast, good⟩ := exists_schemes (c₀ := c₀) encrypts affordable
    refine ⟨_, _, _, _, fast, fun i valid => ⟨(good i valid).1, fun β meets => ?_⟩⟩
    obtain ⟨γ, above, -, -, enough⟩ := level (P i) β 0 valid
    have enough := le_trans (Nat.mul_le_mul_left a (Nat.add_le_add_right above.le _)) enough
    obtain ⟨secure, punctured⟩ := (good i valid).2 _ ⟨enough.trans meets.level, meets.both enough⟩
    exact (covers.cca (by omega) secure punctured).mono (two_pow_le (by omega)) (inv_two_pow_le (by omega))
  case withSetup =>
    intro α _ T l t P affordable hl ht
    let task (i : α) : Task := ⟨P i, l i, t i⟩
    have code := PTree.node affordable.code ((hl.ptime.pair ht.ptime).pull id (PTime.paddedBy_self (T := T)))
    refine ⟨fun i => O (task i), (computed.pull task code).runsIn (clocked_of_constructible affordable.constructible),
      fun i valid pos inputs size => ?_⟩
    have fits : (task i).Fits c₀ := ⟨valid, inputs, size⟩
    refine le_trans (Law.pr_mono _ fun w => mt fun ⟨correct, hides⟩ => ⟨correct, fun β meets => ?_⟩) (good _ fits pos)
    obtain ⟨γ, above, -, -, enough⟩ := level (P i) β (l i) valid
    exact covers.hides ((sampled _ fits).1 w) ((hides γ (meets.both enough)).mono (two_pow_le above.le) (inv_two_pow_le above.le))
  case plain =>
    intro T P affordable
    let task (n : ℕ) : Task := ⟨P n, n, n⟩
    have code := PTree.node affordable.code ((PTime.paddedBy_self (T := T)).pair PTime.paddedBy_self)
    have clock := clocked_of_constructible affordable.constructible
    refine ⟨fun n => O (task n), (computed.pull task code).runsIn clock, (computed.pull task code).plain_runsIn clock,
      fun n pos valid β meets => ?_⟩
    obtain ⟨γ, above, high, low, enough⟩ := level (P n) β n valid
    have short := low.trans meets.level
    have fits : (task n).Fits c₀ := ⟨valid, (Nat.le_add_left ..).trans short, (Nat.le_add_left ..).trans short⟩
    have rare := (good _ fits pos).trans (inv_two_pow_le ((Nat.le_add_right ..).trans short))
    have correct := (Law.pr_mono _ fun w => mt And.left).trans rare
    have hides := (O (task n)).hides_plain (G := G) (S := 2 ^ γ) (ε := 1 / 2 ^ γ) (by positivity)
      (rare.trans' (Law.pr_mono _ fun w => mt fun h => h.2 γ (meets.both enough)))
    exact ⟨correct.trans (inv_two_pow_le high), covers.hides (sampled _ fits).2 (hides.mono (two_pow_le above.le)
      ((add_le_add (inv_two_pow_le above) (inv_two_pow_le above)).trans_eq (inv_two_pow_add_self _)))⟩

end LpnObfuscation
