import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import ThreeXors.Compression.RunningTime.PolynomialTimeCompression
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.PublicKeys.Encryption.PolynomialTimeOnStrings
import ThreeXors.PublicKeys.Encryption.PublishingRandomString

/-! # From scales to security parameters

The general construction gives a scheme for each scale m. As in the proof of Proposition 29.12, for the security
parameter t we take a scale proportional to log t. Security at all levels j m then becomes security against every
polynomial, and security at the level 2^(m/s) becomes security 2^(4t) (`ccaEnd`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Filter Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif

/-- At the scale `m = D log t`, time polynomial in `2^m` is time polynomial in `t`. -/
theorem ptree_scale (D : ℕ) : PTree (Coded.enc : ℕ → Unif.Tree) fun t => budget id (D * Nat.log 2 t) :=
  (show PTree (budget id) fun m => budget id (D * m) from
    PTree.node ((PTime.const D).mulNat ptime_level) (ptime_two_pow_mul D)).pull (Nat.log 2) ptree_budget_log

/-- A map computable in polynomial time has polynomial-size circuits. -/
theorem size_of_polyTime {a b : ℕ → ℕ} {f : Notions.Algorithm a b} (h : Notions.PolyTime f) :
    ∃ i, ∀ᶠ t in atTop, ∀ j, i ≤ j → CircuitObfuscation.Size (a := a t) (b := b t) (f t) (t ^ j) := by
  obtain ⟨ha, hb, B, hB, circ⟩ := polySize_iff.1 (polySize_of_polyTime h)
  obtain ⟨i, -, ev⟩ := exists_eventually_le_pow ((ha.add hb).add hB)
  refine ⟨i, ?_⟩
  filter_upwards [ev, eventually_gt_atTop 0] with t ev pos j le
  have top : a t + b t + B t ≤ t ^ j := le_trans ev (Nat.pow_le_pow_right pos le)
  exact ⟨by omega, by omega, ThreeXors.Bridge.hasCircuit (hasCircuit_iff.2 ((circ t).mono (by omega)))⟩

/-- The schemes of the scales `D log t`, written on strings. They run in polynomial time, and security at the level `β`
becomes security at about `2^β / t^c`. -/
theorem exists_cca_scheme_of_family (F : CcaFamily) (D : ℕ) :
    ∃ (E : ℕ → ThreeXors.Scheme) (a c : ℕ), ThreeXors.PolyTime _ _ (fun t => (E t).key) ∧
      ThreeXors.PolyTime _ _ (fun t => (E t).enc) ∧ ThreeXors.PolyTime _ _ (fun t => (E t).dec) ∧
      ∀ᶠ t in atTop, CircuitObfuscation.Size (E t).key (t ^ a) ∧ CircuitObfuscation.Size (E t).enc (t ^ a) ∧
        ∀ β S, 0 < S → (S + 1) * t ^ c ≤ 2 ^ β → CcaAt F (D * Nat.log 2 t) β → (E t).CCA S := by
  -- Pad all lengths to one polynomial `P`, and join the arguments of each map.
  have time := F.time.pull (fun t => D * Nat.log 2 t) (ptree_scale D)
  obtain ⟨P, long⟩ := (((time.secret.addNat time.key_len).addNat time.coins).addNat time.text).exists_lenExpr_ge
  obtain ⟨E', time', pad⟩ := time.exists_pad (ptime_lenExpr P) long
  obtain ⟨E'', ⟨key, enc, dec⟩, cca⟩ := time'.exists_stringEncryption
  obtain ⟨c, short⟩ := ((PBound.const 4).mul (ptime_lenExpr P).pbound).add (.const 4)
  obtain ⟨i, hi⟩ := size_of_polyTime key
  obtain ⟨i', hi'⟩ := size_of_polyTime enc
  refine ⟨ThreeXors.Bridge.scheme E'', i + i', 2 * c, ThreeXors.Bridge.polyTime key, ThreeXors.Bridge.polyTime enc,
    ThreeXors.Bridge.polyTime dec, ?_⟩
  filter_upwards [hi, hi', eventually_ge_atTop 3] with t hi hi' three
  refine ⟨hi _ (by omega), hi' _ (by omega), fun β S pos room ⟨correct, secure⟩ => ?_⟩
  -- Padding costs the factor `4 P + 4`, which is at most a power of `t`.
  have short : 4 * P.eval t + 4 ≤ t ^ (2 * c) := (short t).trans (pow_le_pow_mul (by rw [size_enc_nat]; nlinarith) c)
  have le : S ≤ 2 ^ β := le_trans (S.le_succ.trans (Nat.le_mul_of_pos_right _ (by omega))) room
  have worse : lv β ≤ 1 / (S : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)
  exact ThreeXors.Bridge.cca E'' t S (cca t S (((pad t).1 _ correct).trans worse) fun σ _ A₁ A₂ h₁ h₂ =>
    ((pad t).2 _ _ _ secure (le_trans (Nat.mul_le_mul_left _ short) room) σ A₁ A₂ h₁ h₂).trans worse)

end Pke.Schemes

open Filter Pke Pke.Schemes in
/-- In the polynomial case the scale is `log t`. In the subexponential case it is `4 s log t`, so that the level is at
least `t²`. -/
theorem Schemes.ccaEnd : Schemes.FamilyGivesEncryption := fun F => by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  refine ⟨fun H => ?_, fun s N hs H => ?_⟩
  · -- Against the size t^j, we use the level 2 (j + 1 + c) log t.
    obtain ⟨E, a, c, key, enc, dec, ev⟩ := exists_cca_scheme_of_family F 1
    refine ⟨E, a, key, enc, dec, fun j => eventually_atTop.1 ?_⟩
    obtain ⟨N, H⟩ := H (2 * (j + 1 + c))
    filter_upwards [ev, tendsto_log_two.eventually_ge_atTop (N + 1), eventually_ge_atTop 2] with
      t ⟨s₁, s₂, sec⟩ large two
    have p : 0 < t ^ j := Nat.pow_pos (by omega)
    refine ⟨s₁, s₂, sec _ _ p ?_ (H _ (by omega))⟩
    rw [one_mul]
    refine le_trans ?_ (pow_le_two_pow_mul_log le_rfl (by omega))
    rw [pow_add, pow_succ]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul_left _ two))
  · -- The level is at least t², and the loss is at most 2^(4t + 1 + ct).
    obtain ⟨E, a, c, key, enc, dec, ev⟩ := exists_cca_scheme_of_family F (s * 4)
    refine ⟨E, a, key, enc, dec, fun _ => eventually_atTop.1 ?_⟩
    filter_upwards [ev, tendsto_log_two.eventually_ge_atTop (N + 1), eventually_ge_atTop (c + 5)] with
      t ⟨s₁, s₂, sec⟩ large big
    have lx : Nat.log 2 t ≤ s * 4 * Nat.log 2 t := Nat.le_mul_of_pos_left _ (by omega)
    have p := Nat.two_pow_pos (4 * t)
    refine ⟨s₁, s₂, sec _ _ p ?_ (H _ (by omega))⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ hs]
    refine le_trans ?_ (pow (pow_le_two_pow_mul_log (C := 2) le_rfl (by omega)))
    refine (Nat.mul_le_mul (show _ ≤ 2 ^ (4 * t + 1) by rw [pow_succ]; omega)
      (pow_le_pow_mul t.lt_two_pow_self.le c)).trans ?_
    rw [← pow_add, sq]
    refine pow (le_trans ?_ (Nat.mul_le_mul_left t big))
    rw [mul_add]
    omega
