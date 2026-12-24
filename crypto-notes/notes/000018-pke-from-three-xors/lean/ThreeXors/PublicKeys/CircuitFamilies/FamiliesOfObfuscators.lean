import ThreeXors.Background.Translation.CircuitsFromGateLists
import ThreeXors.PublicKeys.CircuitFamilies.ObfuscatorByThresholds
import Foundations.Math.Diagonal
import Foundations.Notions.ObfuscationLevels
import Foundations.Machines

/-! # One obfuscator for each size

The obfuscators for single sizes and levels of security are assembled into families of circuits of polynomial size.
Polynomially secure path-hiding encodings give obfuscation for logarithmically many inputs
(`PolynomialEncodings.shortInputObfuscation`), and subexponentially secure ones give obfuscation for all circuits
(`SubexponentialEncodings.obfuscation`). -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Pke.Keys Filter Crypto
open Notions hiding Bits Circuit Family
open scoped Crypto.PolyBd

/-- A sequence of obfuscators as one family, whose maps read their two arguments from a single string. -/
@[reducible] def toObfuscator {l : ℕ → ℕ} (O : ∀ t, Σ r b, Obf (l t) t r b) : Obfuscator l where
  coins t := (O t).1
  len t := (O t).2.1
  obf t (z : V (4 * (l t + t + t) ^ 2 + (O t).1)) := (O t).2.2.obf (left z, right z)
  eval t (z : V ((O t).2.1 + l t)) := (O t).2.2.eval (left z, right z)

/-- If each level `C` of security is reached for all large `t` within one size t^e, then a single family reaches all
levels. For each `t` it takes an obfuscator of a level that grows with `t`, and the identity if there is none. -/
private theorem exists_diagonal_obfuscator {l : ℕ → ℕ} (hl : PolyBd l) {e : ℕ} {S : ℕ → ℕ → ℕ}
    (h : ∀ C, ∀ᶠ t in atTop, ∃ (r b : ℕ) (O : Obf (l t) t r b), O.Errs 0 ∧
      (∀ C' ≤ C, O.Hides (S t C') (1 / S t C')) ∧ r + b ≤ t ^ e ∧ HasCirc O.obf (t ^ e) ∧ HasCirc O.eval (t ^ e)) :
    ∃ O : Obfuscator l, (PolySize O.obf ∧ PolySize O.eval) ∧
      (∀ t (c : Description (l t) t t) ρ x, O.eval t (Fin.append (O.obf t (Fin.append c ρ)) x) = c.run x) ∧
      (∀ t, HasCircuit (O.obf t) (t ^ e)) ∧
      (∀ᶠ t in atTop, O.coins t + O.len t ≤ t ^ e ∧ HasCircuit (O.eval t) (t ^ e)) ∧
      ∀ C, ∀ᶠ t in atTop, ∀ c c' : Description (l t) t t, c.run = c'.run →
        Indistinguishable (fun ρ => O.obf t (Fin.append c ρ)) (fun ρ => O.obf t (Fin.append c' ρ)) (S t C) := by
  -- The size `Z` also allows for the identity, whose evaluator is the universal circuit.
  obtain ⟨u, universal⟩ := Kdm.exists_hasCirc_run
  let Z (t : ℕ) := t ^ e + 4 * (l t + t + t) ^ 2 + (l t + t + t + 2) ^ u
  have hZ : PolyBd Z := by unfold Z; poly_bd
  -- Choose one obfuscator for each `t`: always correct and small, and secure at each level from some `t` on.
  obtain ⟨O, all, large⟩ := exists_diagonal (α := fun t => Σ r b, Obf (l t) t r b)
    (fun t O => O.2.2.Errs 0 ∧ O.1 + O.2.1 ≤ Z t ∧ HasCirc O.2.2.obf (t ^ e) ∧ HasCirc O.2.2.eval (Z t))
    (fun t C O => O.2.2.Hides (S t C) (1 / S t C) ∧ O.1 + O.2.1 ≤ t ^ e ∧ HasCirc O.2.2.eval (t ^ e))
    (fun t => ⟨⟨0, _, Prod.fst, fun p => Description.run (s := t) p.1 p.2⟩, fun c x j => by simp [Law.pr],
      by simp only [Z]; omega, IsProj.id.fst.hasCirc, (universal ..).mono (Nat.le_add_left ..)⟩)
    fun C => (h C).mono fun t ⟨r, b, O, errs, hides, lens, obf, eval⟩ =>
      ⟨⟨r, b, O⟩, ⟨errs, by simp only [Z]; omega, obf, eval.mono (by simp only [Z]; omega)⟩,
        fun C' le => ⟨hides C' le, lens, eval⟩⟩
  -- Joining the arguments into one string changes neither the sizes nor the security.
  have obf (t) : HasCirc ((toObfuscator O).obf t) (t ^ e) :=
    (all t).2.2.1.comp_proj (f := fun z => (left z, right z)) (by fun_prop)
  have eval (t) {s} (h : HasCirc (O t).2.2.eval s) : HasCirc ((toObfuscator O).eval t) s :=
    h.comp_proj (f := fun z => (left z, right z)) (by fun_prop)
  have coins : PolyBd fun t => (O t).1 := hZ.of_le fun t => (Nat.le_add_right ..).trans (all t).2.1
  have text : PolyBd fun t => (O t).2.1 := hZ.of_le fun t => (Nat.le_add_left ..).trans (all t).2.1
  refine ⟨toObfuscator O, ⟨polySize_iff.2 ⟨.add (by poly_bd) coins, text, _, PolyBd.var.pow e, obf⟩,
      polySize_iff.2 ⟨text.add hl, .var, Z, hZ, fun t => eval t (all t).2.2.2⟩⟩, fun t c ρ x => funext fun j => ?_,
    fun t => hasCircuit_iff.2 (obf t), (large 0).mono fun t h => ⟨h.2.1, hasCircuit_iff.2 (eval t h.2.2)⟩,
    fun C => (large C).mono fun t h c c' same => indistinguishable_iff.2 ?_⟩
  · simpa only [left_append, right_append] using (all t).1.eq c ρ x j
  · simpa only [left_append, right_append] using h.1 c c' same

/-- With at most `t` inputs, the size of the threshold program is bounded by `t ^ (2 * k)`. -/
theorem program_le {l t : ℕ} (k : ℕ) (short : l ≤ t) (large : 3 ≤ t) : (l + t + 2) ^ k ≤ t ^ (2 * k) :=
  pow_le_pow_mul (by nlinarith) k

/-- Security `S` with a loss 2^l gives security `S'` whenever 2^l S' ≤ S. -/
theorem hides_mono {l s r b S S' : ℕ} {O : Obf l s r b} (h : O.Hides S (2 ^ l * (1 / S))) (pos : 0 < S')
    (le : 2 ^ l * S' ≤ S) : O.Hides S' (1 / S') := fun c c' same =>
  (h c c' same).mono ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos l)).trans le)
    (mul_one_div_le_one_div pos (by exact_mod_cast le))

/-- With A log t inputs the loss is t^A, which polynomial security can pay. The size of the encodings does not depend on
their security, so it does not depend on A. -/
theorem PolynomialEncodings.shortInputObfuscation (h : PolynomialEncodings) : ShortInputObfuscation := by
  obtain ⟨k, obf⟩ := HasEncodings.exists_obf
  obtain ⟨e, h⟩ := h (2 * k)
  refine ⟨e + 3, fun A => ?_⟩
  have hl : PolyBd fun t => A * t.log2 := (LenExpr.mul (.const A) (.log2 .var)).polyBd
  have short : ∀ᶠ t in atTop, A * t.log2 ≤ t := by
    simp only [Nat.log2_eq_log_two]
    growth
  -- Encodings with security t^(A+C) give obfuscators with security t^C.
  obtain ⟨O, efficient, correct, maker, large, indist⟩ := exists_diagonal_obfuscator hl (e := e) (S := fun t C => t ^ C)
    fun C => by
      filter_upwards [h (A + C), short, eventually_ge_atTop 3] with t h short large
      obtain ⟨r, b, O, errs, hides, sized⟩ := obf h (program_le k short large)
      refine ⟨r, b, O, errs, fun C' le => hides_mono (by exact_mod_cast hides) (by positivity) ?_, sized⟩
      rw [mul_comm A, pow_mul, pow_add]
      gcongr
      exact Nat.log2_self_le (by omega)
  -- The inputs, gates and outputs of the obfuscator number at most t^(e+3).
  have lens := polySize_iff.1 efficient.1
  refine ⟨O, ⟨efficient, Sanity.writtenCircuits_polySize lens.1 lens.2.1 (.pow .var e) maker ?_, correct, indist⟩,
    (large.and (eventually_gt_atTop 0)).mono fun t h =>
      hasCircuit_mono h.1.2 (Nat.pow_le_pow_right h.2 (e.le_add_right 3))⟩
  have room : ∀ᶠ t in atTop, 4 * (3 * t) ^ 2 + 2 * t ^ e ≤ t ^ (e + 3) := by growth
  filter_upwards [large, short, room] with t large short room
  have : (A * t.log2 + t + t) ^ 2 ≤ (3 * t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [Pi.add_apply, LenExpr.eval]
  omega

/-- With t inputs the loss is 2^t, and security 2^(t²) leaves 2^t. -/
theorem SubexponentialEncodings.obfuscation (h : SubexponentialEncodings) : Obfuscation := by
  obtain ⟨k, obf⟩ := HasEncodings.exists_obf
  obtain ⟨e, h⟩ := h (2 * k)
  obtain ⟨O, efficient, correct, -, -, indist⟩ := exists_diagonal_obfuscator PolyBd.var (e := e) (S := fun t _ => 2 ^ t)
    fun C => by
      filter_upwards [h, eventually_ge_atTop 3] with t h large
      obtain ⟨r, b, O, errs, hides, sized⟩ := obf h (program_le k le_rfl large)
      refine ⟨r, b, O, errs, fun _ _ => hides_mono (by exact_mod_cast hides) (by positivity) ?_, sized⟩
      rw [← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)
  exact ⟨O, efficient, correct, indist 0⟩

end Pke.Obf
