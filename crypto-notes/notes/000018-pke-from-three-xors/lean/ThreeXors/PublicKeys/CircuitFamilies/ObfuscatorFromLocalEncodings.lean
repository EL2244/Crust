import ThreeXors.Background.Circuits.RunningDescriptions
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies
import Foundations.Machines

/-! # The compressing obfuscator, from any local encodings

A form of Proposition 14.6 that takes the conclusion of Lemma 14.4 as a hypothesis (`HasWires`), wherever the local
encodings come from. It encodes the universal circuit, and bounds all overheads by one power of the small parameters
(`exists_obf_of_hasWires`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

open Unif
open scoped Crypto.PolyBd

/-- The conclusion of Lemma 14.4 with the exponent `v`, for a generator with `n` bits and size `c`: every circuit has a
local encoding of polynomial size, provided that this size is at most `Y`. -/
def HasWires (v n c Y S : ℕ) (ε : ℝ) : Prop :=
  ∀ {X : Type} [Bits X] {o : ℕ} {g : X → V o} {s S' Z : ℕ}, HasCirc g s →
    Z = (len X + len (V o) + s + n + c + 2) ^ v → Z ≤ Y → S' + Z ≤ S →
    ∃ (r e : ℕ) (w : Wires X r e) (dec : V e → V o), r + e ≤ Z ∧ HasCirc dec Z ∧ (∀ x ρ, dec (w.enc x ρ) = g x) ∧
      ∀ x x', g x = g x' → law (w.enc x) ≈[S', Z * ε] law (w.enc x')

/-- A compression scheme and local encodings give an obfuscator with error 1/4 and size M = Y (Z₀ + 2^m Z₁ + 1), where
2^m is the number of slices. The loss in advantage is Y 2^l. -/
theorem exists_obf_of_hasWires (v : ℕ) : ∃ k, ∀ {Ω K K' A R T : Type} [Bits Ω] [AddCommGroup Ω] [LinearBits Ω]
    [Finite Ω] [Bits K] [AddCommGroup K] [LinearBits K] [Finite K] [Bits K'] [AddCommGroup K'] [LinearBits K']
    [Finite K'] [Bits A] [Bits R] [AddCommGroup R] [LinearBits R] [Finite R] [Bits T] [AddCommGroup T] [LinearBits T]
    {m n₁ n₂ l s n c D Z₀ Z₁ Z₂ S S' Y M : ℕ} {ε ν : ℝ} (X : SeededTexts (V n₁) (V n₂) Ω K K' A R T),
    X.Correct D ν → X.Secure S ε → X.Sized Z₀ Z₁ Z₂ → HasWires v n c Y S ε → 0 < D → l = m + (n₁ + n₂) →
    Y = (l + s + n + c + D + 2) ^ k → Y * ν ≤ 1 → M = Y * (Z₀ + 2 ^ m * Z₁ + 1) → S' + M ≤ S →
    ∃ (r b : ℕ) (O : Obf l s r b), O.Errs (1 / 4) ∧ O.Hides S' (Y * 2 ^ l * ε) ∧ O.Sized M (Y * Z₂ + M) := by
  obtain ⟨u, universal⟩ := Kdm.exists_hasCirc_run
  obtain ⟨k, hk⟩ := exists_le_pow_of_polyBd (f := fun b => ((4 * (2 * b) ^ 2 + 4 * b + (2 * b) ^ u) ^ v + b) ^ 12)
    (by poly_bd)
  refine ⟨k, fun {Ω K K' A R T} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m n₁ n₂ l s n c D Z₀ Z₁ Z₂ S S' Y M ε ν X
    correct secure sized wires pos hl hY rare hM room => ?_⟩
  subst hl hM
  -- Encode the map that evaluates a description at a translated point.
  have circ := hasCirc_shifted (f := runCut (m := m) (n₁ := n₁) (n₂ := n₂) (s := s))
    ((universal _ s s).comp_proj
      (f := fun p : _ × _ × _ × _ => (p.1, Fin.append p.2.1 (Fin.append p.2.2.1 p.2.2.2))) (by fun_prop))
  have encode {S'} := wires (S' := S') circ rfl
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one] at encode
  -- `N` bounds the small parameters and the size `Z` of the local encoding, and `Y` is at least N^12.
  generalize hb : m + (n₁ + n₂) + s + n + c + D + 2 = b at hY
  generalize hZ : (_ + n + c + 2) ^ v = Z at encode
  obtain ⟨N, hZN, hbN, hN⟩ : ∃ N, Z ≤ N ∧ b ≤ N ∧ N ^ 12 ≤ Y := by
    refine ⟨Z + b, by omega, by omega, le_trans ?_ ((hk b (by omega)).trans hY.ge)⟩
    have code : (m + (n₁ + n₂) + s + s) ^ 2 ≤ (2 * b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have gates : (m + (n₁ + n₂) + s + s + 2) ^ u ≤ (2 * b) ^ u := Nat.pow_le_pow_left (by omega) u
    rw [← hZ]
    gcongr (?_ ^ v + b) ^ 12
    omega
  have two : 2 ≤ N := by omega
  -- The security `S` covers the reductions for both the local encoding and the compression.
  replace room : S' + N ^ 12 * (Z₀ + 2 ^ m * Z₁ + 1) ≤ S := le_trans (by gcongr) room
  have work : N ^ 3 * (Z₀ + 2 ^ m * Z₁ + 1) + Z ≤ N ^ 12 * (Z₀ + 2 ^ m * Z₁ + 1) := by monomial_bound two
  obtain ⟨r, e, w, dec, few, decode, right, hidden⟩ := encode (S' := S' + N ^ 3 * (Z₀ + 2 ^ m * Z₁ + 1))
    (hZN.trans ((Nat.le_self_pow (by omega) N).trans hN)) (by omega)
  -- Compress the local encoding.
  have := secure.coin.nonneg
  obtain ⟨r', b', O, errs, hides, ⟨g, maker, sum⟩, reader⟩ := compressing_obfuscator_of_local_encoding
    X correct secure sized pos
    (decode.mono hZN) right (fun x x' h => (hidden x x' h).mono le_rfl (by gcongr)) (by omega) (few.trans hZN)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (correct.nonneg pos)).trans rare) room
  exact ⟨r', b', O, errs, fun c c' same => (hides c c' same).mono le_rfl (by gcongr),
    ⟨g, maker, sum.trans (by gcongr)⟩, reader.mono (by gcongr)⟩

end Pke.Keys
