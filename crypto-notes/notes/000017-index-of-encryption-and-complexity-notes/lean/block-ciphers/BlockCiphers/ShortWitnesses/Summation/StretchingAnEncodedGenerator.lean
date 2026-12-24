import BlockCiphers.SchemeSecurity.Background.Translation.SumsOfArithmeticCircuits
import BlockCiphers.ShortWitnesses.Summation.PseudorandomOneTimePads

/-! A generator from l to l⁴ bits whose output bits have randomized encodings supplies the encodings and, by
repeated doubling, the long pseudorandom strings that the reduction uses (`sec_gen`). Security at a size S ≥ l⁴
forces S ≤ 2^(l+1) (`le_two_pow_of_indistinguishable`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

variable {l E S : ℕ} {G : Key l → Fin (l ^ 4) → F2}

/-- A generator cannot be secure at a size beyond the order of its number of keys: S ≤ 2 ^ (l + 1). -/
theorem le_two_pow_of_indistinguishable (hG : Notions.Indistinguishable G id S) (hl : 2 ≤ l) (hS : l ^ 4 ≤ S) :
    S ≤ 2 ^ (l + 1) := by
  have point {n : ℕ} (a : Fin n → F2) : (unif (Fin n → F2)).pr (· = a) = 1 / 2 ^ n := by simp [pr_unif_eq]
  have test (a : Fin (l ^ 4) → F2) : (if a = G 0 then (1 : F2) else 0) = 1 ↔ a = G 0 := by simp
  -- the test that checks for the output at the key 0
  have adv := (le_abs_self _).trans (indistinguishable_iff.1 hG _ ((hasCirc_eq_const (G 0)).mono (by simpa using hS)))
  simp only [test, pr_law, id, point] at adv
  have real := (unif (Key l)).pr_mono (E := (· = 0)) (E' := fun k => G k = G 0) fun _ e => congrArg G e
  have long : l < l ^ 4 := by simpa using Nat.pow_lt_pow_right hl (show 1 < 4 by omega)
  have ideal : (1 : ℝ) / 2 ^ l ^ 4 ≤ 1 / 2 ^ (l + 1) := by gcongr; exacts [one_le_two, long]
  have halves : (1 : ℝ) / 2 ^ l = 1 / 2 ^ (l + 1) + 1 / 2 ^ (l + 1) := by ring
  rw [point] at real
  have : (1 : ℝ) / 2 ^ (l + 1) ≤ 1 / S := by linarith
  exact_mod_cast (one_div_le_one_div (by positivity) (Nat.cast_pos.2 (by omega))).1 this

theorem sec_gen {s d : ℕ} (hG : Notions.Indistinguishable G id S)
    (enc : ∀ i, Notions.HasEncoding (fun z : Option (Fin l) → F2 => z none + G (fun j => z (some j)) i) E)
    (hl : 24 ≤ l) (hS : l ^ 4 ≤ S) (hd : l ≤ 2 ^ d) (hd' : d ≤ 2 * l) (hs : s + (2 * s + 1) * (l * E) ^ 8 ≤ S) :
    Sec l s (d * 2 ^ d * (1 / S)) (2 ^ d) ((l * E) ^ 8) ∧ Gen l s (d * 2 ^ d * (1 / S)) E G := by
  have secure : Pseudorandom S (1 / S) G := indistinguishable_iff.1 hG
  have enc' (i) : HasEnc (fun p : F2 × Key l => p.1 + G p.2 i) E := hasEnc_add_of_hasEncoding (g := (G · i)) (enc i)
  -- the error term
  have two : 2 ≤ d := (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega)
  have pos : (0 : ℝ) < S := Nat.cast_pos.2 (lt_of_lt_of_le (by positivity) hS)
  have small : (l : ℝ) / 2 ^ l ≤ d * 2 ^ d * (1 / S) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) pos]
    have := Nat.mul_le_mul hd (le_two_pow_of_indistinguishable hG (by omega) hS)
    have := Nat.mul_le_mul_right (2 ^ d * 2 ^ l) two
    exact_mod_cast (show l * S ≤ d * 2 ^ d * 2 ^ l by rw [pow_succ] at *; nlinarith)
  have gen : Gen l s (d * 2 ^ d * (1 / S)) E G := by
    refine ⟨secure.mono (by omega) (le_mul_of_one_le_left (by positivity) ?_), enc', le_trans ?_ small, hl⟩
    · exact_mod_cast Nat.mul_pos (by omega) (Nat.two_pow_pos d)
    · gcongr
      exact Nat.one_le_cast.2 (by omega)
  have hE := gen.one_le
  -- 2 l output bits are read by the doubling map
  obtain ⟨e⟩ : Nonempty (F2 × Fin l ↪ Fin (l ^ 4)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have : 2 ≤ l ^ 3 := le_trans (by omega) (Nat.le_self_pow three_ne_zero l)
    simpa [pow_succ l 3] using Nat.mul_le_mul_right l this
  have circ : HasCirc (fun k b i => G k (e (b, i))) (2 * (l * (E + E * (5 * (1 + l + 1) ^ 3)))) := by
    simpa using HasCirc.pi_const fun b => HasCirc.pi_const fun i =>
      (enc' (e (b, i))).hasCirc.comp_proj (f := fun k : Key l => (0, k)) (by fun_prop)
  have size : d * (2 * (l * (E + E * (5 * (1 + l + 1) ^ 3)))) ≤ (l * E) ^ 8 :=
    calc _ ≤ 2 * l * (2 * (l * (E * l ^ 3 + E * (5 * (2 * l) ^ 3)))) := by
          gcongr
          exacts [Nat.le_mul_of_pos_right _ (by positivity), by omega]
      _ = 164 * l ^ 5 * E ^ 1 := by ring
      _ ≤ l ^ 3 * l ^ 5 * E ^ 8 := by
          gcongr
          exacts [le_trans (by norm_num) (Nat.pow_le_pow_left hl 3), by omega]
      _ = _ := by ring
  exact ⟨.of_doubling (secure.restrict e.injective).curry circ size hs (by omega)
    (Nat.pow_pos (Nat.mul_pos (by omega) hE)) small, gen⟩

end Pke.Kdm
