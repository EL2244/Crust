import ThreeXors.PublicKeys.CircuitFamilies.PathHidingFromObfuscator
import ThreeXors.PublicKeys.CircuitFamilies.SmallerThanTruthTable
import ThreeXors.PublicKeys.CompressingObfuscator.RemovingErrorByMajority
import Foundations.Prob.XorLemma
import Foundations.Machines

/-! # Path-hiding encodings from compression

A form of Theorem 14.12, with a good string fixed. Compression schemes (`HasTexts`) and a generator give a perfectly
correct compressing obfuscator (`exists_perfect_compressing_obfuscator`), and hence path-hiding encodings of all small
tree programs (`hasEncodings_of_compression`). The margin is that the saving 2^ℓ exceeds a fixed power of the small
parameters. -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Pke.Keys Unif
open scoped Crypto.PolyBd

/-- Removing the error by Lemma 14.7 only raises the overhead `Y` to a larger power. So there is a perfectly correct
obfuscator whose size is at most a fraction Y/2^ℓ of its truth table. -/
theorem exists_perfect_compressing_obfuscator (w : ℕ) : ∃ k, ∀ {p a ℓ n c s S S' Y : ℕ} {ε : ℝ} {G : V n → V n × F2},
    HasTexts w p a ℓ S ε → ShallowStep n c S ε G → 0 < s → Y = (s + a + n + c + 2 ^ p + 2) ^ k → Y ≤ 2 ^ ℓ →
    S' + (2 ^ a) ^ k ≤ S → ∃ l ≤ k * a, ∃ (b M : ℕ) (O : Obf l s n b), O.Errs 0 ∧
      O.Hides S' (((2 ^ a) ^ k : ℕ) * ε) ∧ O.Sized M ((2 ^ a) ^ k) ∧ M * 2 ^ ℓ ≤ Y * 2 ^ l := by
  obtain ⟨u, obf⟩ := exists_obfuscator_below_truth_table w
  obtain ⟨v, perfect⟩ := exists_perfect
  obtain ⟨i, hi⟩ := exists_le_pow_of_polyBd (f := fun B => ((u + 1) * B) ^ v * B ^ u) (by poly_bd)
  refine ⟨i + (2 * u + 2), fun {p a ℓ n c s S S' Y ε G} system step gates hY small room => ?_⟩
  have top := small.trans system.saving_le
  have nonneg := step.secure.nonneg
  -- `B` is the sum of the small parameters, and `Y` covers the overheads of both steps.
  obtain ⟨B, hB⟩ : ∃ B, B = s + a + n + c + 2 ^ p + 2 := ⟨_, rfl⟩
  have base : 2 ≤ B := hB ▸ Nat.le_add_left ..
  have factors : ((u + 1) * B) ^ v * B ^ u ≤ Y :=
    (hi B base).trans ((Nat.pow_le_pow_right (by omega) (i.le_add_right _)).trans (hB ▸ hY).ge)
  -- Every size is bounded by a power of `A = 2 ^ a`.
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ a := ⟨_, rfl⟩
  rw [← hA] at top room ⊢
  have two : 2 ≤ A := base.trans ((Nat.le_self_pow (by omega) B).trans ((hB ▸ hY).ge.trans top))
  have grow {x j : ℕ} (h : x ≤ A ^ j) (le : j ≤ 2 * u + 2) : x ≤ A ^ (i + (2 * u + 2)) :=
    h.trans (Nat.pow_le_pow_right (two_pos.trans_le two) (le_add_left le))
  have level : S' + A ^ u + A ^ u ≤ S := (add_assoc ..).trans_le
    ((Nat.add_le_add_left (grow (add_le_pow_succ two le_rfl le_rfl le_rfl) (by omega)) _).trans room)
  -- Start from a compressing obfuscator with error 1/4.
  obtain ⟨l, length, r, b, M, O, errs, hides, sized, maker⟩ := obf (S' := S' + A ^ u) system step (congrArg (· ^ u) hB)
    (((Nat.le_mul_of_pos_left _ (by positivity)).trans factors).trans small) (hA ▸ level)
  rw [← hA] at hides sized
  -- It is still compressing after it has grown by the factor `X` of Lemma 14.7.
  obtain ⟨X, hX⟩ : ∃ X, X = (l + s + n + c + 2) ^ v := ⟨_, rfl⟩
  replace factors : X * B ^ u ≤ Y := le_trans (Nat.mul_le_mul_right _ (hX.trans_le (Nat.pow_le_pow_left (by
    have := Nat.mul_le_mul_left u (show a ≤ B by have := p.two_pow_pos; omega)
    have := p.two_pow_pos
    rw [add_mul]
    omega) v))) factors
  replace maker : X * M * 2 ^ ℓ ≤ Y * 2 ^ l :=
    (mul_assoc ..).trans_le ((Nat.mul_le_mul_left X maker).trans ((mul_assoc ..).ge.trans (by gcongr)))
  have table : X * M ≤ A ^ u := (Nat.le_of_mul_le_mul_right (maker.trans
      ((Nat.mul_le_mul_right _ small).trans_eq (mul_comm ..))) ℓ.two_pow_pos).trans <| by
    rw [hA, ← pow_mul, mul_comm a]
    exact Nat.pow_le_pow_right two_pos length
  -- Remove the error. It remains to bound the loss and the size of the evaluator.
  obtain ⟨b', O', errs, hides, made, read⟩ := perfect (S' := S') O ⟨step.circ, step.secure.mono
    (Nat.le_of_add_right_le level) (le_mul_of_one_le_left nonneg (by exact_mod_cast Nat.pow_pos (by omega)))⟩
    gates errs hides sized hX (Nat.add_le_add_left table _)
  refine ⟨l, length.trans (Nat.mul_le_mul_right a (by omega)), b', _, O', errs,
    fun x x' same => (hides x x' same).mono le_rfl ?_, ⟨made, read.mono ?_⟩, maker⟩
  · have := grow (mul_le_pow_add table (le_refl (A ^ u))) (by omega)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) nonneg
  · have factor : X ≤ A ^ 1 :=
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans factors).trans (top.trans_eq (pow_one A).symm)
    have := mul_le_pow_add factor (pow_add_pow_le two u 0)
    exact grow this (by omega)

/-- **A form of Theorem 14.12.** With enough margin, every tree program of size `T` has a perfectly correct path-hiding
encoding, whose size and loss are polynomial in 2^a. -/
theorem hasEncodings_of_compression (w : ℕ) : ∃ k, ∀ {p a ℓ n c T S S' : ℕ} {ε : ℝ} {G : V n → V n × F2},
    HasTexts w p a ℓ S ε → ShallowStep n c S ε G → (T + a + n + c + 2 ^ p + 2) ^ k ≤ 2 ^ ℓ →
    (S' + 1) * 2 ^ (k * a) ≤ S → HasEncodings T (2 ^ (k * a)) S' (2 ^ (k * a) * ε) := by
  obtain ⟨u, obf⟩ := exists_perfect_compressing_obfuscator w
  obtain ⟨e, encoding⟩ := Keys.exists_path_hiding_circuits
  obtain ⟨i, hi⟩ := exists_le_pow_of_polyBd (f := fun B => 8 * B * (((u + 2) * B) ^ e + B) ^ u + ((u + 2) * B) ^ e)
    (by poly_bd)
  obtain ⟨j, hj⟩ := exists_le_pow_of_polyBd (f := fun A => 2 * ((A ^ u + A + A ^ u) ^ e * A ^ u)) (by poly_bd)
  refine ⟨i + j + 1, fun {p a ℓ n c T S S' ε G} system step small room σ o d P hP => ?_⟩
  have top := system.saving_le
  have nonneg := step.secure.nonneg
  have lens := hP.lens
  simp only [len_fun, len_F2, Fintype.card_fin, mul_one] at lens
  have sets := p.two_pow_pos
  generalize hB : T + a + n + c + 2 ^ p + 2 = B at small
  have base : 2 ≤ B := by omega
  -- The node program has at most `s` gates. The saving covers the overhead `Y` of an obfuscator for this size.
  obtain ⟨s, hs⟩ : ∃ s, s = ((u + 2) * B) ^ e := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (s + a + n + c + 2 ^ p + 2) ^ u := ⟨_, rfl⟩
  have factors : 8 * B * Y + s ≤ 2 ^ ℓ := by
    have : Y ≤ (s + B) ^ u := hY ▸ Nat.pow_le_pow_left (by omega) u
    refine le_trans ?_ ((hi B base).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans small))
    rw [← hs]
    gcongr
  -- Every size is bounded by a power of `A = 2 ^ a`.
  rw [show ((2 : ℝ) ^ ((i + j + 1) * a)) = (2 ^ ((i + j + 1) * a) : ℕ) by push_cast; rfl]
  rw [mul_comm _ a, pow_mul] at room ⊢
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ a := ⟨_, rfl⟩
  rw [← hA] at top room ⊢
  have two : 2 ≤ A := base.trans ((Nat.le_self_pow (by omega) B).trans (small.trans top))
  obtain ⟨W, hW⟩ : ∃ W, W = (A ^ u + A + A ^ u) ^ e := ⟨_, rfl⟩
  have total : 2 * (W * A ^ u) ≤ A ^ (i + j + 1) := hW ▸ (hj A two).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hWA : W ≤ W * A ^ u := Nat.le_mul_of_pos_right _ (by positivity)
  have hAW : A ^ u ≤ W * A ^ u := Nat.le_mul_of_pos_left _ (hW ▸ by positivity)
  have level : (S' + 1) * W + A ^ u ≤ S :=
    calc _ ≤ (S' + 1) * (W * A ^ u) + (S' + 1) * (W * A ^ u) :=
          add_le_add (by gcongr) (hAW.trans (Nat.le_mul_of_pos_left _ S'.succ_pos))
      _ = (S' + 1) * (2 * (W * A ^ u)) := by ring
      _ ≤ S := le_trans (by gcongr) room
  -- Take a perfectly correct obfuscator. It is 8 (d + 1) times smaller than its truth table.
  obtain ⟨l, length, b, M, O, errs, hides, sized, maker⟩ := obf (S' := (S' + 1) * W) system step (hs ▸ by positivity) hY
    (((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right ..)).trans factors) (hA ▸ level)
  rw [← hA] at hides sized
  have saving : 8 * (d + 1) * M ≤ 2 ^ l := by
    refine Nat.le_of_mul_le_mul_right ?_ ℓ.two_pow_pos
    calc _ ≤ 8 * B * M * 2 ^ ℓ := by gcongr; omega
      _ = 8 * B * (M * 2 ^ ℓ) := by ring
      _ ≤ 8 * B * (Y * 2 ^ l) := by gcongr
      _ = 2 ^ l * (8 * B * Y) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_add_right_le factors)
  -- Theorem 14.10 gives an encoding of size `U`.
  obtain ⟨U, hU⟩ : ∃ U, U = (2 ^ l + s + A ^ u) ^ e := ⟨_, rfl⟩
  have hUW : U ≤ W := by
    have : 2 ^ l ≤ A ^ u := by
      rw [hA, ← pow_mul, mul_comm a]
      exact Nat.pow_le_pow_right two_pos length
    have : s ≤ A := ((Nat.le_add_left ..).trans factors).trans top
    rw [hU, hW]
    gcongr
  have large : (σ + o + d + l + n + (T + c) + 2) ^ e ≤ s := by
    have := Nat.mul_le_mul_left u (show a ≤ B by omega)
    rw [hs, add_mul]
    exact Nat.pow_le_pow_left (by omega) e
  obtain ⟨r', b', E, lens', enc, read, correct, hidden⟩ := encoding P O (d := d) (c := T + c) (S' := S')
    (hP.next.mono (T.le_add_right c)) (hP.out.mono (T.le_add_right c))
    ⟨step.circ.mono (c.le_add_left T), step.secure.mono (Nat.le_of_add_right_le level)
      (le_mul_of_one_le_left nonneg (by exact_mod_cast Nat.pow_pos (by omega)))⟩ errs hides sized
    (by simpa only [len_fun, len_F2, Fintype.card_fin, mul_one] using large) saving hU (Nat.mul_le_mul_left _ hUW)
  -- Its size and the total loss are at most a fixed power of `A`.
  have small : U * A ^ u ≤ A ^ (i + j + 1) :=
    ((Nat.mul_le_mul_right _ hUW).trans (Nat.le_mul_of_pos_left _ two_pos)).trans total
  have le : U ≤ A ^ (i + j + 1) := (Nat.le_mul_of_pos_right _ (by positivity)).trans small
  refine ⟨r', b', E, ⟨lens'.trans le, enc.mono le, read.mono le⟩, correct,
    fun x x' z agree => (hidden x x' z agree).mono le_rfl ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) nonneg

end Pke.Obf
