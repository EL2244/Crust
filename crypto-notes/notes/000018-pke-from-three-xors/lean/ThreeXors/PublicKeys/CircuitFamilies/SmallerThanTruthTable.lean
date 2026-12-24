import ThreeXors.Compression.Decoding.WeakeningCorrectness
import ThreeXors.PublicKeys.CircuitFamilies.ObfuscatorFromShortEncodings
import Foundations.Math.ExpBounds
import Foundations.Machines

/-! # An obfuscator smaller than the truth table

The first step in the proof of Theorem 14.12. Compression schemes that save a factor 2^ℓ (`HasTexts`) give an obfuscator
with error 1/4 that saves the same factor, up to a polynomial overhead (`exists_obfuscator_below_truth_table`). We take
enough copies of each encoding to make the decoding error small, and enough slices to amortize the work on the seeds. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Obf

open Pke.Keys Unif
open scoped Crypto.PolyBd

/-- The majority of at least Y 2^(2j) copies of bias 2^-j errs with probability at most 1/Y. -/
private theorem majority_error_mul_le_one {Y j N : ℕ} (h : Y * 2 ^ (2 * j) ≤ N) :
    Y * (1 - (1 / 2 ^ j) ^ 2 : ℝ) ^ N ≤ 1 := by
  have eq : (1 / 2 ^ j : ℝ) ^ 2 = 1 / 2 ^ (2 * j) := by rw [one_div_pow, ← pow_mul, mul_comm]
  have one : (1 / 2 ^ (2 * j) : ℝ) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  rw [eq]
  calc _ ≤ Real.exp Y * Real.exp (-(1 / 2 ^ (2 * j))) ^ N := by
        gcongr
        · linarith [Real.add_one_le_exp (Y : ℝ)]
        · linarith [Real.add_one_le_exp (-(1 / 2 ^ (2 * j) : ℝ))]
    _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff, mul_neg, mul_one_div, add_neg_nonpos_iff,
          le_div_iff₀ (by positivity)]
        exact_mod_cast h

/-- There is a number 2^b - 1 of copies that brings the decoding error below 1/Y₁, where `Y₁` is the overhead of the
obfuscator, and keeps the total overhead polynomial. -/
private theorem exists_copies_within_overhead (u v : ℕ) : ∃ i, ∀ {p B Y₁ : ℕ}, 2 ≤ B → 2 ^ p ≤ B → 0 < Y₁ →
    Y₁ ≤ ((2 * u + 4) * B) ^ v →
    ∃ b, Y₁ * 2 ^ (2 * (2 * p + 25)) ≤ 2 ^ b - 1 ∧ 2 * Y₁ * 2 ^ (p + b + u) ≤ B ^ i := by
  obtain ⟨i, hi⟩ := exists_le_pow_of_polyBd (f := fun B =>
    2 * ((2 * u + 4) * B) ^ v * (B * (2 * (((2 * u + 4) * B) ^ v * (B ^ 4 * 2 ^ 50))) * 2 ^ u)) (by poly_bd)
  refine ⟨i, fun {p B Y₁} two sets pos le => ⟨_, Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self one_lt_two _), ?_⟩⟩
  have few := Nat.pow_log_le_self 2 (show Y₁ * 2 ^ (2 * (2 * p + 25)) ≠ 0 by positivity)
  generalize Nat.log 2 _ = b at few
  rw [show 2 * (2 * p + 25) = p * 4 + 50 by ring, pow_add, pow_mul] at few
  refine le_trans ?_ (hi B two)
  rw [pow_add, pow_add, pow_succ']
  gcongr
  exact few.trans (by gcongr)

/-- If there are more slices than gates `Z₀` for the seeds, the obfuscator saves the factor 2^ℓ that one compressed
encoding saves, up to the overhead `Y`. -/
private theorem obfuscator_size_le_table {m N ℓ Y Y₁ Z₀ Q cells : ℕ} (seeds : Z₀ < 2 ^ m) (pos : 0 < Q * cells)
    (factors : 2 * Y₁ * Q ≤ Y) (saving : cells * 2 ^ ℓ ≤ 2 ^ N) :
    Y₁ * (Z₀ + 2 ^ m * (Q * cells) + 1) * 2 ^ ℓ ≤ Y * 2 ^ (m + N) :=
  have := Nat.le_mul_of_pos_right (2 ^ m) pos
  calc _ ≤ Y₁ * (2 * (2 ^ m * (Q * cells))) * 2 ^ ℓ := by gcongr; omega
    _ = 2 * Y₁ * Q * (2 ^ m * (cells * 2 ^ ℓ)) := by ring
    _ ≤ Y * (2 ^ m * 2 ^ N) := by gcongr
    _ = _ := by rw [pow_add]

/-- If the saving 2^ℓ is at least the polynomial overhead `Y`, there is an obfuscator for `s` gates with error 1/4 whose
size `M` is at most a fraction Y/2^ℓ of its truth table. The truth table, the evaluator and the loss in security are
polynomial in 2^a. -/
theorem exists_obfuscator_below_truth_table (u : ℕ) : ∃ k, ∀ {p a ℓ n c s S S' Y : ℕ} {ε : ℝ} {G : V n → V n × F2},
    HasTexts u p a ℓ S ε → ShallowStep n c S ε G → Y = (s + a + n + c + 2 ^ p + 2) ^ k → Y ≤ 2 ^ ℓ →
    S' + (2 ^ a) ^ k ≤ S → ∃ l ≤ k * a, ∃ (r b M : ℕ) (O : Obf l s r b), O.Errs (1 / 4) ∧
      O.Hides S' (((2 ^ a) ^ k : ℕ) * ε) ∧ O.Sized M ((2 ^ a) ^ k) ∧ M * 2 ^ ℓ ≤ Y * 2 ^ l := by
  obtain ⟨v, obf⟩ := exists_compressing_obfuscator_circuit
  obtain ⟨i, copies⟩ := exists_copies_within_overhead u v
  refine ⟨i + (4 * u + 3), fun {p a ℓ n c s S S' Y ε G} system step hY small room => ?_⟩
  have top := small.trans system.saving_le
  obtain ⟨N, cells, card, pos, saving, texts⟩ := system
  have one (j : ℕ) : 0 < 2 ^ j := Nat.two_pow_pos j
  have nonneg := step.secure.nonneg
  -- An input has 2ua + 1 bits for the slice and `N` bits for the point. The obfuscator has the overhead `Y₁`.
  obtain ⟨l, hl⟩ : ∃ l, l = 2 * u * a + 1 + N := ⟨_, rfl⟩
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, Y₁ = (l + s + n + c + 2 ^ (p + 1) + 2) ^ v := ⟨_, rfl⟩
  have factor : 0 < Y₁ := hY₁ ▸ by positivity
  -- With 2^b - 1 copies, the decoding error is below 1/Y₁.
  obtain ⟨b, many, factors⟩ := copies (p := p) (B := s + a + n + c + 2 ^ p + 2) (Nat.le_add_left ..)
    ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) factor
    (hY₁.trans_le (Nat.pow_le_pow_left (by rw [hl, pow_succ]; nlinarith [one p]) v))
  replace factors := factors.trans ((Nat.pow_le_pow_right (by positivity) (i.le_add_right _)).trans hY.ge)
  clear hY copies
  -- Every size is bounded by a power of `A = 2 ^ a`.
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ a := ⟨_, rfl⟩
  rw [← hA] at top room ⊢
  have copies : 2 ^ (p + b + 1) ≤ A :=
    calc _ = 2 * 1 * (2 ^ (p + b) * 1) := by ring
      _ ≤ 2 * Y₁ * (2 ^ (p + b) * 2 ^ u) := by gcongr; exacts [factor, one u]
      _ ≤ A := (pow_add 2 _ u ▸ factors).trans top
  have two : 2 ≤ A := le_trans (Nat.le_self_pow (Nat.succ_ne_zero _) 2) copies
  have ha : 0 < a := Nat.pos_of_ne_zero fun h => by simp [hA, h] at two
  have hY₁A : Y₁ ≤ A ^ 1 := ((Nat.le_mul_of_pos_left _ two_pos).trans
    ((Nat.le_mul_of_pos_right _ (one _)).trans factors)).trans (top.trans_eq (pow_one A).symm)
  have length : l ≤ (2 * u + 2) * a := by rw [add_mul]; omega
  have table : 2 ^ l ≤ A ^ (2 * u + 2) := by
    rw [hA, ← pow_mul, mul_comm a]
    exact Nat.pow_le_pow_right two_pos length
  -- There are more slices than gates `Z₀` for the seeds, so the size `M` of the obfuscator is below the truth table.
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀, Z₀ = (2 ^ (p + b + 1) * 2 ^ a) ^ u := ⟨_, rfl⟩
  have seeds : Z₀ ≤ A ^ (2 * u) := by
    rw [hZ₀, ← hA, pow_mul, sq]
    gcongr
  have seeds_pos : 0 < Z₀ := hZ₀ ▸ by positivity
  have maker := obfuscator_size_le_table (m := 2 * u * a + 1) (Z₀ := Z₀)
    (seeds.trans_lt (by rw [hA, ← pow_mul, mul_comm a]; exact Nat.pow_lt_pow_succ one_lt_two))
    (Nat.mul_pos (one _) pos) factors saving
  generalize hM : Y₁ * _ = M at maker
  rw [← hl] at maker
  have hMA : M ≤ A ^ (2 * u + 2) := (Nat.le_of_mul_le_mul_right (maker.trans
    ((Nat.mul_le_mul_right _ small).trans_eq (mul_comm ..))) (one ℓ)).trans table
  have grow {x j : ℕ} (h : x ≤ A ^ j) (le : j ≤ 4 * u + 3) : x ≤ A ^ (i + (4 * u + 3)) :=
    h.trans (Nat.pow_le_pow_right (two_pos.trans_le two) (le_add_left le))
  -- Take the compression scheme with this number of copies, and apply Proposition 14.6.
  have level : S' + M + Z₀ ≤ S := (add_assoc ..).trans_le
    ((Nat.add_le_add_left (grow (add_le_pow_succ two hMA seeds (by omega)) (by omega)) _).trans room)
  obtain ⟨n₁, n₂, r, r', Ω, A', R, T', _, _, _, _, _, _, _, _, _, _, _, _, T, lens, correct, hidden, sized⟩ :=
    texts b (S' + M) Z₀ hZ₀ level
  obtain ⟨r₀, b₀, O, errs, hides, made, read⟩ := obf (S' := S') T correct hidden sized
    ⟨⟨step.circ, step.secure.mono (Nat.le_of_add_right_le level)
      (le_mul_of_one_le_left nonneg (by exact_mod_cast seeds_pos))⟩, step.prog⟩ (one _) (lens ▸ hl) hY₁
    (majority_error_mul_le_one many) hM.symm le_rfl
  -- It remains to bound the loss and the size of the evaluator.
  refine ⟨l, length.trans (Nat.mul_le_mul_right a (by omega)), r₀, b₀, M, O, errs,
    fun x x' same => (hides x x' same).mono le_rfl ?_, ⟨made, read.mono ?_⟩, maker⟩
  · have := grow (mul_le_pow_add (mul_le_pow_add hY₁A table) seeds) (by omega)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) nonneg
  · rw [add_comm]
    exact grow (add_le_pow_succ two hMA (mul_le_pow_add hY₁A seeds) (by omega)) (by omega)

end Pke.Obf
