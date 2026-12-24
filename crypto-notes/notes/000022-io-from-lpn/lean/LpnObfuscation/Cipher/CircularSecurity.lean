import LpnObfuscation.Cipher.Encryption
import Shared.Cryptography.Noise.Circuits
import Shared.Cryptography.OneWay.Counting

/-! # Circular security (Lemma 10.2)

The hidden bits are a bit `b` followed by the key `σ`. Each of them has two labels, and the parameter of the hint problem
is an encryption under `σ` of the selected labels. A selected label is an affine function of `σ`. So the parameter looks
uniform even to an observer who sees both labels of every bit, and it reveals nothing about `b`. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography

variable {G : GateSet} {D M Q L ρ : ℕ} {μ : ℝ}

/-- Planting uniform labels gives a uniform matrix. -/
theorem ex_planted_unif {V P : Type} [Finite V] [Finite P] [Nonempty P] (c : V → F2) (F : (V → P) → (V → F2 → P) → ℝ) :
    ((unif (V → P)).ex fun ℓ => (planted c ℓ).ex (F ℓ)) = (unif (V → F2 → P)).ex fun Y => F (fun v => Y v (c v)) Y := by
  let join : (V → P) × (V → P) ≃ (V → F2 → P) :=
    { toFun := fun p v b => if b = c v then p.1 v else p.2 v
      invFun := fun Y => (fun v => Y v (c v), fun v => Y v (c v + 1))
      left_inv := fun p => by simp
      right_inv := fun Y => funext₂ fun v b => by
        by_cases h : b = c v
        · simp [h]
        · simp [h, F2.add_one_eq_of_ne h] }
  rw [← ex_unif_equiv join, ex_unif_pair]
  simp [join, planted, ex_law]

/-- An encryption of one label of `M` bits for each hidden bit. -/
abbrev EncryptedLabels (D M ρ : ℕ) : Type := Fin (D + 1) × Fin M → Ciphertext D ρ

def encryptLabels (μ : ℝ) (ρ : ℕ) (σ : Str D) (ℓ : Fin (D + 1) → Str M) : Law (EncryptedLabels D M ρ) :=
  Law.pi fun i => encrypt μ ρ σ (ℓ i.1 i.2)

/-- The circuit of the hint problem decrypts its parameter with its own input. -/
def decryptLabels (p : EncryptedLabels D M ρ × Str (D + 1)) (v : Fin (D + 1)) (l : Fin M) : F2 :=
  decrypt (Fin.tail p.2) (p.1 (v, l))

/-- To an observer who knows both labels of every bit, the encryption of the selected labels looks uniform. -/
theorem LpnHardWith.hides_selected_labels (h : LpnHardWith G D Q μ L) (few : (D + 1) * M * (2 * 2 ^ ρ) ≤ Q) (b : F2)
    (Y : Fin (D + 1) → F2 → Str M) :
    LooksUniform G L ((unif (Str D)).bind fun σ => encryptLabels μ ρ σ fun v => Y v ((Fin.cons b σ : Str _) v)) := by
  refine h.encrypts_own_key (message := fun (i : Fin (D + 1) × Fin M) σ => Y i.1 ((Fin.cons b σ : Str _) i.1) i.2)
    (by simpa using few) fun ⟨v, l⟩ => ?_
  cases v using Fin.cases with
  | zero => exact ⟨0, Y 0 b l, fun σ => by simp⟩
  | succ k =>
    refine ⟨Pi.single k (Y k.succ 0 l + Y k.succ 1 l), Y k.succ 0 l, fun σ => ?_⟩
    rw [single_dotProduct]
    exact (F2.apply_eq (Y k.succ · l) (σ k)).trans (add_comm ..)

theorem not_hintSolved_of_lpn {a : ℕ} (h : LpnHardWith G D Q μ (L + 2)) (few : (D + 1) * M * (2 * 2 ^ ρ) ≤ Q)
    (short : (D + 1) * M ≤ 2 ^ a) (correct : DecryptsWell μ ρ (L + 2 + a)) :
    ¬HintSolved G (decryptLabels (D := D) (M := M) (ρ := ρ)) 0 L := by
  rintro ⟨solver, small, solves⟩
  -- The chance that the solver answers `b` on the parameter `p` and the labels `Y`.
  let guesses (b : F2) (Y : Fin (D + 1) → F2 → Str M) (p : EncryptedLabels D M ρ) := solver.pr fun A => A (p, Y) = b
  let real (b : F2) := (unif _).ex fun Y =>
    ((unif (Str D)).bind fun σ => encryptLabels μ ρ σ fun v => Y v ((Fin.cons b σ : Str _) v)).ex (guesses b Y)
  let ideal (b : F2) := (unif _).ex fun Y => (unif _).ex (guesses b Y)
  -- Unless decryption fails, an encryption of the selected labels is an instance, so the solver finds `b`.
  have finds (b : F2) : 1 / 2 + 1 / 2 ^ L - 1 / 2 ^ (L + 2) ≤ real b := by
    simp only [real, Law.ex_bind]
    rw [Law.ex_comm]
    refine Law.const_le_ex _ fun σ => ?_
    rw [← ex_planted_unif (Fin.cons b σ) fun ℓ Y => (encryptLabels μ ρ σ ℓ).ex (guesses b Y)]
    refine Law.const_le_ex _ fun ℓ => ?_
    have fails := correct.all (ι := Fin (D + 1) × Fin M) (by simpa using short) σ fun i => ℓ i.1 i.2
    have wins (p : EncryptedLabels D M ρ) :
        1 / 2 + 1 / 2 ^ L ≤ (planted (Fin.cons b σ) (decryptLabels (p, Fin.cons b σ))).ex (guesses b · p) :=
      (solves p (Fin.cons b σ)).trans_eq (Law.ex_comm ..)
    rw [Law.ex_comm]
    refine le_trans (sub_le_sub_left fails _) ?_
    rw [Law.pr_eq, ← Law.ex_const (encryptLabels μ ρ σ ℓ) (1 / 2 + 1 / 2 ^ L), encryptLabels, ← Law.ex_sub]
    refine Law.ex_mono _ fun p => ?_
    split_ifs with wrong
    · exact (sub_nonpos.2 ((wins p).trans (Law.ex_le_const _ fun _ => Law.pr_le_one ..))).trans
        (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)
    · have right : decryptLabels (p, Fin.cons b σ) = ℓ := funext₂ fun v l => not_not.1 fun h => wrong ⟨(v, l), h⟩
      rw [sub_zero, ← right]
      exact wins p
  -- It does almost as well on a uniform parameter.
  have hidden (b : F2) : real b ≤ ideal b + 1 / 2 ^ (L + 2) := by
    rw [← sub_le_iff_le_add', ← Law.ex_sub]
    refine Law.ex_le_const _ fun Y => ?_
    simp only [guesses, Law.pr]
    rw [Law.ex_comm _ solver, Law.ex_comm _ solver, ← Law.ex_sub]
    refine Law.ex_le_const_support _ fun A hA => (le_abs_self _).trans ?_
    exact IndistWith.accept (h.hides_selected_labels few b Y) (D := fun p => A (p, Y))
      (((small A hA).comp_proj (by fun_prop)).mono (two_pow_le (by omega))) b
  -- But a uniform parameter does not depend on `b`.
  have blind : ideal 0 + ideal 1 ≤ 1 := by
    simp only [ideal, ← Law.ex_add]
    refine Law.ex_le_const _ fun Y => Law.ex_le_const _ fun p => ?_
    rw [← Law.pr_or_of_disjoint _ fun _ h h' => zero_ne_one (h.symm.trans h')]
    exact Law.pr_le_one ..
  have : (0 : ℝ) < 1 / 2 ^ (L + 2) := by positivity
  linarith [finds 0, finds 1, hidden 0, hidden 1, inv_two_pow_add_self L, inv_two_pow_add_self (L + 1)]

theorem hasCirc_decrypt : HasCirc (fun p : Str D × Ciphertext D ρ => decrypt p.1 p.2)
    (2 * 2 ^ ρ * (2 * D + 1) + (2 * 2 ^ ρ + 2) ^ 3) := by
  refine hasCirc_majority_of (fun j => ?_) (by simp)
  have product : HasCirc (fun p : Str D × Ciphertext D ρ => (p.2 j).1 ⬝ᵥ p.1) _ :=
    ringCirc_F2.dotProduct (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  exact (HasCirc.op (s := 0) (· + ·) (IsProj.hasCirc (by fun_prop)) product).mono (by simp)

/-- **Lemma 10.2.** LPN gives circular security. -/
theorem circular_security_of_lpn {x y : ℕ} (h : LpnHardWith G D (2 ^ (2 * y)) μ (L + 2)) (hD : D ≤ 2 ^ x)
    (hy : 3 * (x + ρ + 2) ≤ y) (correct : DecryptsWell μ ρ (L + 2 + 2 * y)) :
    HasCircularSecurity G (2 ^ y) ((2 ^ y) ^ 3) L := by
  -- `B` bounds the length of the key and the number of votes.
  obtain ⟨B, key, votes, cube⟩ : ∃ B, D + 1 ≤ B ∧ 2 * 2 ^ ρ + 2 ≤ B ∧ B ^ 3 ≤ 2 ^ y := by
    refine ⟨2 ^ (x + ρ + 2), ?_, ?_, by rw [← pow_mul]; exact two_pow_le (by omega)⟩ <;>
    · rw [pow_add, pow_add]; nlinarith [Nat.two_pow_pos x, Nat.two_pow_pos ρ]
  have votes' : 2 * 2 ^ ρ ≤ B := by omega
  have four : 4 ≤ B := by have := Nat.two_pow_pos ρ; omega
  have le (k : ℕ) (hk : k ≤ 3) : B ^ k ≤ 2 ^ y := (Nat.pow_le_pow_right (by omega) hk).trans cube
  have hidden : D + 1 ≤ 2 ^ y := key.trans (by simpa using le 1 (by omega))
  have square : 2 ^ (2 * y) = 2 ^ y * 2 ^ y := by rw [two_mul, pow_add]
  have circuit : HasCirc (decryptLabels (D := D) (M := 2 ^ y) (ρ := ρ)) _ :=
    .pi_const fun v => .pi_const fun l =>
      hasCirc_decrypt.comp_proj (f := fun p : EncryptedLabels D _ ρ × Str (D + 1) => (Fin.tail p.2, p.1 (v, l)))
        (by fun_prop)
  refine ⟨_, inferInstance, inferInstance, inferInstance, D, _, _, hidden, circuit, ?_,
    not_hintSolved_of_lpn h ?_ (by rw [square]; gcongr) correct⟩
  · simp only [len_fun, len_prod, len_F2, Fintype.card_prod, Fintype.card_fin, mul_one]
    calc _ ≤ B * (2 ^ y * (B * (2 * B) + B ^ 3)) + B * 2 ^ y * (B * B) := by gcongr; omega
      _ = 2 ^ y * (B ^ 3 * (B + 3)) := by ring
      _ ≤ 2 ^ y * (2 ^ y * 2 ^ y) := by gcongr; exact le_trans (by nlinarith) (le 2 (by omega))
      _ = _ := by ring
  · calc _ ≤ B * 2 ^ y * B := by gcongr
      _ = B ^ 2 * 2 ^ y := by ring
      _ ≤ _ := by rw [square]; exact Nat.mul_le_mul_right _ (le 2 (by omega))

end LpnObfuscation
