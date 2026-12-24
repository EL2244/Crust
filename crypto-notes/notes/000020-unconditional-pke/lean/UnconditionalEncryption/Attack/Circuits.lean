import UnconditionalEncryption.Attack.Tables
import UnconditionalEncryption.Guessing
import UnconditionalEncryption.KeyLength
import UnconditionalEncryption.Statements.Attacks
import Shared.LinearAlgebra.Limits

/-!
# Circuits break the scheme (Proposition 15.1)

The look-ups of one word length have `k N ν ≤ n` bits. Eve writes out the tables, by sorting, with `O(p k N ν)` gates, where
`p ≤ (n / ℓ)^(1/400)` (`Attack/Tables`). She then tries all puzzles, with far fewer than `k N ν` gates (`Attack/FromTables`).
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter Real
set_option synthInstance.maxSize 2048
set_option exponentiation.threshold 512

/-- The order in which the bits are listed makes no difference to a circuit. -/
theorem exists_reader {X : Type} [AddCommGroup X] [Bits X] [LinearBits X] {m : ℕ} (σ : Fin m ≃ Idx X) :
    ∃ read : Str m → X, IsProj read ∧ ∀ x, read (listBits σ x) = x :=
  ⟨(listBitsEquiv σ).symm, fun i => .inl ⟨⟨σ.symm i, ()⟩, funext fun s => (bit_bitsEquiv_symm i fun i => s (σ.symm i)).symm⟩,
    (listBitsEquiv σ).symm_apply_apply⟩

/-- So the attack on a design is an attack on its circuits. -/
theorem Implementation.exists_readers {ℓ : ℕ} {D : Design ℓ} {S : Scheme ℓ} (I : Implementation D S) :
    ∃ (key : Str S.pkLength → D.PublicKey) (text : Str S.ctLength → D.Ciphertext), IsProj key ∧ IsProj text ∧
      ∀ x m y, D.decryptFromTables (D.expand (key (S.publicKey x))) (text (S.encrypt (S.publicKey x) m y)) = m := by
  obtain ⟨key, keyWires, key_eq⟩ := exists_reader I.pk
  obtain ⟨text, textWires, text_eq⟩ := exists_reader I.ct
  refine ⟨key, text, keyWires, textWires, fun x m y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x', listBits I.genCoins x' = x := (listBitsEquiv I.genCoins).surjective x
  obtain ⟨γ, rfl⟩ : ∃ γ, listBits I.encCoins γ = y := (listBitsEquiv I.encCoins).surjective y
  rw [I.publicKey_eq, I.encrypt_eq, key_eq, text_eq, D.decryptFromTables_encrypt]

/-- Trying all puzzles costs about `p³⁷⁵ ℓ` gates, while the look-ups have about `p⁴⁰⁰ ℓ / log² p` bits. -/
theorem eventually_puzzles_le (c₀ A : ℕ) : ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → ∀ D : Design ℓ, D.IsStandard c₀ n p →
    2048 * ((p + 1) ^ 20 * (A * (D.k * D.protocol.N ^ 5) + (c₀ + 1) * ℓ)) ≤
      D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N := by
  obtain ⟨K, K_eq⟩ : ∃ K, K = 2 ^ 159 := ⟨_, rfl⟩
  filter_upwards [Design.eventually_estimates c₀, eventually_ge_atTop 1,
    eventually_ge_atTop (2 ^ 32 * (A * c₀ * K ^ 5 + c₀ + 1))] with p estimates pos large n ℓ regime D std
  have N_le := (estimates n ℓ regime D std).N_le
  have lt_lookups := (estimates n ℓ regime D std).lt_lookups
  rw [← K_eq] at N_le
  generalize D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N = bits at lt_lookups
  have puzzles : A * (D.k * D.protocol.N ^ 5) + (c₀ + 1) * ℓ ≤ A * (c₀ * ℓ * (K * p ^ 75) ^ 5) + (c₀ + 1) * ℓ * p ^ 375 :=
    Nat.add_le_add (Nat.mul_le_mul_left A (Nat.mul_le_mul std.k_le (Nat.pow_le_pow_left N_le 5)))
      (Nat.le_mul_of_pos_right _ (by positivity))
  refine Nat.le_of_mul_le_mul_left (c := 2 * p ^ 2) ?_ (by positivity)
  calc _ ≤ 2 * p ^ 2 * (2048 * ((2 * p) ^ 20 * (A * (c₀ * ℓ * (K * p ^ 75) ^ 5) + (c₀ + 1) * ℓ * p ^ 375))) := by
        gcongr _ * (_ * (?_ ^ 20 * ?_)); omega
    _ = 2 ^ 32 * (A * c₀ * K ^ 5 + c₀ + 1) * (p ^ 397 * ℓ) := by ring
    _ ≤ p ^ 3 * (p ^ 397 * ℓ) := Nat.mul_le_mul_right _ (large.trans (Nat.le_self_pow three_ne_zero p))
    _ = p ^ 400 * ℓ := by ring
    _ ≤ 2 * (bits * Nat.clog 2 p ^ 2) := regime.le.trans lt_lookups.le
    _ ≤ 2 * (bits * p ^ 2) := by gcongr; exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    _ = 2 * p ^ 2 * bits := by ring

/-- The whole attack has `O(p n)` gates. -/
theorem eventually_hasCirc_attack (c₀ : ℕ) : ∃ C, ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → ∀ D : Design ℓ, D.IsStandard c₀ n p →
    HasCirc (fun x : D.PublicKey × D.Ciphertext => D.decryptFromTables (D.expand x.1) x.2) (C * p * n) := by
  obtain ⟨C, expanding⟩ := hasCirc_expand c₀
  obtain ⟨A, decrypting⟩ := hasCirc_decryptFromTables
  refine ⟨C + 1, ?_⟩
  filter_upwards [eventually_puzzles_le c₀ A, eventually_lookups_le c₀ 1, eventually_ge_atTop 1]
    with p puzzles lookups pos n ℓ regime D std
  have input : IsProj fun x : D.PublicKey × D.Ciphertext => x := .id
  have attack := (decrypting D std).comp (((expanding D std pos).comp_proj input.fst).prodMk (input.snd.hasCirc (s := 0)))
  dsimp only at attack
  replace lookups : D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N ≤ n :=
    (Nat.le_mul_of_pos_right _ D.lengths.succ_pos).trans ((one_mul _).ge.trans (lookups n ℓ regime D std))
  replace puzzles := ((Nat.le_mul_of_pos_left _ (Nat.pow_pos p.succ_pos)).trans (Nat.le_mul_of_pos_left _ (by norm_num))).trans
    (puzzles n ℓ regime D std)
  exact attack.mono (by linarith only [puzzles, lookups, Nat.mul_le_mul_left (C * p) lookups, Nat.le_mul_of_pos_left n pos])

/-- **Proposition 15.1, for circuits.** -/
theorem broken_by_circuits : BrokenByCircuits := by
  rintro S ⟨c₀, standard⟩
  obtain ⟨C, attack⟩ := eventually_hasCirc_attack c₀
  refine ⟨C, (standard.and (.of_eventually attack)).mono ?_⟩
  rintro n ℓ ⟨⟨D, std, ⟨I⟩⟩, attack⟩
  obtain ⟨key, text, keyWires, textWires, decrypts⟩ := I.exists_readers
  obtain ⟨eve, computes⟩ := hasCirc_iff_run.1 <| (attack D std).comp_proj
    (f := fun x : Fin (S n ℓ).pkLength ⊕ Fin (S n ℓ).ctLength → F2 => (key fun i => x (.inl i), text fun i => x (.inr i)))
    ((keyWires.comp (by fun_prop)).prodMk (textWires.comp (by fun_prop)))
  refine ⟨⟨_, eve⟩, ?_, fun x m y => ?_⟩
  · simp only [gates, Nat.cast_mul]
    gcongr
    exact Nat.floor_le (by positivity)
  · simp only [Netlist.run, computes, Sum.elim_inl, Sum.elim_inr]
    exact decrypts x m y

theorem exponent_at_most : ExponentAtMost := by
  intro S construction c larger
  obtain ⟨C, broken⟩ := broken_by_circuits S construction
  have large := ForLargeRatios.of_ratio <|
    ((tendsto_rpow_atTop (sub_pos.2 larger)).eventually_ge_atTop C).and (eventually_gt_atTop 0)
  refine (broken.and large).mono fun n ℓ ⟨⟨eve, small, decrypts⟩, large, pos⟩ => ?_
  have first : Fin ℓ := ⟨0, Nat.pos_of_ne_zero (by rintro rfl; simp at pos)⟩
  have circuit := (IsProj.apply first).comp_circ <| (hasCirc_iff_run.2 ⟨eve.2, rfl⟩).comp_proj
    (f := fun x : Str (S n ℓ).pkLength × Str (S n ℓ).ctLength => Sum.elim x.1 x.2) (by fun_prop)
  refine Scheme.not_secure_of_guess first circuit (fun x m y => congrFun (decrypts x m y) first) (small.trans ?_) (by norm_num)
  calc C * (n / ℓ : ℝ) ^ (1 / 400 : ℝ) * n ≤ (n / ℓ : ℝ) ^ (c - 1 / 400) * (n / ℓ : ℝ) ^ (1 / 400 : ℝ) * n := by gcongr
    _ = (n / ℓ : ℝ) ^ c * n := by rw [← rpow_add pos, sub_add_cancel]

end UnconditionalEncryption
