import EquivalenceEncryption.Computers
import EquivalenceEncryption.Implementation.Parameters
import EquivalenceEncryption.Scheme.Decryption
import EquivalenceEncryption.Security.Experiment
import Shared.LinearAlgebra.Numerical

/-! # The errors of sampling do not matter

The scheme is analysed with exact sampling. An implementation errs by `4⁻ⁿ` for each bit that it encrypts, and an efficient attacker
has only polynomially many bits encrypted. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Shared Filter
variable {𝓜 : Model} {G : Symmetry} {p : ℕ → OddPrime} {E : Schemes p}

/-- An attacker on the scheme, for each length. -/
abbrev Attackers (p : ℕ → OddPrime) : Type :=
  ∀ k, Instance (p k) (4 * k) → Strategy (Ciphertext (p k) (4 * k) (tableCount (4 * k) (entryBound (p k) (4 * k))))

/-- The advantage against the construction with exact sampling. -/
def exactAdvantage (G : Symmetry) (A : Attackers p) (k : ℕ) : ℝ :=
  cpaAdvantage (randomInstance G (p k) (4 * k)) (encrypt (entryBound (p k) (4 * k)) _) (A k)

theorem Model.Allows.polyBounded {advice : ℕ → List Bool} (h : 𝓜.Allows advice) : PolyBounded fun k => (advice k).length := by
  unfold Model.Allows at h
  split_ifs at h
  exacts [h, (PolyBounded.const 0).mono fun k => by simp [h]]

/-- The messages of an efficient attacker have polynomial length. -/
theorem Model.HasAttacker.short_messages {A : Attackers p} (hA : 𝓜.HasAttacker A) (hp : PolyTime p) :
    ∃ N, PolyBounded N ∧ ∀ k I, ∀ x ∈ (A k I).support, x.1.val.1.length ≤ N k := by
  obtain ⟨advice, machine, allowed, plays, same⟩ := hA
  obtain ⟨N, ⟨c, polynomial⟩, short⟩ := plays.short_messages
  obtain ⟨keySize, hb, key_le⟩ : Bounded enc fun k => Instance (p k) (4 * k) := by polytime
  have := polyBounded_of_pbound hb
  have := allowed.polyBounded
  refine ⟨fun k => (2 * k + 4 * (advice k).length + keySize k + 5) ^ c, by fun_prop, fun k I x hx => ?_⟩
  refine ((short ⟨k, advice k, I⟩ x (same k I ▸ hx)).trans (polynomial _)).trans (Nat.pow_le_pow_left ?_ c)
  have advice_le := size_enc_list_le (l := advice k) (k := 3) fun b _ => by cases b <;> decide
  have key_le := key_le k I
  change (enc k).size + ((enc (advice k)).size + (enc I).size + 1) + 1 + 1 ≤ _
  rw [size_enc_nat]
  omega

/-- An efficient attacker breaks an implementation if and only if it breaks the exact construction. -/
theorem IsImplementation.negligible_iff (hE : IsImplementation G E) (hp : LargePrimes p) {A : Attackers p} (hA : 𝓜.HasAttacker A) :
    (Negligible fun k => cpaAdvantage (E k).gen (E k).enc (A k)) ↔ Negligible (exactAdvantage G A) := by
  obtain ⟨N, polynomial, short⟩ := hA.short_messages hp.computable
  have tiny : Negligible fun k => (2 * (1 + N k) : ℕ) * (1 / 2 ^ k) := Negligible.inv_two_pow.poly_mul (by fun_prop)
  have near : ∀ᶠ k in atTop,
      |cpaAdvantage (E k).gen (E k).enc (A k) - exactAdvantage G A k| ≤ (2 * (1 + N k) : ℕ) * (1 / 2 ^ k) := by
    filter_upwards [hE.follows] with k follows
    have power : (2 : ℝ) ^ k ≤ 4 ^ (4 * k) := by rw [pow_mul]; gcongr; norm_num
    refine (abs_cpaAdvantage_sub_le (δ := 1 / 2 ^ k) (δ' := N k / 2 ^ k) (follows.gen.mono (by gcongr 1 / ?_))
      fun I => close_wins fun x hx m length => (follows.enc I m).mono ?_).trans_eq (by push_cast; ring)
    exact div_le_div₀ (by positivity) (Nat.cast_le.2 (length.trans_le (short k I x hx))) (by positivity) power
  constructor <;> intro h
  · simpa using h.add (tiny.of_le (near.mono fun k h => (abs_sub_comm _ _).trans_le h))
  · simpa using h.add (tiny.of_le near)

theorem eventually_poly_le_two_pow (c : ℕ) : ∀ᶠ k : ℕ in atTop, (1 + 2 * k ^ c : ℝ) ≤ 2 ^ k := by
  filter_upwards [(Negligible.inv_two_pow.poly_mul (m := fun k => 1 + 2 * k ^ c) (by fun_prop)).abs_le_inv_pow 0] with k h
  rw [pow_zero, div_one, mul_one_div] at h
  exact_mod_cast (div_le_one (by positivity)).1 (le_of_abs_le h)

/-- Every implementation decrypts correctly. -/
theorem IsImplementation.correct (hE : IsImplementation G E) (hG : G ≠ .monomial) (hp : LargePrimes p) : Correct E := by
  intro c
  filter_upwards [hE.follows, hp.four_le_entryBound, eventually_poly_le_two_pow c] with k follows wide small m short
  -- Both kinds of error, `4⁻ⁿ` and `e⁻ⁿ`, are at most `δ`.
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 32 ^ k := ⟨_, rfl⟩
  have sampling : 1 / 4 ^ (4 * k) ≤ δ := by rw [hδ, pow_mul]; gcongr; norm_num
  have decrypting : Real.exp (-(4 * k : ℕ)) ≤ δ := by
    rw [hδ, Real.exp_neg, ← one_div, Nat.cast_mul, mul_comm, Real.exp_nat_mul]
    gcongr
    numerical
  have each (key) (h : key ∈ (randomInstance G (p k) (4 * k)).support) :
      (E k).error key (m key) ≤ k ^ c * δ + k ^ c * δ := by
    obtain ⟨selfDual, secret⟩ := of_mem_randomInstance (dvd_mul_right 4 k) h
    have short : ((m key).length : ℝ) ≤ k ^ c := by exact_mod_cast short key
    refine ((follows.enc key.1 (m key)).pr_le _).trans (add_le_add ?_ (by rw [← mul_one_div]; gcongr))
    exact (follows.pr_dec_ne_le hG wide (two_mul_entryBound_lt _ _) selfDual secret (m key)).trans (by gcongr)
  have keys := follows.gen.abs_ex_sub_le (φ := fun key => (E k).error key (m key)) (fun _ => Law.pr_nonneg ..)
    fun _ => Law.pr_le_one ..
  have δ_pos : 0 < δ := by rw [hδ]; positivity
  calc _ ≤ (1 + 2 * k ^ c) * δ := by linarith [(abs_le.1 keys).2, Law.ex_le_const_support _ each]
    _ ≤ 2 ^ k * δ := by gcongr
    _ = _ := by rw [hδ, pow_mul, ← one_div_pow, ← one_div_pow, ← mul_pow]; norm_num

end EquivalenceEncryption
