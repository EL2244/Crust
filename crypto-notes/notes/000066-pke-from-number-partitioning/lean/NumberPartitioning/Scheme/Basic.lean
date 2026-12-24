import NumberPartitioning.Definitions.Scheme
import Shared.Probability.Basic
import Shared.LinearAlgebra.Logb

/-!
# The sizes of the parameters, and the scheme for one prime

Once the prime `q` is drawn, the scheme is `R` independent copies over `ZMod q`, written in binary.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Real

instance {m : ℕ} (q : Modulus m) : Fact q.val.Prime := ⟨q.2.1⟩

theorem Modulus.lt {m : ℕ} (q : Modulus m) : q.val < 2 ^ m := q.2.2.2

theorem Modulus.le_two_mul {m : ℕ} (q : Modulus m) : 2 ^ m ≤ 2 * q.val := by
  have : 2 ^ m ≤ 2 ^ (m - 1 + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have := q.2.2.1
  omega

theorem cos_pi_div_pos {k : ℕ} (hk : 0 < k) : 0 < cos (π / (2 * k + 2)) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have angle : 0 < π / (2 * k + 2) := by positivity
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], div_lt_div_of_pos_left pi_pos two_pos (by linarith)⟩

theorem bias_pos {m k : ℕ} (hk : 0 < k) : 0 < bias m k := pow_pos (cos_pi_div_pos hk) _

namespace Parameters
variable (P : Parameters)

/-! ## Inequalities -/

theorem two_le_m : 2 ≤ P.m := by have := P.m_large; omega
theorem k_pos : 0 < P.k := let ⟨_, h⟩ := P.k_power; h ▸ Nat.two_pow_pos _
theorem p_le : P.p ≤ 8 * P.m := Nat.mul_le_mul_left 8 P.k_le

theorem p_lt (q : Modulus P.m) : P.p < q.val := by
  obtain ⟨j, hj⟩ : ∃ j, P.m = j + 10 := ⟨P.m - 10, by have := P.m_large; omega⟩
  have power : 2 ^ P.m = 2 ^ j * 2 ^ 10 := by rw [hj, pow_add]
  have : j < 2 ^ j := Nat.lt_two_pow_self
  have := q.le_two_mul
  have := P.p_le
  omega

theorem p_le_two_pow : P.p ≤ 2 ^ P.m := let ⟨q⟩ : Nonempty (Modulus P.m) := inferInstance; ((P.p_lt q).trans q.lt).le

theorem nine_le_logb : 9 ≤ logb 2 P.m := by
  have large : (1000 : ℝ) ≤ P.m := by exact_mod_cast P.m_large
  calc (9 : ℝ) = logb 2 (2 ^ 9) := by rw [logb_two_two_pow]; norm_num
    _ ≤ logb 2 P.m := logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)

theorem w_pos : 0 < P.w :=
  Nat.ceil_pos.2 (div_pos (by have := P.two_le_m; positivity) (by linarith [P.nine_le_logb]))

instance : NeZero P.w := ⟨P.w_pos.ne'⟩

theorem two_mul_w_le : 2 * P.w ≤ P.m := by
  have large : (1000 : ℝ) ≤ P.m := by exact_mod_cast P.m_large
  have log := P.nine_le_logb
  have ceil : (P.w : ℝ) < 4 * P.m / logb 2 P.m + 1 := Nat.ceil_lt_add_one (div_nonneg (by positivity) (by linarith))
  have : 4 * P.m / logb 2 P.m ≤ 4 * P.m / 9 := div_le_div_of_nonneg_left (by positivity) (by norm_num) log
  exact_mod_cast (by linarith : (2 * P.w : ℝ) ≤ P.m)

theorem w_le : P.w ≤ P.m := by have := P.two_mul_w_le; omega

/-- The sender's choice has at least `4 m` bits of entropy. -/
theorem two_pow_le_choices : 2 ^ (4 * P.m) ≤ P.m ^ P.w := by
  have pos : (0 : ℝ) < P.m := by exact_mod_cast NeZero.pos P.m
  have ceil : 4 * P.m ≤ P.w * logb 2 P.m := (div_le_iff₀ (by linarith [P.nine_le_logb])).1 (Nat.le_ceil _)
  have : (2 : ℝ) ^ (4 * P.m) ≤ P.m ^ P.w := by
    rw [← logb_le_logb one_lt_two (by positivity) (by positivity), logb_two_two_pow, logb_pow]
    exact_mod_cast ceil
  exact_mod_cast this

theorem γ_pos : 0 < P.γ := bias_pos P.k_pos
theorem γ_le_one : P.γ ≤ 1 := pow_le_one₀ (cos_pi_div_pos P.k_pos).le (cos_le_one _)

theorem R_pos : 0 < P.R := by
  have : (0 : ℝ) < P.m := by exact_mod_cast NeZero.pos P.m
  exact_mod_cast (div_pos (by linarith) (pow_pos P.γ_pos 2)).trans_le P.R_large

instance : NeZero P.R := ⟨P.R_pos.ne'⟩

/-! ## The scheme for one prime -/

/-- The public key that is made of `R` keys modulo `q`. -/
def publicKey {q : ℕ} (keys : Fin P.R → P.Key q) : P.PublicKey := (bin P.m q, fun r i => P.write (keys r i))

/-- The secret key that is made of `R` secrets modulo `q`. -/
def secretKey {q : ℕ} (s : Fin P.R → ZMod q) : P.SecretKey := (bin P.m q, fun r => bin P.m (s r).val)

/-- The ciphertext of one copy, for a given choice of entries. -/
def ciphertext {q : ℕ} (key : P.Key q) (β : F2) (choice : Fin P.w → Fin P.m) : P.Pair q :=
  (∑ j, key (j, choice j)) + (0, ((β.val * (P.p / 2) : ℕ) : ZMod P.p))

theorem entry_eq {q : ℕ} [NeZero q] (s : ZMod q) :
    P.entry s = (unif (ZMod q)).bind fun a => (P.noise (position (s * a))).map (Prod.mk a) := rfl

theorem keyGen_eq (q : ℕ) [NeZero q] :
    P.keyGen q = (unif (ZMod q)).bind fun s => ((P.entry s).iid P.Index).map fun key => (key, s) := rfl

theorem encrypt_eq {q : ℕ} (key : P.Key q) (β : F2) : P.encrypt key β = law (P.ciphertext key β) := rfl

theorem gen_eq : P.scheme.gen = (unif (Modulus P.m)).bind fun q => ((P.keyGen q).iid (Fin P.R)).map fun keys =>
    (P.publicKey fun r => (keys r).1, P.secretKey fun r => (keys r).2) := rfl

variable {q : ℕ} [NeZero q]

theorem read_write (hq : q < 2 ^ P.m) (c : P.Pair q) : P.read q (P.write c) = c := by
  simp [read, write, num_bin (c.1.val_lt.trans hq)]

theorem enc_eq (hq : q < 2 ^ P.m) (keys : Fin P.R → P.Key q) (β : F2) :
    P.scheme.enc (P.publicKey keys) β = (Law.pi fun r => P.encrypt (keys r) β).map fun c r => P.write (c r) := by
  suffices h : ∀ q', q' = q → (Law.pi fun r => (P.encrypt (fun i => P.read q' (P.write (keys r i))) β).map P.write) = _ from
    h _ (num_bin hq)
  rintro _ rfl
  simp only [P.read_write hq, Law.pi_map]

theorem totalScore_eq (hq : q < 2 ^ P.m) (s : Fin P.R → ZMod q) (c : Fin P.R → P.Pair q) :
    P.totalScore (P.secretKey s) (fun r => P.write (c r)) = ∑ r, P.score (s r) (c r) := by
  suffices h : ∀ q', q' = q →
      ∑ r, P.score (num (bin P.m (s r).val)) (P.read q' (P.write (c r))) = ∑ r, P.score (s r) (c r) from
    h _ (num_bin hq)
  rintro _ rfl
  simp [P.read_write hq, num_bin ((ZMod.val_lt _).trans hq)]

/-- The probability that `A` outputs the secret, given the public key of one copy. -/
def recoveryRate (A : P.Key q → Law (ZMod q)) : ℝ := (P.keyGen q).ex fun k => (A k.1).mass k.2

end Parameters
end NumberPartitioning
