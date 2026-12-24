import ConstantDepthEncryption.Background.Hybrid
import ConstantDepthEncryption.Background.Schemes
import ConstantDepthEncryption.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# Many bits under one key (Section 5)

We change the bits of the message one at a time. The reduction has to encrypt all the other bits itself, and it can afford to,
because encryption is in AC⁰.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter Real

variable {PK SK CT : Type} [Bits PK] [Bits CT] {E : Encryption PK SK Bool CT} {B : GateSet} {k s s' d d' : ℕ} {ε : ℝ}

/-- A scheme hides strings of `k` bits if it hides one bit from circuits that have room for `k` encryptions as well. -/
theorem Secure.strings (secure : Secure E B (k * s' + s) (d' + d) ε) (bob : RandomInAC0 (Function.uncurry E.enc) s' d')
    (gates : ∀ g, GateSet.andOr g → B g) (m m' : Fin k → Bool) :
    LookAlike B s d (k * ε) (viewOfString E m) (viewOfString E m') := by
  obtain ⟨r, -, g, circuit, draws⟩ := bob
  -- For a fixed bit and fixed coins, the ciphertext is a shallow function of the public key.
  let encryptor (b : Bool) : Law (PK → CT) := law fun coins pk => g ((pk, b), coins)
  have enc_eq (pk b) : E.enc pk b = (encryptor b).map (· pk) := draws (pk, b)
  have small (b) : ∀ f ∈ (encryptor b).support, HasCircuit B f s' d' := fun _ mem => by
    obtain ⟨coins, rfl⟩ := mem_support_law.1 mem
    exact (circuit.hasCircuit.mono_gates gates).comp_wiring _
  have one_bit (b) : withValue (E.gen.map Prod.fst) (encryptor b) = E.view fun _ => b := by
    simp only [Encryption.view, enc_eq]
    exact Law.bind_comm (encryptor b) E.gen fun f keys => .pure (keys.1, f keys.1)
  have string (m : Fin k → Bool) : viewOfString E m = withValuesOf (E.gen.map Prod.fst) fun i => encryptor (m i) := by
    simp only [viewOfString, enc_eq, Law.pi_map]
    exact Law.bind_comm E.gen (.pi fun i => encryptor (m i)) fun keys f => .pure (keys.1, fun i => f i keys.1)
  rw [string, string]
  refine .replace_each (fun i => ?_) (fun i => small (m i)) fun i => small (m' i)
  rw [one_bit, one_bit]
  exact secure.any_bits _ _

/-- A larger exponent in Eve's size makes room for polynomially many encryptions. -/
private theorem room_for_encryptions (A c : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ^ c * (n + 1) + ⌊(2 : ℝ) ^ (logb 2 n ^ A)⌋₊ ≤ ⌊(2 : ℝ) ^ (logb 2 n ^ (A + 3))⌋₊ := by
  have large : ∀ᶠ n : ℕ in atTop, 2 ≤ logb 2 n := by growth
  have polynomial : ∀ᶠ n : ℕ in atTop, n ^ c * (n + 1) ≤ (2 : ℝ) ^ (logb 2 n ^ 2) := by growth
  filter_upwards [large, polynomial] with n large polynomial
  generalize logb 2 n = L at large polynomial
  have one : 1 ≤ L := by linarith
  have below {a : ℕ} (le : a ≤ A + 2) : (2 : ℝ) ^ (L ^ a) ≤ 2 ^ (L ^ (A + 2)) :=
    rpow_le_rpow_of_exponent_le one_le_two (pow_le_pow_right₀ one le)
  have doubling : L ^ (A + 2) + 1 ≤ L ^ (A + 2) * L := by nlinarith only [one_le_pow₀ (n := A + 2) one, large]
  refine Nat.le_floor ?_
  push_cast
  calc _ ≤ (2 : ℝ) ^ (L ^ (A + 2)) + 2 ^ (L ^ (A + 2)) :=
        add_le_add (polynomial.trans (below (by omega))) ((Nat.floor_le (by positivity)).trans (below (by omega)))
    _ = 2 ^ (L ^ (A + 2) + 1) := by rw [rpow_add two_pos, rpow_one, mul_two]
    _ ≤ _ := rpow_le_rpow_of_exponent_le one_le_two (doubling.trans_eq (pow_succ ..).symm)

/-- **A family with the properties of Theorem 1.1 hides polynomially many bits under one key.** -/
theorem many_bits : Statements.ManyBits := by
  intro pk sk ct E properties p d A c prime
  filter_upwards [properties.secure p (9 + d) (A + 3) prime, room_for_encryptions A c, eventually_gt_atTop 0]
    with n secure room pos k few m m'
  have secure : Secure (E n) _ (k * (n + 1) + ⌊(2 : ℝ) ^ (logb 2 n ^ A)⌋₊) _ _ :=
    secure.mono (le_trans (by gcongr) room) le_rfl le_rfl
  refine (secure.strings (properties.shallow n).enc (fun _ => GateSet.andOr.andOrMod) m m').weaken ?_
  rw [sub_eq_add_neg, rpow_add (Nat.cast_pos.2 pos), rpow_natCast]
  gcongr
  exact_mod_cast few

end ConstantDepthEncryption
