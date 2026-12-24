import ConstantDepthEncryption.Background.Distinguishers
import ConstantDepthEncryption.Background.Samplers

/-! # General facts about schemes for one bit -/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography

variable {PK SK CT : Type} {E E' : Encryption PK SK Bool CT} {B : GateSet} {w s d : ℕ} {ε δ : ℝ}

/-- A scheme with the error 0 decrypts correctly for all values of the coins. -/
theorem correct_zero_iff :
    E.Correct 0 ↔ ∀ b, ∀ keys ∈ E.gen.support, ∀ c ∈ (E.enc keys.1 b).support, E.dec keys.2 c = some b :=
  forall_congr' fun b => by
    have nonneg keys : 0 ≤ E.error keys b := Law.pr_nonneg _ _
    rw [(E.gen.ex_nonneg _ nonneg).ge_iff_eq', Law.ex_eq_zero_iff _ nonneg]
    simp only [Encryption.error, Law.pr_eq_zero_iff, not_not]

/-- A pair of keys that the scheme can generate. A circuit that is given such a pair sees only the public key. -/
structure KeyPair (E : Encryption PK SK Bool CT) where
  pk : PK
  sk : SK
  generated : (pk, sk) ∈ E.gen.support

variable [Bits PK] [Bits CT]

instance : Bits (KeyPair E) := .comap KeyPair.pk

theorem Secure.any_bits (h : Secure E B s d ε) : ∀ b b' : Bool, LookAlike B s d ε (E.view fun _ => b) (E.view fun _ => b')
  | true, false => h
  | false, true => h.symm
  | true, true | false, false => .of_close (.of_eq rfl h.nonneg)

theorem Secure.of_close (h : Secure E B s d ε) (close : ∀ b, Close δ (E'.view fun _ => b) (E.view fun _ => b)) :
    Secure E' B s d (ε + 2 * δ) :=
  (((LookAlike.of_close (close true)).trans h).trans (.of_close (close false).symm)).weaken (by linarith)

/-- A circuit that always finds the plaintext has the advantage 1. -/
theorem Secure.one_le (h : Secure E B s d ε) {eve : PK × CT → Bool} (small : HasCircuit B eve s d)
    (finds : ∀ b, ∀ keys ∈ E.gen.support, ∀ c ∈ (E.enc keys.1 b).support, eve (keys.1, c) = b) : 1 ≤ ε := by
  have right (b) : ∀ view ∈ (E.view fun _ => b).support, eve view = b := fun _ mem => by
    obtain ⟨keys, generated, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨c, encrypted, rfl⟩ := Law.mem_support_map.1 mem
    exact finds b keys generated c encrypted
  have ones := Law.pr_eq_one_iff.2 (right true)
  have zeros := Law.pr_eq_zero_iff.2 fun view mem => Bool.ne_true_of_eq_false (right false view mem)
  simpa only [ones, zeros, sub_zero, abs_one] using h eve small

variable [Bits SK]

theorem keyRecovered_iff : KeyRecovered E s d ↔ HasCircuit .andOr (KeyPair.sk (E := E)) s d :=
  ⟨fun ⟨C, kinds, size, depth, finds⟩ => ⟨C, kinds, size, depth, fun keys => finds _ keys.generated⟩,
    fun ⟨C, kinds, size, depth, finds⟩ => ⟨C, kinds, size, depth, fun keys generated => finds ⟨keys.1, keys.2, generated⟩⟩⟩

theorem KeyRecovered.mono {s' d' : ℕ} (h : KeyRecovered E s d) (larger : s ≤ s') (deeper : d ≤ d') : KeyRecovered E s' d' :=
  keyRecovered_iff.2 ((keyRecovered_iff.1 h).mono larger deeper)

/-- The three algorithms are formulas of fan-in `w` and of the depths `d₁`, `d₂` and `d₃`, and no string is longer than `w`. -/
structure ShallowScheme (w d₁ d₂ d₃ : ℕ) (E : Encryption PK SK Bool CT) : Prop where
  gen : ShallowLaw w d₁ E.gen
  enc : ShallowRandom w d₂ (Function.uncurry E.enc)
  dec : ShallowMap w d₃ (Function.uncurry E.dec)
  short : len PK ≤ w ∧ len SK ≤ w ∧ len CT ≤ w

theorem ShallowScheme.inAC0 [Faithful PK] [Faithful SK] [Faithful CT] {d₁ d₂ d₃ : ℕ} (h : ShallowScheme w d₁ d₂ d₃ E)
    (two : 2 ≤ w) (depths : 0 < d ∧ d₁ ≤ d ∧ d₂ ≤ d ∧ d₃ ≤ d) : SchemeInAC0 E (2 * w * (w + 1) ^ (d + 1)) d := by
  have short := h.short
  have outputs {k : ℕ} (few : k ≤ 2 * w) := Nat.mul_le_mul_right ((w + 1) ^ (d + 1)) few
  have := Nat.le_mul_of_pos_right (2 * w) (Nat.pow_pos (n := d + 1) w.succ_pos)
  exact {
    gen := (ShallowRandom.inAC0 (h.gen.deeper (d' := d)) two depths.1).mono (outputs (by rw [len_prod]; omega)) le_rfl
    enc := ((h.enc.deeper (d' := d)).inAC0 two depths.1).mono (outputs (by omega)) le_rfl
    dec := ((h.dec.deeper (d' := d)).inAC0 two depths.1).mono (outputs (show Nat.card (Unit ⊕ Unit) ≤ _ by simp; omega)) le_rfl
    short := by simp only [Nat.succ_eq_add_one] at this; omega }

end ConstantDepthEncryption
