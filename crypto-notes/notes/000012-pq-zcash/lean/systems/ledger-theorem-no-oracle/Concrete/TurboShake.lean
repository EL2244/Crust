import Mathlib
import Forms.TurboShake
/-! TurboSHAKE256 (RFC 9861) with domain byte 0x1F and 64 bytes of output, and two of the published test vectors.
Byte strings and lanes are little-endian. -/
namespace TurboShake

abbrev byte (b : Fin 256) : Standards.Byte := .ofFin b
open Standards Standards.Rfc9861 in
/-- The 64 bytes of output, read as a number. -/
def hash (m : List (Fin 256)) : Fin (2 ^ 512) := Fin.ofNat _ (natOfBytesLE (TurboSHAKE256 (m.map byte) 0x1F 64))
def value (m : List (Fin 256)) : ℕ := m.foldr (fun b n => b.val + 256 * n) 0

/-! The form on natural numbers, which the kernel evaluates. -/
namespace Fast
def rotl (x n : ℕ) : ℕ := (x <<< n ||| x >>> (64 - n)) % 2 ^ 64
/-- Lane (x, y) of a 1600-bit state. -/
def lane (s x y : ℕ) : ℕ := s >>> (64 * (x % 5 + 5 * (y % 5))) % 2 ^ 64
def pack (f : ℕ → ℕ → ℕ) : ℕ := (List.range 25).foldr (fun i s => f (i % 5) (i / 5) + s <<< 64) 0
def theta (s : ℕ) : ℕ :=
  let c := pack fun x _ => lane s x 0 ^^^ lane s x 1 ^^^ lane s x 2 ^^^ lane s x 3 ^^^ lane s x 4
  pack fun x y => lane s x y ^^^ lane c (x + 4) 0 ^^^ rotl (lane c (x + 1) 0) 1
def offsets : List ℕ := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def rhoPi (s : ℕ) : ℕ := pack fun x y => rotl (lane s (x + 3 * y) x) (offsets.getD ((x + 3 * y) % 5 + 5 * x) 0)
def chi (s : ℕ) : ℕ := pack fun x y => lane s x y ^^^ ((lane s (x + 1) y ^^^ (2 ^ 64 - 1)) &&& lane s (x + 2) y)
/-- The constants of the last twelve rounds of Keccak-f[1600]. -/
def constants : List ℕ := [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A, 0x8000000080008081,
  0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
/-- Keccak-p[1600, 12]. -/
def permute (s : ℕ) : ℕ := constants.foldl (fun s rc => chi (rhoPi (theta s)) ^^^ rc) s

/-- Pad to whole blocks of 136 bytes, absorb, and read 512 bits. -/
def hash (m : List (Fin 256)) : Fin (2 ^ 512) :=
  let blocks := m.length / 136 + 1
  let padded := value m + 0x1F <<< (8 * m.length) + 0x80 <<< (8 * (136 * blocks - 1))
  Fin.ofNat _ ((List.range blocks).foldl (fun s i => permute (s ^^^ padded >>> (1088 * i) % 2 ^ 1088)) 0)

set_option exponentiation.threshold 1088
open Standards Standards.Fips202 Standards.Rfc9861 Agree Agree.Lanes
theorem permute_eq (s : ℕ) : str (nat (permute s)) = KECCAK_p 1600 12 (str (nat s)) := by
  have lt (s x y) : lane s x y < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have lt' (x n) : rotl x n < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have pk {f : ℕ → ℕ → ℕ} (h : ∀ x y, f x y < 2 ^ 64) {j z} (hj : j < 25) (hz : z < 64) :
      nat (pack f) j z = (f (j % 5) (j / 5)).testBit z :=
    nat_foldr (f := fun i => f (i % 5) (i / 5)) (fun _ _ => h _ _) (fun _ _ s => by rw [Nat.shiftLeft_eq]; omega) hj hz
  have ln (s x y) {z} (hz : z < 64) : (lane s x y).testBit z = nat s (x % 5 + 5 * (y % 5)) z := testBit_lane _ _ hz
  refine (foldl_eq nat id _ (fun _ => True) (fun s c _ hc => ⟨trivial, ?_⟩) (n := 12) (by decide) (by decide) s trivial).2
  refine round_of (t := nat (Fast.theta s)) (b := nat (Fast.rhoPi (Fast.theta s)))
    (fun j hj z hz => ?_) (fun j hj z hz => ?_) fun j hj z hz => ?_
  · have col {x z} (hz : z < 64) : nat (pack fun x _ => lane s x 0 ^^^ lane s x 1 ^^^ lane s x 2 ^^^ lane s x 3 ^^^
        lane s x 4) (x % 5 + 5 * (0 % 5)) z = column (nat s) (x % 5) z := by
      rw [pk (fun _ _ => by
        iterate 4 refine Nat.xor_lt_two_pow ?_ (lt ..)
        exact lt ..) (by omega) hz]
      simp only [Nat.testBit_xor, ln _ _ _ hz, column, Nat.mod_mod, Nat.reduceMod, Nat.reduceMul, Nat.add_zero]
    rw [Fast.theta, pk (fun _ _ => Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (lt ..) (lt ..)) (lt' ..)) hj hz, Nat.testBit_xor,
      Nat.testBit_xor, rotl, testBit_rotl (lt ..) (by omega) hz, ln _ _ _ hz, ln _ _ _ hz, ln _ _ _ (by omega),
      col hz, col (by omega), Lanes.theta]
    simp only [show j % 5 % 5 + 5 * (j / 5 % 5) = j by omega, show ∀ d, (j % 5 + d) % 5 = (j + d) % 5 by omega]
  · rw [Fast.rhoPi, pk (fun _ _ => lt' ..) hj hz]
    refine (testBit_rotl (lt ..) (Keccak.offsets_lt _ (source_lt j)) hz).trans ((ln _ _ _ (by omega)).trans ?_)
    rw [Nat.mod_mod]; rfl
  · rw [nat_xor_constant _ (c := c) hc, Fast.chi,
      pk (fun _ _ => Nat.xor_lt_two_pow (lt ..) (Nat.and_lt_two_pow _ (lt ..))) hj hz]
    simp only [Nat.testBit_xor, Nat.testBit_and, ln _ _ _ hz, Nat.testBit_two_pow_sub_one, hz, decide_true,
      Bool.xor_true, Lanes.chi, id]
    simp only [show j % 5 % 5 + 5 * (j / 5 % 5) = j by omega,
      show ∀ d, (j % 5 + d) % 5 + 5 * (j / 5 % 5) = j / 5 * 5 + (j + d) % 5 by omega]

theorem hash_eq (m : List (Fin 256)) : (Fast.hash m).val = natOfBytesLE (TurboSHAKE256 (m.map byte) 0x1F 64) := by
  have v : value m = natOfBytesLE (m.map byte) := by rw [natOfBytesLE, List.foldr_map]; rfl
  have p : value m + 0x1F <<< (8 * m.length) + 0x80 <<< (8 * (136 * (m.length / 136 + 1) - 1)) =
      natOfBytesLE (pad 136 (m.map byte) 0x1F) := by
    rw [pad_eq, natOfBytesLE_append, val_mod, List.length_map, v, Nat.add_assoc]
    refine congrArg _ ?_
    obtain ⟨k, hk⟩ : ∃ k, 136 * (m.length / 136 + 1) - 1 = m.length + k := ⟨135 - m.length % 136, by omega⟩
    rw [hk, show (-(m.length + 1 : ℤ) % (136 : ℕ)).toNat = k by omega, Nat.mul_add, Nat.add_comm (8 * m.length),
      Nat.shiftLeft_add, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq (natOfBytesLE _), ← Nat.add_mul]
    refine congrArg (· * _) ?_
    cases k with
    | zero => rfl
    | succ k =>
      rw [ending, natOfBytesLE_append, ← List.singleton_append, natOfBytesLE_append, natOfBytesLE_zeros]
      simp [natOfBytesLE]
  refine eq_natOfBytesLE (Fast.hash m).isLt fun i hi j hj => ?_
  show (TurboSHAKE 136 _ _ 64 (by decide))[i].getLsbD j = _
  rw [Agree.TurboShake.turbo_eq _ (fun s => str (nat s)) (fun _ => True) (f := permute) (zero := 0) _ _
    (add := fun s k => s ^^^ natOfBytesLE (pad 136 (m.map byte) 0x1F) >>> (1088 * k) % 2 ^ 1088)
    ⟨trivial, Vector.ext fun i hi => by simp [getElem_str_nat]⟩ (fun _ _ => ⟨trivial, permute_eq _⟩)
    (fun s _ k => ⟨trivial, fun i hi => ?_⟩) hi hj, Fast.hash, p]
  · simp only [Nat.div_eq_of_lt (show i < 136 by omega), Nat.mod_eq_of_lt (show i < 136 by omega), Nat.repeat,
      getElem_str_nat, List.length_map, Fin.val_ofNat, Nat.testBit_mod_two_pow, show 8 * i + j < 512 by omega,
      decide_true, Bool.true_and]
  · simp only [getElem_str_nat, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_natOfBytesLE]
    rw [show (1088 * k + i) / 8 = 136 * k + i / 8 by omega, show (1088 * k + i) % 8 = i % 8 by omega,
      decide_eq_decide.2 (show i < 1088 ↔ i / 8 < 136 by omega)]
end Fast

@[csimp] theorem hash_eq_fast : @hash = @Fast.hash := funext fun m => by rw [hash, ← Fast.hash_eq, Fin.ofNat_val_eq_self]

/-- The len low bytes of n. -/
def bytes : ℕ → ℕ → List (Fin 256)
  | 0, _ => []
  | len + 1, n => Fin.ofNat _ n :: bytes len (n / 256)
theorem value_bytes (len : ℕ) : ∀ n, n < 256 ^ len → value (bytes len n) = n := by
  induction len with
  | zero => intro n h; simp [bytes, value] at h ⊢; omega
  | succ len ih =>
    intro n h
    have := ih (n / 256) (by rw [pow_succ] at h; omega)
    simp only [value, bytes, List.foldr_cons, Fin.ofNat] at this ⊢
    omega
/-- A number as a byte string. -/
def ofNat (n : ℕ) : List (Fin 256) := bytes (n.log2 / 8 + 1) n
theorem ofNat_inj : Function.Injective ofNat := by
  have : ∀ n, value (ofNat n) = n := fun n => value_bytes _ n <| by
    rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact fun a b e => (this a).symm.trans ((congrArg value e).trans (this b))

/-- RFC 9861, Section 5: the empty message, and 17^2 bytes of the pattern 00 01 .. FA. -/
theorem vectors :
    (bytes 64 (hash []).val).reverse = bytes 64 0x367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db11edc0e12e91ea60eb6b32df06dd7f002fbafabb6e13ec1cc20d995547600db0 ∧
    (bytes 64 (hash ((List.range 289).map fun i => Fin.ofNat _ (i % 251))).val).reverse = bytes 64 0x66b810db8e90780424c0847372fdc95710882fde31c6df75beb9d4cd9305cfcae35e7b83e8b7e6eb4b78605880116316fe2c078a09b94ad7b8213c0a738b65c0 := by
  rw [hash_eq_fast]; decide +kernel
end TurboShake
