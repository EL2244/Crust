import ConcreteFields
import Forms.AesRounds
/-! The AES-256 instance of the byte format: the circuit computes F(z) = AES-256_z(c0) || AES-256_z(c1). -/
namespace AesProofSig
open AesBytes

/-! The steps of AES-256 as the circuit takes them, with states as functions on byte numbers 0..15. -/
def sr (i : ℕ) : ℕ := (i + 4 * (i % 4)) % 16
def mix (s : ℕ → B) (i : ℕ) : B :=
  β 2 * s (i / 4 * 4 + i % 4) + β 3 * s (i / 4 * 4 + (i + 1) % 4) + s (i / 4 * 4 + (i + 2) % 4) + s (i / 4 * 4 + (i + 3) % 4)
def rcon (r i : ℕ) : B := if i = 0 ∧ r % 2 = 0 then β 2 ^ (r / 2 - 1) else 0
def kin (r j : ℕ) : ℕ := if r % 2 = 0 then 12 + (j + 1) % 4 else 12 + j
/-- One key step: new[i] = old[i] + (t[i] for i < 4, new[i-4] otherwise). -/
def fw (old t : ℕ → B) (i : ℕ) : B :=
  t (i % 4) + old (i % 4) + (if 4 ≤ i then old (4 + i % 4) else 0) + (if 8 ≤ i then old (8 + i % 4) else 0) +
    (if 12 ≤ i then old (12 + i % 4) else 0)
def ks (z : ℕ → B) : ℕ → ℕ → B
  | 0 => z
  | 1 => fun i => z (16 + i)
  | r + 2 => fw (ks z r) fun j => sb (ks z (r + 1) (kin (r + 2) j)) + rcon (r + 2) j
/-- S-box inputs of round r + 1. -/
def sin (rk : ℕ → ℕ → B) (c : ℕ → B) : ℕ → ℕ → B
  | 0 => fun i => c i + rk 0 i
  | r + 1 => fun i => mix (fun j => sb (sin rk c r (sr j))) i + rk (r + 1) i
def Fast.aes256 (z c : ℕ → B) (i : ℕ) : B := if i < 16 then sb (sin (ks z) c 13 (sr i)) + ks z 14 i else 0

section standard
open Standards Standards.Fips197 Agree
/-- A byte of the field as a byte of FIPS 197, and back. -/
def toByte (b : B) : Byte := .ofFin b
def ofByte (b : Byte) : B := b.toFin
lemma toByte_add (a b : B) : toByte (a + b) = toByte a ^^^ toByte b := rfl
lemma toByte_sb : ∀ a : B, toByte (sb a) = SBOX (toByte a) := by simp only [SBOX_eq]; decide +kernel
lemma toByte_two : ∀ a : B, toByte (β 2 * a) = 0x02 • toByte a := by simp only [mul_eq_multiple]; decide +kernel
lemma toByte_three : ∀ a : B, toByte (β 3 * a) = 0x03 • toByte a := by simp only [mul_eq_multiple]; decide +kernel
lemma toByte_pow (n : ℕ) : toByte (β 2 ^ n) = pow 0x02 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', toByte_two, ih, pow, Fips197.mul_comm]

/-- Byte `i` of AES-256 of FIPS 197, with the first 32 bytes of `z` as key and the first 16 of `c` as block; zero
after the last byte. -/
def aes256 (z c : ℕ → B) (i : ℕ) : B :=
  if h : i < 16 then ofByte (AES_256 (.ofFn fun i => toByte (c i)) (.ofFn fun i => toByte (z i)))[i] else 0

lemma aes256_rounds (z c : ℕ → B) {i : ℕ} (hi : i < 16) : aes256 z c i = sb (sin (ks z) c 13 (sr i)) + ks z 14 i := by
  rw [aes256, dif_pos hi]
  refine congrArg ofByte (?_ : _ = toByte _)
  rw [Aes.AES_256_eq _ (fun r i => toByte (ks z r i)) (fun r i => toByte (sin (ks z) c r i)) _ (fun _ _ => by simp [ks])
    (fun _ _ => by simp [ks]) (fun r _ i hi => ?_) (fun _ _ => by simp [sin, toByte_add]) (fun r _ i _ => ?_) i hi,
    toByte_add, toByte_sb]
  · rfl
  · have fw (old t : ℕ → B) : fw old t i = old i + if i < 4 then t i else fw old t (i - 4) := by
      interval_cases i <;> simp [fw] <;> ring
    rw [ks, fw, toByte_add, apply_ite toByte]
    refine congrArg _ (ite_congr rfl (fun h => ?_) fun _ => rfl)
    rw [toByte_add, toByte_sb, rcon, apply_ite toByte, toByte_pow, show (r + 2) / 2 - 1 = r / 2 by omega,
      Nat.add_mod_right, show kin (r + 2) i = 12 + (i + 1 - r % 2) % 4 by unfold kin; split <;> omega]
    rfl
  · simp only [sin, AesProofSig.mix, toByte_add, toByte_two, toByte_three, toByte_sb]; rfl

@[csimp] theorem aes256_eq_fast : @aes256 = @Fast.aes256 := by
  funext z c i
  unfold Fast.aes256
  split_ifs with h
  exacts [aes256_rounds z c h, dif_neg h]
end standard

def cb (b : Bool) (i : ℕ) : B := if b = true ∧ i = 0 then 1 else 0

/-! The circuit. -/
def ub (b : Bool) (r i : ℕ) : ℕ :=
  if b = true ∧ 3 ≤ r then 224 + 16 * (r - 3) + i else if b = true ∧ r = 2 ∧ i < 4 then 468 + i
  else if b = true ∧ r = 1 ∧ i = 0 then 472 else 16 * (r - 1) + i
section circ
variable (q v : ℕ → B)
def so (u : ℕ) : B := v u + β 0x63
def Tk (r j : ℕ) : B := so v (416 + 4 * (r - 2) + j) + rcon r j
def rkO : ℕ → ℕ → B
  | 0 => fun i => v (480 + i)
  | k + 1 => fw (rkO k) (Tk v (2 * k + 3))
def rkE : ℕ → ℕ → B
  | 0 => fun i => q i + so v (ub false 14 (sr i))
  | k + 1 => fun i => rkE k i + if i < 4 then Tk v (14 - 2 * k) i else rkE k (i - 4)
def rk (r : ℕ) : ℕ → B := if r % 2 = 0 then rkE q v ((14 - r) / 2) else rkO v (r / 2)
def xs (b : Bool) (r i : ℕ) : B :=
  if r = 1 then cb b i + rk q v 0 i else mix (fun j => so v (ub b (r - 1) (sr j))) i + rk q v (r - 1) i
/-- The input form of gate u. -/
def xin (u : ℕ) : B :=
  if u < 224 then xs q v false (u / 16 + 1) (u % 16)
  else if u < 416 then xs q v true ((u - 224) / 16 + 3) (u % 16)
  else if u < 468 then rk q v ((u - 416) / 4 + 1) (kin ((u - 416) / 4 + 2) (u % 4))
  else if u < 472 then xs q v true 2 (u - 468)
  else if u = 472 then xs q v true 1 0 else 0
def fcl (i : ℕ) : B := v (208 + sr i) + v (400 + sr i) + q i + q (16 + i)
def Sat : Prop := (∀ u < 480, v u + β 0x63 = sb (xin q v u)) ∧ ∀ i < 16, fcl q v i = 0
def key (i : ℕ) : B := if i < 16 then rk q v 0 i else rk q v 1 (i - 16)

lemma two (a : B) : a + a = 0 := CharTwo.add_self_eq_zero a
lemma sr_lt (i) : sr i < 16 := Nat.mod_lt _ (by norm_num)
lemma kin_lt (r j) (h : j < 4) : kin r j < 16 := by unfold kin; split_ifs <;> omega
lemma fw_congr {a a' t t' : ℕ → B} (h : ∀ i < 16, a i = a' i) (h' : ∀ j < 4, t j = t' j) (i) : fw a t i = fw a' t' i := by
  unfold fw
  rw [h' _ (by omega), h _ (by omega), h (4 + _) (by omega), h (8 + _) (by omega), h (12 + _) (by omega)]
lemma mix_congr {s s' : ℕ → B} (i) (h : ∀ j, j / 4 = i / 4 → s j = s' j) : mix s i = mix s' i := by
  unfold mix; rw [h _ (by omega), h (_ + (i + 1) % 4) (by omega), h (_ + (i + 2) % 4) (by omega), h (_ + (i + 3) % 4) (by omega)]
lemma fw_bw (n t : ℕ → B) (i) (hi : i < 16) : fw (fun i => n i + if i < 4 then t i else n (i - 4)) t i = n i := by
  have t2 : (2 : B) = 0 := CharTwo.two_eq_zero
  interval_cases i <;> simp [fw] <;> ring_nf <;> simp [t2]
lemma bw_fw (o t : ℕ → B) (i) (hi : i < 16) : fw o t i + (if i < 4 then t i else fw o t (i - 4)) = o i := by
  have t2 : (2 : B) = 0 := CharTwo.two_eq_zero
  interval_cases i <;> simp [fw] <;> ring_nf <;> simp [t2]
lemma rk_step (r) (hr : r ≤ 12) (i) (hi : i < 16) : rk q v (r + 2) i = fw (rk q v r) (Tk v (r + 2)) i := by
  unfold rk
  by_cases p : r % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, r + 2 + 2 * k = 14 := ⟨(12 - r) / 2, by omega⟩
    rw [if_pos p, if_pos (by omega), show (14 - r) / 2 = k + 1 by omega, show (14 - (r + 2)) / 2 = k by omega,
      rkE, show 14 - 2 * k = r + 2 by omega, fw_bw _ _ _ hi]
  · rw [if_neg p, if_neg (by omega), show (r + 2) / 2 = r / 2 + 1 by omega, rkO, show 2 * (r / 2) + 3 = r + 2 by omega]
lemma xin_key (r j) (hr : r ≤ 12) (hj : j < 4) : xin q v (416 + 4 * r + j) = rk q v (r + 1) (kin (r + 2) j) := by
  unfold xin
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (416 + 4 * r + j - 416) / 4 = r by omega,
    show (416 + 4 * r + j) % 4 = j by omega]
lemma xs_share (r i) (hi : i < 16) (h : (r = 1 ∧ i ≠ 0) ∨ (r = 2 ∧ 4 ≤ i)) : xs q v true r i = xs q v false r i := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp [xs, cb, h]
  · simp only [xs, if_neg (show (2:ℕ) ≠ 1 by norm_num)]
    rw [mix_congr i fun j hj => ?_]
    have : sr j ≠ 0 := by unfold sr; omega
    simp [ub, this]
lemma xin_box (b r i) (h1 : 1 ≤ r) (h2 : r ≤ 14) (hi : i < 16) :
    ub b r i < 480 ∧ xin q v (ub b r i) = xs q v b r i := by
  unfold ub
  split_ifs with c1 c2 c3
  · refine ⟨by omega, ?_⟩
    unfold xin
    rw [if_neg (by omega), if_pos (by omega), c1.1]; congr 1 <;> omega
  · refine ⟨by omega, ?_⟩
    unfold xin
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), c2.1, c2.2.1, Nat.add_sub_cancel_left]
  · rw [c3.1, c3.2.1, c3.2.2]; exact ⟨by omega, rfl⟩
  · refine ⟨by omega, ?_⟩
    unfold xin
    rw [if_pos (by omega), show (16 * (r - 1) + i) / 16 + 1 = r by omega, show (16 * (r - 1) + i) % 16 = i by omega]
    cases b
    · rfl
    · exact (xs_share q v r i hi (by simp at c1 c2 c3; omega)).symm

/-- A satisfying assignment yields a key with AES-256_z(c0) || AES-256_z(c1) = q. -/
theorem sat_key (h : Sat q v) : ∀ i < 16, aes256 (key q v) (cb false) i = q i ∧ aes256 (key q v) (cb true) i = q (16 + i) := by
  have hk : ∀ r ≤ 14, ∀ i < 16, ks (key q v) r i = rk q v r i := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero => intro _ i hi; simp [ks, key, hi]
    | one => intro _ i hi; simp [ks, key]
    | more r i0 i1 =>
      intro hr i hi
      rw [ks, rk_step q v r (by omega) i hi]
      refine fw_congr (i0 (by omega)) (fun j hj => ?_) i
      rw [i1 (by omega) _ (kin_lt _ _ hj), Tk, so, Nat.add_sub_cancel, h.1 _ (by omega), xin_key q v r j (by omega) hj]
  have hs : ∀ b, ∀ r ≤ 13, ∀ i < 16, sb (sin (ks (key q v)) (cb b) r i) = so v (ub b (r + 1) i) := by
    intro b r
    induction r with
    | zero =>
      intro _ i hi
      obtain ⟨a, e⟩ := xin_box q v b 1 i (by omega) (by omega) hi
      rw [so, h.1 _ a, e]; simp [sin, xs, hk 0 (by omega) i hi]
    | succ r ih =>
      intro hr i hi
      obtain ⟨a, e⟩ := xin_box q v b (r + 1 + 1) i (by omega) (by omega) hi
      rw [so, h.1 _ a, e, xs, if_neg (by omega), sin, Nat.add_sub_cancel]
      simp only [hk (r + 1) (by omega) i hi, ih (by omega) _ (sr_lt _)]
  intro i hi
  have e : rk q v 14 i = q i + so v (208 + sr i) := rfl
  have c := h.2 i hi
  simp only [aes256_rounds _ _ hi, hs _ 13 le_rfl _ (sr_lt i), hk 14 le_rfl i hi, e, show ub false (13 + 1) (sr i) = 208 + sr i from rfl,
    show ub true (13 + 1) (sr i) = 400 + sr i from rfl, so, fcl] at c ⊢
  exact ⟨by linear_combination two (v (208 + sr i)) + two (β 99),
    by linear_combination c + two (β 99) - two (q (16 + i))⟩
end circ

def st (n i : ℕ) : B := β (n >>> (8 * (15 - i)))
/-- The AES-256 test vector of FIPS 197. -/
theorem fips256 : ∀ i < 16, aes256 β (st 0x00112233445566778899aabbccddeeff) i =
    st 0x8ea2b7ca516745bfeafc49904b496089 i := by
  let RK : ℕ → ℕ → B := fun r => st ([0x000102030405060708090a0b0c0d0e0f,0x101112131415161718191a1b1c1d1e1f,0xa573c29fa176c498a97fce93a572c09c,0x1651a8cd0244beda1a5da4c10640bade,0xae87dff00ff11b68a68ed5fb03fc1567,0x6de1f1486fa54f9275f8eb5373b8518d,0xc656827fc9a799176f294cec6cd5598b,0x3de23a75524775e727bf9eb45407cf39,0x0bdc905fc27b0948ad5245a4c1871c2f,0x45f5a66017b2d387300d4d33640a820a,0x7ccff71cbeb4fe5413e6bbf0d261a7df,0xf01afafee7a82979d7a5644ab3afe640,0x2541fe719bf500258813bbd55a721c0a,0x4e5a6699a9f24fe07e572baacdf8cdea,0x24fc79ccbf0979e9371ac23c6d68de36].getD r 0)
  let SS : ℕ → ℕ → B := fun r => st ([0x00102030405060708090a0b0c0d0e0f0,0x4f63760643e0aa85efa7213201a4e705,0x1859fbc28a1c00a078ed8aadc42f6109,0x975c66c1cb9f3fa8a93a28df8ee10f63,0x1c05f271a417e04ff921c5c104701554,0xc357aae11b45b7b0a2c7bd28a8dc99fa,0x7f074143cb4e243ec10c815d8375d54c,0xd653a4696ca0bc0f5acaab5db96c5e7d,0x5aa858395fd28d7d05e1a38868f3b9c5,0x4a824851c57e7e47643de50c2af3e8c9,0xc14907f6ca3b3aa070e9aa313b52b5ec,0x5f9c6abfbac634aa50409fa766677653,0x516604954353950314fb86e401922521,0x627bceb9999d5aaac945ecf423f56da5].getD r 0)
  have k : ∀ r ≤ 14, ∀ i < 16, ks β r i = RK r i := fun r => by
    induction r using Nat.twoStepInduction with
    | zero => intro _; decide +kernel
    | one => intro _; decide +kernel
    | more r i0 i1 =>
      intro h i hi
      rw [ks, fw_congr (i0 (by omega)) (t' := fun j => sb (RK (r + 1) (kin (r + 2) j)) + rcon (r + 2) j)
        (fun j hj => by rw [i1 (by omega) _ (kin_lt _ _ hj)])]
      exact (by decide +kernel : ∀ r < 13, ∀ i < 16, fw (RK r) (fun j => sb (RK (r + 1) (kin (r + 2) j)) +
        rcon (r + 2) j) i = RK (r + 2) i) r (by omega) i hi
  have s : ∀ r ≤ 13, ∀ i < 16, sin (ks β) (st 0x00112233445566778899aabbccddeeff) r i = SS r i := fun r => by
    induction r with
    | zero => intro _; decide +kernel
    | succ r ih =>
      intro h i hi
      simp only [sin, k (r + 1) (by omega) i hi, ih (by omega) _ (sr_lt _)]
      exact (by decide +kernel : ∀ r < 13, ∀ i < 16, mix (fun j => sb (SS r (sr j))) i + RK (r + 1) i = SS (r + 1) i)
        r (by omega) i hi
  intro i hi
  rw [aes256_rounds _ _ hi, s 13 le_rfl _ (sr_lt i), k 14 le_rfl i hi]; revert i; decide +kernel

/-- The honest wires of a key. -/
def wires (z : ℕ → B) (u : ℕ) : B :=
  if u < 480 then sb (if u < 224 then sin (ks z) (cb false) (u / 16) (u % 16)
    else if u < 416 then sin (ks z) (cb true) ((u - 224) / 16 + 2) (u % 16)
    else if u < 468 then ks z ((u - 416) / 4 + 1) (kin ((u - 416) / 4 + 2) (u % 4))
    else if u < 472 then sin (ks z) (cb true) 1 (u - 468)
    else if u = 472 then sin (ks z) (cb true) 0 0 else 0) + β 0x63
  else z (u - 464)
def pk (z : ℕ → B) (i : ℕ) : B := if i < 16 then aes256 z (cb false) i else aes256 z (cb true) (i - 16)

/-- Every key has satisfying wires. -/
theorem key_sat (z v : ℕ → B) (hv : ∀ u < 496, v u = wires z u) : Sat (pk z) v := by
  have aa : ∀ a b : B, a + b + b = a := fun a b => by rw [add_assoc, two, add_zero]
  have sh0 : ∀ i, i ≠ 0 → sin (ks z) (cb true) 0 i = sin (ks z) (cb false) 0 i := fun i h => by simp [sin, cb, h]
  have hb : ∀ b r i, r ≤ 13 → i < 16 → so (wires z) (ub b (r + 1) i) = sb (sin (ks z) (cb b) r i) := by
    intro b r i hr hi
    unfold ub so wires
    by_cases c1 : b = true ∧ 3 ≤ r + 1
    · rw [if_pos c1, if_pos (by omega), aa, if_neg (by omega), if_pos (by omega), c1.1]; congr 2 <;> omega
    by_cases c2 : b = true ∧ r + 1 = 2 ∧ i < 4
    · rw [if_neg c1, if_pos c2, if_pos (by omega), aa, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), c2.1, Nat.add_sub_cancel_left, show r = 1 by omega]
    by_cases c3 : b = true ∧ r + 1 = 1 ∧ i = 0
    · rw [if_neg c1, if_neg c2, if_pos c3, if_pos (by omega), aa, c3.1, c3.2.2, show r = 0 by omega]; rfl
    rw [if_neg c1, if_neg c2, if_neg c3, if_pos (by omega), aa, if_pos (by omega),
      show (16 * (r + 1 - 1) + i) / 16 = r by omega, show (16 * (r + 1 - 1) + i) % 16 = i by omega]
    cases b
    · rfl
    · simp at c1 c2 c3
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · rw [sh0 i (by omega)]
      · simp only [sin.eq_2 _ _ 0]
        rw [mix_congr i fun j hj => ?_]
        rw [sh0 _ (by unfold sr; omega)]
  replace hb : ∀ b r i, r ≤ 13 → i < 16 → so v (ub b (r + 1) i) = sb (sin (ks z) (cb b) r i) := fun b r i hr hi => by
    rw [← hb b r i hr hi, so, so, hv _ (by have := (xin_box v v b (r + 1) i (by omega) (by omega) hi).1; omega)]
  have hT : ∀ r ≤ 12, ∀ j < 4, Tk v (r + 2) j = sb (ks z (r + 1) (kin (r + 2) j)) + rcon (r + 2) j := by
    intro r hr j hj
    unfold Tk so
    rw [hv _ (by omega), wires, if_pos (by omega), aa, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (416 + 4 * (r + 2 - 2) + j - 416) / 4 = r by omega, show (416 + 4 * (r + 2 - 2) + j) % 4 = j by omega]
  have hO : ∀ k ≤ 6, ∀ i < 16, rkO v k i = ks z (2 * k + 1) i := by
    intro k
    induction k with
    | zero => intro _ i hi; simp only [rkO, ks]; rw [hv _ (by omega), wires, if_neg (by omega), show 480 + i - 464 = 16 + i by omega]
    | succ k ih =>
      intro hk i hi
      rw [rkO, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, ks]
      exact fw_congr (ih (by omega)) (hT (2 * k + 1) (by omega)) i
  have hE : ∀ k ≤ 7, ∀ i < 16, rkE (pk z) v k i = ks z (14 - 2 * k) i := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      simp only [rkE]; rw [hb false 13 _ le_rfl (sr_lt i), pk, if_pos hi, aes256_rounds _ _ hi, add_comm (sb _), aa]
    | succ k ih =>
      intro hk i hi
      obtain ⟨r, hr⟩ : ∃ r, 14 - 2 * k = r + 2 := ⟨12 - 2 * k, by omega⟩
      simp only [rkE]
      rw [ih (by omega) i hi, ih (by omega) (i - 4) (by omega), hr, show 14 - 2 * (k + 1) = r by omega, ks,
        ← bw_fw (ks z r) (fun j => sb (ks z (r + 1) (kin (r + 2) j)) + rcon (r + 2) j) i hi]
      split_ifs with c
      · rw [hT r (by omega) i c]
      · rfl
  have hk : ∀ r ≤ 14, ∀ i < 16, rk (pk z) v r i = ks z r i := by
    intro r hr i hi
    unfold rk
    split_ifs
    · rw [hE _ (by omega) i hi]; congr 1; omega
    · rw [hO _ (by omega) i hi]; congr 1; omega
  have hx : ∀ b r i, r ≤ 13 → i < 16 → xs (pk z) v b (r + 1) i = sin (ks z) (cb b) r i := by
    intro b r i hr hi
    unfold xs
    cases r with
    | zero => simp [sin, hk 0 (by omega) i hi]
    | succ r =>
      rw [if_neg (by omega), Nat.add_sub_cancel, sin]
      simp only [hk (r + 1) (by omega) i hi, hb b r _ (by omega) (sr_lt _)]
  refine ⟨fun u hu => ?_, fun i hi => ?_⟩
  · rw [hv _ (by omega), wires, if_pos hu, aa, xin]
    refine congrArg sb ?_
    split_ifs
    · exact (hx _ _ _ (by omega) (by omega)).symm
    · exact (hx _ (_ + 2) _ (by omega) (by omega)).symm
    · exact (hk _ (by omega) _ (kin_lt _ _ (by omega))).symm
    · exact (hx _ 1 _ (by omega) (by omega)).symm
    · exact (hx _ 0 _ (by omega) (by omega)).symm
    · rfl
  · have a := hb false 13 _ le_rfl (sr_lt i)
    have b := hb true 13 _ le_rfl (sr_lt i)
    rw [show ub false (13 + 1) (sr i) = 208 + sr i from rfl, so] at a
    rw [show ub true (13 + 1) (sr i) = 400 + sr i from rfl, so] at b
    rw [fcl, pk, pk, if_pos hi, if_neg (by omega), Nat.add_sub_cancel_left, aes256_rounds _ _ hi, aes256_rounds _ _ hi, ← a, ← b]
    linear_combination two (v (208 + sr i)) + two (v (400 + sr i)) + two (β 99) + two (ks z 14 i)
end AesProofSig
#print axioms AesProofSig.sat_key
#print axioms AesProofSig.key_sat
#print axioms AesProofSig.fips256
