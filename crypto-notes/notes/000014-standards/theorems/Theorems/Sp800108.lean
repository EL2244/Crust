import Standards.Fips197.Kernel
import Standards.Modes.Lemmas
import Standards.Sp800108.Lemmas
import Standards.Sp80038b.Lemmas
import Theorems.Basic

/-! What SP 800-108 asserts of counters, of the modes, of its PRFs and of keys, and the example of Appendix B. -/
namespace Standards.Sp800108
open Sp80038b
variable (F : Family) (o : Order) (KIN : F.S) (D : Fixed)

/-! ## Counters -/

private theorem counter_eq {value x y : Bits} (e : x.length = y.length) {l : List Field} (mem : .counter ∈ l)
    (h : l.flatMap (Field.data value x D) = l.flatMap (Field.data value y D)) : x = y := by
  induction l with
  | nil => cases mem
  | cons f l ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at h
    cases f with
    | counter => exact (List.append_inj h e).1
    | _ => exact ih (by simpa using mem) (List.append_cancel_left h)

/-- The passes that counter mode admits give the PRF different inputs. -/
theorem CounterMode.input_inj (c : Counter) {i j : Nat}
    (hi : i ≤ 2 ^ c.r - 1) (hj : j ≤ 2 ^ c.r - 1) (h : o.input [] (c.binary i) D = o.input [] (c.binary j) D) : i = j := by
  have := Nat.two_pow_pos c.r
  have := congrArg BitVec.toNat (c.inj _ _ (Vector.toList_inj.1 (counter_eq D (by simp) o.once.2.2 h)))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- In the printed order, executions with different fixed data give it different inputs too. -/
theorem CounterMode.fixed_inj (c : Counter) {i j : Nat} {D' : Fixed}
    (h : printed.input [] (c.binary i) D = printed.input [] (c.binary j) D') : printed.fixed D = printed.fixed D' := by
  simp only [input_printed, fixed_printed, List.nil_append, List.append_assoc] at h ⊢
  exact (List.append_inj h (by simp)).2

/-- The counter repeats after `2^r` passes. -/
theorem Counter.binary_add (c : Counter) (i : Nat) : c.binary (i + 2 ^ c.r) = c.binary i :=
  congrArg c.order (BitVec.eq_of_toNat_eq (by simp))

theorem example_ceil : ceilDiv 82 10 = 9 := rfl

/-! ## The modes -/

/-- Under the guard of 4.1, `K(i) = PRF(KIN, [i]₂ || Label || 0x00 || Context || [L]₂ || K(0))`. -/
theorem CounterMode.guarded_eq (c : Counter) (L h) : (guarded F c KIN D L h).map (·.toList) =
    have : c.r + (D.Label ++ zeros 8 ++ D.Context ++ D.L₂).length + F.h < F.max := fixed_printed D ▸ h
    let K0 := F.PRF KIN (D.Label ++ zeros 8 ++ D.Context ++ D.L₂) (by omega)
    if L ≤ (2 ^ c.r - 1) * F.h then
      some (((List.range (ceilDiv L F.h)).flatMap fun i => F.PRF KIN
        (c.binary (i + 1) ++ D.Label ++ zeros 8 ++ D.Context ++ D.L₂ ++ K0) (by simp at this ⊢; omega)).take L)
    else none := by
  simp only [guarded, KDF_eq, input_printed, fixed_printed, List.nil_append, List.append_assoc]

/-- Under the guard of 4.2, the IV is the PRF of the fixed data, and the counter is used. -/
theorem FeedbackMode.guarded_printed (c : Counter) (L h h₁ h₂) : guarded F printed c KIN D L h =
    KDF F printed (some c) KIN D (F.PRF KIN (D.Label ++ zeros 8 ++ D.Context ++ D.L₂) h₁) L h₂ := by
  simp only [guarded, fixed_printed]

/-- If `L ≤ h`, the IV is empty and the counter is used, feedback mode gives the output of counter mode. -/
theorem FeedbackMode.eq_CounterMode (c : Counter) (L : Nat) (hL : L ≤ F.h) (h h') :
    KDF F o (some c) KIN D [] L h = CounterMode.KDF F o c KIN D L h' := by
  have : 2 ^ 1 ≤ 2 ^ c.r := Nat.pow_le_pow_right (by omega) c.range.1
  have : ceilDiv L F.h ≤ 1 := ceilDiv_le (by omega)
  simp only [KDF, CounterMode.KDF, if_no (show ¬ceilDiv L F.h > 2 ^ 32 - 1 by omega),
    if_no (show ¬ceilDiv L F.h > 2 ^ c.r - 1 by omega), Option.some.injEq, ← Vector.toList_inj, toList_first]
  generalize ceilDiv L F.h = n at this h
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  all_goals rfl

/-! ## The PRFs -/

/-- HMAC uses the hash of a key that is longer than a block. -/
theorem HMAC_long {B L : Nat} (bits H sizes) (K : (HMAC (B := B) (L := L) bits (@H) sizes).S) (hK : K.1.length > 8 * B)
    (x h) : (HMAC bits (@H) sizes).PRF K x h = (HMAC bits (@H) sizes).PRF ⟨H K.1 K.2, by simp; omega⟩ x h := by
  have : Fips198.K0 (@H) K.1 ⟨sizes.2.1, K.2⟩ = Fips198.K0 (@H) (H K.1 K.2) ⟨sizes.2.1, by simp; omega⟩ := by
    rw [← Vector.toList_inj]
    by_cases e : L = B
    · subst e; simp [Fips198.K0, hK, Nat.ne_of_gt hK, List.take_of_length_le, Vector.toList_cast, Vector.toList_append]
    · simp [Fips198.K0, hK, Nat.ne_of_gt hK, show ¬8 * L = 8 * B by omega, show ¬B < L by omega, List.take_of_length_le, Nat.mul_sub,
        Vector.toList_cast, Vector.toList_append]
  simp only [Fips198.HMAC, this]

/-- HMAC pads a shorter key with zeros. -/
theorem HMAC_short {B L : Nat} (bits H sizes) (K : Bits) (n : Nat) (hK : K.length + n ≤ 8 * B) (h₁ h₂ x h) :
    (HMAC (B := B) (L := L) bits (@H) sizes).PRF ⟨K ++ zeros n, h₁⟩ x h = (HMAC bits (@H) sizes).PRF ⟨K, h₂⟩ x h := by
  have (K : Bits) (hK : K.length ≤ 8 * B) (a) :
      (Fips198.K0 (@H) K a).toList = K ++ List.replicate (8 * B - K.length) false := by
    by_cases e : K.length = 8 * B <;>
      simp [Fips198.K0, e, Nat.not_lt.2 hK, List.take_of_length_le, Vector.toList_cast, Vector.toList_append]
  have : Fips198.K0 (@H) (K ++ zeros n) ⟨sizes.2.1, h₁⟩ = Fips198.K0 (@H) K ⟨sizes.2.1, h₂⟩ := by
    rw [← Vector.toList_inj, this _ (by simpa), this _ (by omega)]; simp; omega
  simp only [Fips198.HMAC, this]

/-! ## Keys -/

/-- `L` is at least the sum of the lengths of keys from segments `[a i : b i]` of which no two overlap. -/
theorem sum_lengths_le {L m : Nat} (a b : Fin m → Nat) (within : ∀ i, b i ≤ L)
    (disjoint : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) : ∑ i, (b i - a i) ≤ L := by
  have := Finset.card_biUnion (s := .univ) (t := fun i => Finset.Ico (a i) (b i)) fun i _ j _ ne =>
    Finset.disjoint_left.2 fun x => by have := disjoint i j ne; simp; omega
  simp only [Nat.card_Ico] at this
  refine this ▸ (Finset.card_le_card fun x => ?_).trans (Finset.card_range L).le
  simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range]
  exact fun ⟨i, _, _, hi⟩ => hi.trans_le (within i)

theorem PermittedSegments.sum_le {L x} (h : PermittedSegments L x) : (x.map fun s => s.2 - s.1).sum ≤ L := by
  rw [← Fin.sum_univ_fun_getElem]
  exact sum_lengths_le (fun i => x[i.1].1) (fun i => x[i.1].2) (fun i => h.1 _ (List.getElem_mem _)) fun i j ne =>
    (lt_or_gt_of_ne ne).elim (List.pairwise_iff_getElem.1 h.2 i j i.2 j.2)
      fun lt => (List.pairwise_iff_getElem.1 h.2 j i j.2 i.2 lt).symm

/-- The premises hold for the example of section 4, two keys of 128 bits. -/
theorem example_keys : let a : Fin 2 → Nat := ![0, 128]; let b : Fin 2 → Nat := ![128, 256]
    (∀ i, b i ≤ 256) ∧ (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) ∧ ∀ i, b i - a i = 128 := by decide

/-! ## Appendix B

The block has `s + t` bits, where `t` is the length of `[L]₂`. -/

section
variable {w s t : Nat} [BlockSize (s + t)] (CIPH INV : Vector Bool w → Vector Bool (s + t) → Vector Bool (s + t))
  (max : Nat) (c : Counter) (KIN : Vector Bool w) (Label context₁ : Bits) (context₂ : Vector Bool s)
  (L₂ : Vector Bool t) (M₁ T : Vector Bool (s + t))
  (first : M₁.toList = c.binary 1 ++ Label ++ zeros 8 ++ context₁)
include first

/-- The derived key is `C₂`. -/
theorem two_blocks (h) : CounterMode.KDF (CMAC CIPH max) printed c KIN ⟨Label, context₁ ++ context₂, L₂⟩ (s + t) h =
    some (CIPH KIN (CIPH KIN M₁ ^^^ ((SUBK (CIPH KIN)).1 ^^^ (context₂ ++ L₂)))) := by
  have : 2 ^ 1 ≤ 2 ^ c.r := Nat.pow_le_pow_right (by omega) c.range.1
  have pos := Nat.pos_of_neZero (s + t)
  have n : ceilDiv (s + t) (s + t) = 1 := by
    have := @ceilDiv_le_iff (s + t) (s + t) 1 _; have := @ceilDiv_le_iff (s + t) (s + t) 0 _; omega
  refine Option.map_injective (fun _ _ => Vector.toList_inj.1) ?_
  rw [CounterMode.KDF_eq, if_yes (Nat.le_mul_of_pos_left _ (by omega)), n]
  have z : zeros (s + t) ^^^ M₁ = M₁ := by ext; simp
  have := CMAC_eq (n := 2) (CIPH KIN) (printed.input [] (c.binary 1) ⟨Label, context₁ ++ context₂, L₂⟩) (s + t)
    (Nat.le_refl _) #v[M₁] (context₂ ++ L₂) (by
      rw [show (#v[M₁] : Vector _ (2 - 1)).flatten.toList = M₁.toList by simp; rfl, first]
      simp [input_printed, Vector.toList_append]) (by omega) (by omega)
  simp [this, chain, MSB, z, List.take_of_length_le]

variable (inverse : ∀ y, CIPH KIN (INV KIN y) = y)
include inverse

/-- It is `T` if `C₁ = R ⊕ M₂`. -/
theorem forced (goal : CIPH KIN M₁ = (INV KIN T ^^^ (SUBK (CIPH KIN)).1) ^^^ (context₂ ++ L₂)) (h) :
    CounterMode.KDF (CMAC CIPH max) printed c KIN ⟨Label, context₁ ++ context₂, L₂⟩ (s + t) h = some T := by
  rw [two_blocks (first := first), goal, ← inverse T]
  congr 2; ext; simp [inverse]

/-- The first way: the last `t` bits of `C₁` fit, and `context₂` is chosen. -/
theorem forced_by_context₂ (C R : Vector Bool s) (C' R' : Vector Bool t) (hC : CIPH KIN M₁ = C ++ C')
    (hR : INV KIN T ^^^ (SUBK (CIPH KIN)).1 = R ++ R') (fits : C' = R' ^^^ L₂) (chosen : context₂ = C ^^^ R) (h) :
    CounterMode.KDF (CMAC CIPH max) printed c KIN ⟨Label, context₁ ++ context₂, L₂⟩ (s + t) h = some T := by
  refine forced (first := first) (inverse := inverse) (goal := ?_) ..
  rw [hC, hR, fits, chosen]; ext i; simp only [getElem_xor, Vector.getElem_append]; split
  · cases C[i] <;> cases R[i] <;> rfl
  · rfl

/-- The second way: `M₁` is the inverse of `R ⊕ M₂`. -/
theorem forced_by_context₁ (chosen : M₁ = INV KIN ((INV KIN T ^^^ (SUBK (CIPH KIN)).1) ^^^ (context₂ ++ L₂))) (h) :
    CounterMode.KDF (CMAC CIPH max) printed c KIN ⟨Label, context₁ ++ context₂, L₂⟩ (s + t) h = some T :=
  forced (first := first) (inverse := inverse) (goal := by rw [chosen, inverse]) ..

end

/-- AES-128 and its inverse, on strings of bits. -/
def AES (K : Vector Bool (8 * 16)) : Vector Bool 128 → Vector Bool 128 :=
  onBits (n := 16) (Fips197.AES_128 · (bytesOfBitsMsb K))
def INVAES (K : Vector Bool (8 * 16)) : Vector Bool 128 → Vector Bool 128 :=
  onBits (n := 16) (Fips197.INVAES_128 · (bytesOfBitsMsb K))

theorem AES_INVAES (KIN y) : AES KIN (INVAES KIN y) = y :=
  onBits_onBits (n := 16) (f := (Fips197.INVAES_128 · (bytesOfBitsMsb KIN)))
    (g := (Fips197.AES_128 · (bytesOfBitsMsb KIN))) (fun x => (Fips197.AES_INVAES x).1 _) y

local instance : BlockSize (120 + 8) := ⟨by decide⟩

open Fips197

private abbrev key : Vector Bool (8 * 16) := bitsMsb 0x000102030405060708090a0b0c0d0e0f#128

private theorem values : AES key (zeros (120 + 8)) = bitsMsb 0xc6a13b37878f5b826f4f8162a1c8d879#128 ∧
    INVAES key (zeros 128) = bitsMsb 0x7b1d29a16cf8ccab84f0b8a598e42fa6#128 := by
  delta AES INVAES INVAES_128 INVCIPHER INVSUBBYTES INVMIXCOLUMNS
  simp only [INVSBOX_eq]
  evaluate_aes

/-- The premises hold for AES-128, with `t = 8`, the Label “KDF” and `T = 0`. -/
theorem forced_AES : CounterMode.KDF (CMAC (b := 120 + 8) AES 512) printed {r := 8} key ⟨bitsMsb 0x4b4446#24,
      (bitsMsb 0x2bf#88).toList ++ bitsMsb 0xf00961573d07b0e6f9445e18bcd9c9#120, bitsMsb 128#8⟩ (120 + 8)
      (by decide +kernel) = some (zeros 128) := by
  refine forced_by_context₂ (s := 120) (t := 8) AES INVAES (M₁ := bitsMsb 0x014b44460000000000000000000002bf#128)
    (first := by decide +kernel) (inverse := AES_INVAES _) (C := bitsMsb 0x06563e995ee1cb49a32be47867ac56#120)
    (C' := bitsMsb 0x53#8) (R := bitsMsb 0xf65f5fce63e67baf5a6fba60db759f#120) (R' := bitsMsb 0xd3#8)
    (hC := ?_) (hR := ?_) (fits := by decide +kernel) (chosen := by decide +kernel) ..
  · delta AES; evaluate_aes
  · rw [SUBK_eq, values.1, values.2]; decide +kernel

end Standards.Sp800108
