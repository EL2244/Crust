import Theorems.Fips186.Numbers
import Theorems.Rfc6979
import Theorems.Sec1.Conversions
import Theorems.Sec1.Signatures

/-! A.3.3 and 6.4: ECDSA, and how it relates to SEC 1 and RFC 6979. -/
namespace Standards.Fips186
variable (Hash : HashFunction) {n : ℕ}

/-! ## A.3.3 -/

namespace secretDeterministic

theorem fill_eq (nlen K V T) : (fill Hash nlen K V T).map id (·.val) = Rfc6979.fill Hash.bytes nlen K V T := by
  fun_induction fill Hash nlen K V T with
  | case1 V T _ h _ ih => rw [Rfc6979.fill, if_yes h]; exact ih
  | case2 V T _ h => rw [Rfc6979.fill, if_no h]; rfl

/-- A.3.3, 4: the loop of RFC 6979, 3.2, with every number in range taken. -/
theorem while_eq (K V h) : «while» Hash n (len n) K V h = Rfc6979.search Hash.bytes (fun _ => true) K V h := by
  have k (K V) : bitStringToInteger (first (len n) (fill Hash (len n) K V []).2.1 (fill Hash (len n) K V []).2.2) =
      Rfc6979.bits2int n (Rfc6979.fill Hash.bytes (Rfc6979.qlen n) K V []).2 := by
    rw [bits2int_eq, show Rfc6979.qlen n = len n from rfl, ← fill_eq]; simp [first]
  have v (K V) : (fill Hash (len n) K V []).1 = (Rfc6979.fill Hash.bytes (Rfc6979.qlen n) K V []).1 :=
    congrArg Prod.fst (fill_eq Hash (len n) K V [])
  ext a
  constructor
  · refine while.partial_correctness Hash n (len n) h
      (fun K V a => Rfc6979.search Hash.bytes (fun _ => true) K V h = some a) ?_ K V a
    intro f ih K V a e
    rw [Rfc6979.search]
    simp only [k, v] at e
    split at e
    · exact (dif_yes ⟨by omega, rfl⟩ ..).trans e
    · exact (dif_no (fun ⟨_, _⟩ => by omega) ..).trans (ih _ _ _ e)
  · refine Rfc6979.search.partial_correctness Hash.bytes (fun _ => true) h
      (fun K V a => «while» Hash n (len n) K V h = some a) ?_ K V a
    intro f ih K V a e
    rw [«while»]
    simp only [k, v]
    dsimp only at e
    split at e
    next c => have := c.1; exact (dif_yes (by omega) ..).trans e
    next c => exact (dif_no (fun _ => c ⟨by omega, rfl⟩) ..).trans (ih _ _ _ e)

end secretDeterministic

/-- A.3.3: the seed has the octets of B.2.4, and otherwise the generation is that of RFC 6979, 3.2, without its test of
`r` and `s` (footnote 16). -/
theorem secretDeterministic_eq_generate [NeZero n] (d : Interval n) (H h hd h') : secretDeterministic Hash n d H h =
    Rfc6979.generate Hash.bytes (fun _ => true) ((Rfc6979.int2octets n d hd).toList ++ bitStringToOctetString H n) h' := by
  simp only [secretDeterministic, Id.run, pure, secretDeterministic.while_eq, Rfc6979.generate, Rfc6979.seed,
    Vector.toList_append]
  rfl

theorem secretDeterministic_eq [NeZero n] (d : Interval n) (H : Vector Bool Hash.hashlen) (h)
    (ne : Rfc6979.bits2int n H ≠ n) :
    secretDeterministic Hash n d H h = Rfc6979.kOfHash Hash.bytes (fun _ => true) d H h := by
  rw [secretDeterministic_eq_generate (hd := by omega) (h' := by simp [show Rfc6979.rolen n = octetLength n from rfl] at h ⊢; omega)]
  simp only [Rfc6979.kOfHash, (bitStringToOctetString_eq_iff H n).2 (by rwa [← bits2int_eq])]
  rfl

/-! ## 6.4 -/

namespace ECDSA

/-- 6.4.1, 2, and 6.4.2, 3: the leftmost `⌈log₂ n⌉` bits, but for a power of two in 6.4.1. -/
theorem verify.e_eq (H : Bits) : verify.e n H = bitStringToInteger (H.take (ceilLog2 n)) := by
  unfold verify.e; split
  · rw [List.take_of_length_le ‹_›]
  · simp [first]

theorem e_eq (hn : ¬∃ k, n = 2 ^ k) (H : Bits) : sign.e n H = verify.e n H ∧ verify.e n H = Rfc6979.bits2int n H := by
  have e := ceilLog2_eq_len.2 hn
  exact ⟨by simp only [sign.e, verify.e, e], by rw [verify.e_eq, e, bits2int_eq]⟩

theorem e_two : sign.e 2 [1, 1] = 3 ∧ verify.e 2 [1, 1] = 1 := by decide +kernel

variable {K : Fq} (D : Domain K)

theorem verify.e_eq_Sec1 {L} (H : Vector Byte L) : verify.e D.n (bitsOfBytesMsb H) = Sec1.deriveInteger D H := by
  have : Sec1.clog2 D.n = ceilLog2 D.n := by rw [Sec1.clog2_eq_clog, (ceilLog2_eq _).1]
  rw [verify.e_eq, Sec1.deriveInteger, Sec1.octetsToInteger_bitsToOctets, ← Sec1.octetsToBits_eq, ← this]
  by_cases c : Sec1.clog2 D.n ≥ 8 * L
  · rw [List.take_of_length_le (by simpa)]; simp [first, bitStringToInteger, c, List.take_of_length_le]
  · simp [first, bitStringToInteger, c, List.take_of_length_le]

private theorem inverse_eq [GF.OddPrime n] {k : ℕ} (h : 1 ≤ k ∧ k ≤ n - 1) :
    inverse k n = some (GF.ofNat n k)⁻¹.val := by
  refine inverse_eq_some.2 ⟨by omega, by omega, GF.val_lt _, ?_⟩
  have := congrArg GF.val (mul_inv_cancel₀ (Rfc6979.divisor_ne_zero (q := n) ⟨k, h⟩))
  rwa [GF.val_mul, GF.val_ofNat, Nat.mod_mul_mod,
    show (1 : GF n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)] at this

variable [K.Valid] [D.Valid] {d k : Interval D.n}

private theorem not_pow : ¬∃ k, D.n = 2 ^ k := by
  rintro ⟨k, e⟩
  have hp := Domain.Valid.prime (D := D); have := Domain.Valid.two_lt (D := D)
  rw [e] at hp this; rw [(Nat.Prime.eq_one_of_pow hp)] at this; omega

private theorem mul_some (k : Interval D.n) : ∃ x y, D.mul k D.G = some (x, y) := by
  have : D.mul k D.G ≠ none := fun e => by
    have := Nat.le_of_dvd k.2.1 ((D.nsmul_base_eq_zero_iff k).1 (Curve.Point.val_eq_none.1 ((Curve.Point.val_nsmul _ _).trans e)))
    have := k.2; omega
  obtain ⟨⟨x, y⟩, e⟩ := Option.ne_none_iff_exists'.1 this
  exact ⟨x, y, e⟩

/-- The curve as RFC 6979 takes it. -/
abbrev rfc6979 : Rfc6979.ECDSA K D.n := ⟨D.add, Fq.val, D.G⟩

/-- 6.4.1, 4 to 9: for valid parameters these steps do not fail, and give the pair of RFC 6979, 2.4. -/
theorem sign.pair_eq (H : Bits) : pair D d (e D.n H) k =
    some ((Rfc6979.pair (rfc6979 D).r d H k).map GF.val GF.val) := by
  obtain ⟨x, y, e⟩ := mul_some D k
  have r : (rfc6979 D).r k = .ofNat _ (Fq.val x) := by
    rw [Rfc6979.ECDSA.r, show (rfc6979 D).mul k = some (x, y) from e]
  have ee := e_eq (not_pow D) H
  simp only [pair, inverse_eq k.2, e, Rfc6979.pair, r, ee.1, ee.2, Option.bind_eq_bind, Option.bind_some, pure, Prod.map,
    Sp800186.fieldElementToInteger, div_eq_mul_inv, GF.val_mul, GF.val_add, GF.val_ofNat]
  simp [Nat.mul_comm, Nat.mul_mod, Nat.add_mod]

omit [K.Valid] [D.Valid] in
private theorem suitable_iff (H : Bits) : Rfc6979.suitable (rfc6979 D).r d H k ↔
    ¬((Rfc6979.pair (rfc6979 D).r d H k).1.val = 0 ∨ (Rfc6979.pair (rfc6979 D).r d H k).2.val = 0) := by
  have z (x : GF D.n) : x.val = 0 ↔ x = 0 := ⟨fun h => GF.ext (h.trans (Nat.zero_mod _).symm),
    fun h => h ▸ Nat.zero_mod _⟩
  simp [Rfc6979.suitable, z]

/-- 6.4.1, 11: the first suitable random number is taken, as in RFC 6979, 2.4. -/
theorem sign.repeat_eq (H : Bits) (ks : ℕ → Interval D.n) (i : ℕ) : «repeat» D d (e D.n H) ks i =
    (Rfc6979.select (Rfc6979.suitable (rfc6979 D).r d H) ks i).map fun k => pair D d (e D.n H) k := by
  ext a
  constructor
  · refine repeat.partial_correctness D d _ ks (fun i a => (Rfc6979.select _ ks i).map _ = some a) ?_ i a
    intro f ih i a e
    rw [Rfc6979.select]
    simp only [pair_eq, Prod.map] at e ⊢
    split at e
    next c => rw [if_no ((suitable_iff D H).not_left.2 c)]; simpa only [pair_eq, Prod.map] using ih _ _ e
    next c => rw [if_yes ((suitable_iff D H).2 c)]; exact e
  · simp only [Option.map_eq_some_iff]
    rintro ⟨k, e, rfl⟩
    refine Rfc6979.select.partial_correctness _ ks (fun i k => «repeat» D d _ ks i = some (pair D d _ k)) ?_ i k e
    intro f ih i k e
    rw [«repeat»]
    simp only [pair_eq, Prod.map]
    split at e
    next c => cases e; exact if_no ((suitable_iff D H).1 c) ..
    next c => rw [if_yes ((suitable_iff D H).not_left.1 c), ih _ _ e, pair_eq]; rfl

variable {H' : Standards.Hash} {M : Bits} {M' : Bytes} {h : M.length < 2 ^ Hash.B} {h' : M'.length < H'.max}

omit [K.Valid] [D.Valid] in
/-- The hypothesis of the next three theorems holds for a message in octets and the same function. -/
theorem hash_bytes {h} (h' : M'.length < Hash.bytes.max) :
    bitsOfBytesMsb (Hash.bytes M' h') = Hash.Hash (bitsOfBytesMsb M') h := bitsOfBytesMsb_bytesOfBitsMsb _

/-- 6.4.1: ECDSA as in RFC 6979, 2.4, for a message `M'` in octets that has the same hash value. -/
theorem sign_eq_Rfc6979 (e : bitsOfBytesMsb (H' M' h') = Hash.Hash M h) (ks) : sign D Hash M d ks h =
    (Rfc6979.sign H' (rfc6979 D).r d M' ks h').map fun σ => some (σ.map GF.val GF.val) := by
  simp only [sign, Rfc6979.sign, e, sign.repeat_eq, sign.pair_eq, Option.map_map]; rfl

/-- 6.4.1: ECDSA as in SEC 1, 4.1.3, without further criteria on `r`. -/
theorem sign_eq_Sec1 (e : bitsOfBytesMsb (H' M' h') = Hash.Hash M h) (ks) :
    sign D Hash M d ks h = Sec1.sign D H' d M' ks (fun _ => true) := by
  have ee : sign.e D.n (Hash.Hash M h) = Sec1.deriveInteger D (H' M' h') := by
    rw [(e_eq (not_pow D) _).1, ← e, verify.e_eq_Sec1]
  have z (x : GF D.n) : x = 0 ↔ x.val = 0 := ⟨fun h => h ▸ Nat.zero_mod _,
    fun h => GF.ext (h.trans (Nat.zero_mod _).symm)⟩
  rw [sign, ee]
  generalize 0 = i
  ext a
  constructor
  · refine sign.repeat.partial_correctness D d _ ks (fun i a => Sec1.sign D H' d M' ks _ i = some a) ?_ i a
    intro f ih i a e
    obtain ⟨x, y, m⟩ := mul_some D (ks i)
    rw [Sec1.sign]
    simp [sign.pair, inverse_eq (ks i).2, m, Sp800186.fieldElementToInteger] at e
    simp [Sec1.generateKeyPair, m, Sec1.hash, h', Sec1.elementToInteger, z, GF.val_mul, GF.val_ofNat]
    grind
  · refine Sec1.sign.partial_correctness D H' d M' ks _ (fun i a => sign.repeat D d _ ks i = some a) ?_ i a
    intro f ih i a e
    obtain ⟨x, y, m⟩ := mul_some D (ks i)
    rw [sign.repeat]
    simp [sign.pair, inverse_eq (ks i).2, m, Sp800186.fieldElementToInteger]
    simp [Sec1.generateKeyPair, m, Sec1.hash, h', Sec1.elementToInteger, z, GF.val_mul, GF.val_ofNat] at e
    grind

omit [K.Valid] [D.Valid] in
/-- 6.4.2: verification as in SEC 1, 4.1.4, for any point `Q`. -/
theorem verify_eq_Sec1 [GF.OddPrime D.n] (e : bitsOfBytesMsb (H' M' h') = Hash.Hash M h) (r s : ℤ) (Q) :
    verify D Hash M r s Q h = Sec1.verify D H' Q M' r s := by
  simp only [verify, Sec1.verify, Sec1.verifyWith, Id.run, pure, ← e, verify.e_eq_Sec1, Sec1.hash, h', dite_true]
  split
  · rfl
  next c =>
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (a := r) (by omega)
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le (a := s) (by omega)
    have m (a : ℕ) : ((a : ℤ) mod D.n : Fin D.n) = GF.ofNat D.n a :=
      Fin.ext (by have := coe_mod a D.n; change _ = a % D.n; omega)
    have m' (a b : ℕ) : (((a : ℤ) * b) mod D.n).val = a % D.n * b % D.n := by
      have := coe_mod (a * b) D.n; rw [Nat.mod_mul_mod]; exact_mod_cast this
    simp only [Int.toNat_natCast, inverse_eq (n := D.n) (k := s) (by omega), m, m', GF.val_mul, GF.val_ofNat]
    generalize D.add _ _ = R
    rcases R with _ | ⟨x, y⟩
    · rfl
    · exact decide_eq_decide.2 eq_comm

/-- 6.4: a pair is accepted under `Q = [d]G` if and only if some `k` gives it in 6.4.1. -/
theorem verify_iff (r s : ℕ) : verify D Hash M r s (D.mul d D.G) h ↔
    r ≠ 0 ∧ s ≠ 0 ∧ ∃ k, sign.pair D d (sign.e D.n (Hash.Hash M h)) k = some (r, s) := by
  let H' : Standards.Hash := {Hash.bytes with hash _ _ := bytesOfBitsMsb (Hash.Hash M h)}
  have h' : ([] : Bytes).length < H'.max := by have := H'.sizes; simp; omega
  have e : bitsOfBytesMsb (H' [] h') = Hash.Hash M h := bitsOfBytesMsb_bytesOfBitsMsb _
  rw [verify_eq_Sec1 Hash D e, (e_eq (not_pow D) _).1, ← e, verify.e_eq_Sec1]
  refine (Sec1.verify_iff D H' [] d r s).trans ?_
  simp only [Sec1.Signs, Sec1.hash, h', dite_true, Option.some.injEq, sign.pair, fun k : Interval D.n => inverse_eq k.2,
    GF.val_mul, GF.val_ofNat, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, pure,
    Sp800186.fieldElementToInteger, Prod.mk.injEq, Nat.mul_mod_mod]
  constructor
  · rintro ⟨k, x, y, _, m, rfl, rfl, hr, rfl, hs⟩
    exact ⟨hr, hs, k, _, m, rfl, rfl⟩
  · rintro ⟨hr, hs, k, ⟨x, y⟩, m, rfl, rfl⟩
    exact ⟨k, x, y, _, m, rfl, rfl, hr, rfl, hs⟩

/-- 6.4.1: signing does not fail, its output is in range, and 6.4.2 accepts it. -/
theorem verify_sign {ks σ} (e : sign D Hash M d ks h = some σ) : ∃ r s : Interval D.n, σ = some (r.val, s.val) ∧
    verify D Hash M r s (D.mul d D.G) h := by
  rw [sign, sign.repeat_eq, Option.map_eq_some_iff] at e
  obtain ⟨k, e, rfl⟩ := e
  obtain ⟨-, -, c, -⟩ := (Rfc6979.select_eq_some ..).1 e
  rw [suitable_iff] at c
  have l (x : GF D.n) : x.val ≤ D.n - 1 := Nat.le_sub_one_of_lt x.val_lt
  exact ⟨⟨_, Nat.pos_of_ne_zero (not_or.1 c).1, l _⟩, ⟨_, Nat.pos_of_ne_zero (not_or.1 c).2, l _⟩, sign.pair_eq ..,
    (verify_iff ..).2 ⟨(not_or.1 c).1, (not_or.1 c).2, k, sign.pair_eq ..⟩⟩

/-- 6.3.2, 6.4.1: the first candidate in range is used if it is suitable, and otherwise the output is failure. -/
theorem signDeterministic_eq {h} : signDeterministic D Hash M d h =
    (secretDeterministic Hash D.n d (Hash.Hash M h.1) h.2).map fun k =>
      if Rfc6979.suitable (rfc6979 D).r d (Hash.Hash M h.1) k then sign.pair D d (sign.e D.n (Hash.Hash M h.1)) k else none := by
  simp only [signDeterministic, sign.pair_eq, suitable_iff, ite_not]
  cases secretDeterministic Hash D.n d _ h.2 <;> rfl

/-- 6: the deterministic variant does not change verification. -/
theorem verify_signDeterministic {h r s} (e : signDeterministic D Hash M d h = some (some (r, s))) :
    verify D Hash M r s (D.mul d D.G) h.1 := by
  obtain ⟨k, -, e⟩ := Option.map_eq_some_iff.1 ((signDeterministic_eq ..).symm.trans e)
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
  rw [suitable_iff, not_or] at c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((sign.pair_eq ..).symm.trans e))
  exact (verify_iff ..).2 ⟨c.1, c.2, k, sign.pair_eq ..⟩

/-- 6.3.2: RFC 6979 gives the same signature, and goes on to another `k` where this standard outputs failure. The
exception is a hash value whose leftmost bits are `n`. -/
theorem signDeterministic_Rfc6979 {M : Bytes} {h h'} {σ : GF D.n × GF D.n}
    (ne : Rfc6979.bits2int D.n (Hash.Hash (bitsOfBytesMsb M) h.1) ≠ D.n) :
    signDeterministic D Hash (bitsOfBytesMsb M) d h = some (some (σ.map GF.val GF.val)) ↔
      Rfc6979.signDeterministic Hash.bytes (rfc6979 D).r d M h' = some σ ∧
      signDeterministic D Hash (bitsOfBytesMsb M) d h ≠ some none := by
  have e : bitsOfBytesMsb (Hash.bytes M h'.1) = Hash.Hash (bitsOfBytesMsb M) h.1 := hash_bytes ..
  have inj : Function.Injective (Prod.map GF.val GF.val : GF D.n × GF D.n → _) :=
    fun _ _ e => Prod.ext (GF.ext (congrArg Prod.fst e)) (GF.ext (congrArg Prod.snd e))
  simp only [signDeterministic_eq, secretDeterministic_eq _ _ _ _ ne, Rfc6979.signDeterministic, Rfc6979.k, e,
    sign.pair_eq,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, inj.eq_iff, ne_eq, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_exists, not_and, not_not, Rfc6979.kOfHash, Rfc6979.generate, Rfc6979.search_eq_some]
  constructor
  · rintro ⟨k, ⟨i, c, -, first⟩, s, rfl⟩
    refine ⟨⟨k, ⟨i, c, s, fun j hj a _ => first j hj a trivial⟩, rfl⟩, ?_⟩
    rintro k' ⟨i', c', -, first'⟩
    obtain rfl : i = i' := le_antisymm (not_lt.1 fun l => first _ l (c' ▸ k'.2) trivial)
      (not_lt.1 fun l => first' _ l (c ▸ k.2) trivial)
    rwa [show k' = k from Subtype.ext (c'.symm.trans c)]
  · rintro ⟨⟨k, ⟨i, c, s, first⟩, rfl⟩, all⟩
    refine ⟨k, ⟨i, c, trivial, fun j hj => ?_⟩, s, rfl⟩
    induction j using Nat.strong_induction_on with
    | _ j ih => exact fun a _ => first j hj a (all ⟨_, a⟩ ⟨j, rfl, trivial, fun l hl => ih l hl (by omega)⟩)

end ECDSA
end Standards.Fips186
