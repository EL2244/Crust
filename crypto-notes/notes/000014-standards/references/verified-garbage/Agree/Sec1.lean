import Agree.Rfc2104
import Agree.Sp800186
import Theorems.Sec1.Recovery
import Theorems.Sec1.Symmetric
import VerifiedGarbage.Spec.Ecdh
import VerifiedGarbage.Spec.Ecdsa.Verify

/-! SEC 1, for curves over prime fields with the cofactor 1. The outside curves carry the length of a field element as
a parameter, and the hypothesis `len` says that it is that of 2.3.5. -/
namespace Agree.Sec1
open Standards Standards.Sec1
open VG hiding Byte
open Agree.Curve (point)
open Agree.Sp800186 (domain six onCurve add mul base point_injective point_surjective)
open Agree.Rfc2104 (Same)

/-- The six curves have the lengths of 2.3.5 and C.4, and the bit length of `n` is that of 4.1.3. -/
theorem lengths : ∀ C ∈ six, C.len = mlen (.prime C.p) ∧ C.len = ceilDiv (clog2 C.n) 8 ∧
    Spec.Ecdsa.nBits C = clog2 C.n := by decide +kernel

/-! ## 2.3 Data types and conversions -/

/-- All numbers that fit. -/
theorem integerToOctets_eq (x n : ℕ) (h) : Spec.Weierstrass.toBytes n x = (integerToOctets x n h).toList := by
  rw [Curve.toBytes, integerToOctets, BitVec.ofNatLT_eq_ofNat]

/-- All strings. -/
theorem octetsToInteger_eq (M : Bytes) : Spec.Weierstrass.ofBytes M = octetsToInteger M := Curve.ofBytes M

variable {C : Spec.Weierstrass.Curve}

section
variable (len : C.len = mlen (.prime C.p))
include len

/-- All elements. -/
theorem elementToOctets_eq (a : GF C.p) :
    Spec.Weierstrass.toBytes C.len a.val = (elementToOctets (K := .prime C.p) a).toList := by
  rw [len]; exact integerToOctets_eq ..

/-- All pairs of coordinates, here and in the next. -/
theorem encodePoint (P : Spec.Weierstrass.Point C) :
    Spec.EcKey.encodePoint P = pointToOctets (K := .prime C.p) false (point P) := by
  cases P with
  | infinity => rfl
  | affine x y =>
    exact congrArg (4 :: ·) ((congrArg₂ _ (elementToOctets_eq len x) (elementToOctets_eq len y)).trans (by simp))

theorem encodeCompressedPoint (P : Spec.Weierstrass.Point C) :
    Spec.EcKey.encodeCompressedPoint P = pointToOctets (K := .prime C.p) true (point P) := by
  cases P with
  | infinity => rfl
  | affine x y =>
    refine congrArg₂ _ ?_ (elementToOctets_eq len x)
    rcases Nat.mod_two_eq_zero_or_one y.val with h | h <;> simp [compressedY, Fin.ext_iff, GF.val, h] <;> omega

private theorem eq_toBytes {M : Bytes} {a : GF C.p} :
    M = Spec.Weierstrass.toBytes C.len a.val ↔ M.length = C.len ∧ Spec.Weierstrass.ofBytes M = a.val := by
  have e := octetsToInteger_elementToOctets (K := .prime C.p) a
  rw [elementToOctets_eq len, octetsToInteger_eq, len]
  exact ⟨by rintro rfl; exact ⟨by simp, e⟩,
    fun h => List.reverse_injective (natOfBytesLE_injective (by simp [h.1]) (h.2.trans e.symm))⟩

private theorem decode_iff {M Q} : Spec.EcKey.decodePublicKey C M = some Q ↔
    M.length = 2 * C.len + 1 ∧ Spec.Weierstrass.onCurve C Q ∧ Q ≠ .infinity ∧ M = Spec.EcKey.encodePoint Q := by
  rw [Spec.EcKey.decodePublicKey]
  constructor
  · intro e
    dsimp only at e
    split_ifs at e with h _ c
    cases e
    obtain _ | ⟨W, M⟩ := M; · cases h.1
    cases h.2
    refine ⟨h.1, c, nofun, congrArg _ ((List.take_append_drop C.len M).symm.trans (congrArg₂ _ ?_ ?_))⟩ <;>
      exact (eq_toBytes len).2 ⟨by simp at h ⊢; omega, rfl⟩
  · rcases Q with _ | ⟨x, y⟩ <;> rintro ⟨h, c, n, rfl⟩
    · cases n rfl
    obtain ⟨lx, ex⟩ := (eq_toBytes len (a := x)).1 rfl
    obtain ⟨-, ey⟩ := (eq_toBytes len (a := y)).1 rfl
    simp only [GF.val] at lx ex ey
    rw [if_yes ⟨h, rfl⟩]
    simp [Spec.EcKey.encodePoint, List.take_left' lx, List.drop_left' lx, ex, ey, c]

private theorem matches_iff {M x y} : Spec.EcKey.matchesCompressedPublicKey C M (.affine x y) ↔
    Spec.Weierstrass.onCurve C (.affine x y) ∧ M = Spec.EcKey.encodeCompressedPoint (.affine x y) := by
  rcases M with _ | ⟨W, M⟩ <;>
    simp [Spec.EcKey.matchesCompressedPublicKey, Spec.EcKey.encodeCompressedPoint,
      show _ = Spec.Weierstrass.toBytes _ x.val ↔ _ from eq_toBytes len (a := x), GF.val]
  tauto

variable [GF.OddPrime C.p]

/-- All strings. Theirs takes the uncompressed form only. -/
theorem decodePublicKey (M : Bytes) : (Spec.EcKey.decodePublicKey C M).map point =
    if M.length = 2 * C.len + 1 then octetsToPoint (domain C).toCurve M else none := by
  have := mlen_pos (K := .prime C.p)
  ext P
  obtain ⟨Q, rfl⟩ := point_surjective P
  simp only [Option.map_eq_some_iff, point_injective.eq_iff, exists_eq_right, decode_iff len,
    Option.ite_none_right_eq_some, onCurve, encodePoint len]
  rw [octetsToPoint_eq_some_iff]
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun e => .inr (.inl e.2), ?_⟩
  rintro (rfl | rfl | ⟨_, _, _, _, rfl | rfl⟩) <;> cases Q <;> simp [pointToOctets, point] at h ⊢ <;> omega

/-- All strings and points. Theirs is a relation, and leaves out the first octet 03 for `y = 0`. -/
theorem matchesCompressedPublicKey (M : Bytes) (Q) : Spec.EcKey.matchesCompressedPublicKey C M Q ↔
    (M.length = C.len + 1 ∧ octetsToPoint (domain C).toCurve M = some (point Q)) ∧
      ¬∃ x, Q = .affine x 0 ∧ M.head? = some 3 := by
  have pos := mlen_pos (K := .prime C.p)
  rw [octetsToPoint_eq_some_iff, ← onCurve]
  cases Q with
  | infinity =>
    refine iff_of_false id ?_
    rintro ⟨⟨h, -, rfl | rfl | ⟨_, _, e, -⟩⟩, -⟩
    exacts [by simp [pointToOctets, point] at h; omega, by simp [pointToOctets, point] at h; omega, nomatch e]
  | affine x y =>
    have neg (y : GF C.p) (h : -y = y) : y = 0 := by
      rwa [neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero_iff_left GF.two_ne_zero'] at h
    have zero : pointToOctets (K := .prime C.p) true (point (.affine x 0)) =
        2 :: elementToOctets (K := .prime C.p) x := by
      simp [pointToOctets, point, compressedY, GF.val, Fin.ext_iff]
    rw [matches_iff len, encodeCompressedPoint len]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨⟨by simp [pointToOctets, point, len], c, .inl rfl⟩, ?_⟩
      rintro ⟨_, ⟨⟩, h⟩
      rw [zero] at h; cases h
    · rintro ⟨⟨h, c, rfl | rfl | ⟨_, _, ⟨⟩, e, h'⟩⟩, n⟩
      · exact ⟨c, rfl⟩
      · simp [pointToOctets, point] at h; omega
      obtain rfl := neg y (Prod.ext_iff.1 (Option.some.inj e)).2
      rcases h' with rfl | rfl
      exacts [⟨c, zero.symm⟩, (n ⟨_, rfl, rfl⟩).elim]

/-- All strings. -/
theorem compressPublicKey (M : Bytes) : Spec.EcKey.compressPublicKey C M =
    if M.length = 2 * C.len + 1 then (octetsToPoint (domain C).toCurve M).map (pointToOctets true) else none := by
  have := congrArg (Option.map (pointToOctets (K := .prime C.p) true)) (decodePublicKey len M)
  rwa [Option.map_map, apply_ite (Option.map _), Function.comp_def, ← funext (encodeCompressedPoint len)] at this

variable [v : (domain C).Valid]

/-- On valid parameters, where no point has `y = 0`, the relation is our conversion. -/
theorem matchesCompressedPublicKey_valid (M : Bytes) (Q) : Spec.EcKey.matchesCompressedPublicKey C M Q ↔
    M.length = C.len + 1 ∧ octetsToPoint (domain C).toCurve M = some (point Q) := by
  rw [matchesCompressedPublicKey len, and_iff_left_iff_imp]
  rintro ⟨-, e⟩ ⟨x, rfl, -⟩
  let P : (domain C).Point := ⟨_, octetsToPoint_onCurve _ e⟩
  have := Fact.mk Nat.prime_two
  have two : addOrderOf P = 2 := addOrderOf_eq_prime
    (by rw [two_nsmul, ← Curve.Point.val_eq_none, Curve.Point.val_add]
        exact if_yes (c := x = x ∧ (0 : GF C.p) = -0) ⟨rfl, neg_zero.symm⟩ ..)
    (mt Curve.Point.val_eq_none.2 nofun)
  have := addOrderOf_dvd_natCard P
  rw [two, v.card, show (domain C).h * _ = _ from Nat.one_mul _,
    Nat.prime_dvd_prime_iff_eq Nat.prime_two v.prime] at this
  exact v.two_lt.ne this

/-! ## 3.2 Key pairs and 3.3 Diffie-Hellman primitives -/

/-- The public key in a string, by 2.3.4 and 3.2.2.1. -/
def validated {K} (T : Domain K) (M : Bytes) : Option (Point K) :=
  (octetsToPoint T.toCurve M).filter fun Q => validatePublicKey T Q.val

/-- All strings. Theirs leaves out step 4 of 3.2.2.1, which passes on a curve of prime order. -/
theorem decodePublicKey_valid (M : Bytes) : (Spec.EcKey.decodePublicKey C M).map point =
    if M.length = 2 * C.len + 1 then validated (domain C) M else none := by
  have := mlen_pos (K := .prime C.p)
  rw [decodePublicKey len, validated]
  split; swap; · rfl
  cases e : octetsToPoint (domain C).toCurve M with | none => rfl | some Q => ?_
  refine (if_yes (c := validatePublicKey _ _) ?_ ..).symm
  rw [validatePublicKey_eq, Sp800186.fullValidation_eq_partial _ rfl, Sp800186.partialValidation_iff]
  obtain _ | P := Q
  · obtain ⟨-, rfl | rfl | ⟨_, _, ⟨⟩, -⟩⟩ := (octetsToPoint_eq_some_iff _).1 e <;> simp [pointToOctets] at * <;> omega
  · exact ⟨P, octetsToPoint_onCurve _ e, rfl⟩

/-- All pairs of coordinates. -/
theorem decodePublicKey_encodePoint (Q) : Spec.EcKey.decodePublicKey C (Spec.EcKey.encodePoint Q) =
    if validatePublicKey (domain C) (Point.val (K := .prime C.p) (point Q)) then some Q else none := by
  ext Q'
  simp only [decode_iff len, encodePoint len, onCurve, Option.ite_none_right_eq_some, Option.some.injEq,
    validatePublicKey_eq, Sp800186.fullValidation_eq_partial (domain C) rfl, Sp800186.partialValidation_iff,
    Point.val_injective.eq_iff]
  rcases Q with _ | ⟨x, y⟩ <;> rcases Q' with _ | ⟨x', y'⟩ <;> simp [point, pointToOctets]
  constructor
  · rintro ⟨-, c, e⟩
    obtain ⟨ex, ey⟩ := List.append_inj e (by simp)
    cases elementToOctets_injective (Vector.toList_inj.1 ex); cases elementToOctets_injective (Vector.toList_inj.1 ey)
    exact ⟨c, rfl, rfl⟩
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨by omega, c, rfl⟩

end

/-- All curves and all keys in range. -/
theorem publicKey (d : Interval (domain C).n) :
    (Spec.EcKey.publicKey C d).map point = some (generateKeyPair (domain C) d).Q := by
  have : 1 ≤ d.val ∧ d.val ≤ C.n - 1 := d.2
  rw [Spec.EcKey.publicKey, if_yes (by omega)]; exact congrArg some (mul ..)

/-- With the cofactor 1 the two primitives are one. -/
theorem chosenDH_eq (cofactor : Bool) : chosenDH (domain C) cofactor = DH (domain C) := by
  cases cofactor
  · rfl
  · funext d Q; rw [chosenDH, if_yes rfl, cofactorDH, show (domain C).h * _ = _ from Nat.one_mul _]; rfl

private theorem exchange_eq (len : C.len = mlen (.prime C.p)) (d : Interval (domain C).n) (M : Bytes) :
    Spec.Ecdh.exchange C d M = ((Spec.EcKey.decodePublicKey C M).map point).bind fun Q =>
      (DH (domain C) d Q).map fun z => (elementToOctets z).toList := by
  have : 1 ≤ d.val ∧ d.val ≤ C.n - 1 := d.2
  rw [Spec.Ecdh.exchange, if_yes (by omega)]
  cases Spec.EcKey.decodePublicKey C M with
  | none => rfl
  | some Q =>
    simp only [Option.map_some, Option.bind_some, DH, ← mul]
    cases Spec.Weierstrass.mul .. with
    | infinity => rfl
    | affine x => exact congrArg some (elementToOctets_eq len x)

section
variable (len : C.len = mlen (.prime C.p)) [GF.OddPrime C.p]
include len

/-- All keys in range and all strings, with either primitive. The point is on the curve, and may be outside the subgroup
of `G` if there are more than `n` points. -/
theorem exchange (cofactor : Bool) (d : Interval (domain C).n) (M : Bytes) : Spec.Ecdh.exchange C d M =
    if M.length = 2 * C.len + 1 then do
      elementToOctets (← chosenDH (domain C) cofactor d (← octetsToPoint (domain C).toCurve M))
    else none := by
  rw [exchange_eq len, decodePublicKey len, chosenDH_eq]
  split
  · simp only [Option.map_eq_bind]; rfl
  · rfl

variable [(domain C).Valid]

/-- The same on valid parameters, where the key passes 3.2.2.1. -/
theorem exchange_valid (cofactor : Bool) (d : Interval (domain C).n) (M : Bytes) : Spec.Ecdh.exchange C d M =
    if M.length = 2 * C.len + 1 then do
      elementToOctets (← chosenDH (domain C) cofactor d (← validated (domain C) M))
    else none := by
  rw [exchange_eq len, decodePublicKey_valid len, chosenDH_eq]
  split
  · simp only [Option.map_eq_bind]; rfl
  · rfl

omit [(domain C).Valid] in
/-- 6.1.3, for all keys in range and all points on the curve. Theirs ends before the key derivation. -/
theorem agreeDH_eq (KDF : KDF) (cofactor : Bool) (d : Interval (domain C).n) {Q}
    (h : Spec.Weierstrass.onCurve C Q) (info : Bytes) (l : ℕ) :
    (Spec.Ecdh.exchange C d (Spec.EcKey.encodePoint Q)).bind (KDF · l info) =
      agreeDH (domain C) KDF cofactor d (point Q) info l := by
  rw [exchange len cofactor, encodePoint len, octetsToPoint_pointToOctets _ _ ((onCurve Q).1 h), agreeDH]
  cases Q with
  | infinity =>
    have zero : (domain C).mul d none = none :=
      iterate_induction (fun _ P => P = none) rfl rfl (by rintro _ _ _ _ rfl rfl; rfl) _
    have := mlen_pos (K := .prime C.p)
    rw [if_no (by simp [pointToOctets, point]; omega), chosenDH_eq, DH, point, zero]; rfl
  | affine x y =>
    rw [if_yes (by simp [pointToOctets, point, len]; omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_assoc]

end

/-! ## 4.1 ECDSA

Their operations take the hash value, and `G` is any hash function of theirs that agrees with `H`. -/

theorem same : Same Spec.Hmac.sha1 SHA1 ∧ Same Spec.Hmac.sha224 SHA224 ∧ Same Spec.Hmac.sha256 SHA256 ∧
    Same Spec.Hmac.sha384 SHA384 ∧ Same Spec.Hmac.sha512 SHA512 :=
  ⟨⟨rfl, fun m h => by rw [(hash_eq_fips180 m).1]; exact Fips180.sha1 ..⟩,
   ⟨rfl, fun m h => by rw [(hash_eq_fips180 m).2.1]; exact Fips180.sha224 ..⟩,
   ⟨rfl, fun m h => by rw [(hash_eq_fips180 m).2.2.1]; exact Fips180.sha256 ..⟩,
   ⟨rfl, fun m h => by rw [(hash_eq_fips180 m).2.2.2.1]; exact Fips180.sha384 ..⟩,
   ⟨rfl, fun m h => by rw [(hash_eq_fips180 m).2.2.2.2]; exact Fips180.sha512 ..⟩⟩

/-- The hypothesis `bits` fails only if `n` is a power of two. -/
theorem nBits_eq_iff : Spec.Ecdsa.nBits C = clog2 C.n ↔ ¬C.n.isPowerOfTwo := by
  have := NeZero.ne C.n
  have lo := Nat.log2_self_le this
  have hi := @Nat.lt_log2_self C.n
  rw [Spec.Ecdsa.nBits, clog2_eq_clog]
  refine ⟨fun e ⟨k, h⟩ => by simp [h] at e, fun n => le_antisymm ?_ ((Nat.clog_le_iff_le_pow one_lt_two).2 hi.le)⟩
  exact (Nat.lt_clog_iff_pow_lt one_lt_two).2 (lo.lt_of_ne fun e => n ⟨_, e.symm⟩)

/-- All pairs of numbers that fit. -/
theorem encode (r s : ℕ) (hr hs) :
    Spec.Ecdsa.encode C (r, s) = (integerToOctets r C.len hr ++ integerToOctets s C.len hs).toList := by
  rw [Spec.Ecdsa.encode, integerToOctets_eq _ _ hr, integerToOctets_eq _ _ hs, Vector.toList_append]

variable (bits : Spec.Ecdsa.nBits C = clog2 C.n)
include bits

/-- All hash values. -/
theorem hashToInt {l : ℕ} (h : Vector Byte l) : Spec.Ecdsa.hashToInt C h.toList = deriveInteger (domain C) h := by
  rw [deriveInteger_eq, Spec.Ecdsa.hashToInt, bits, octetsToInteger_eq, Vector.length_toList]
  split
  · rw [Nat.sub_eq_zero_of_le ‹_›]; exact (Nat.div_one _).symm
  · exact Nat.shiftRight_eq_div_pow ..

variable {G H} (same : Same G H) (M : Bytes) (h : M.length < H.max)
include same h

section
variable (d : Interval (domain C).n) (draw : ℕ → Interval (domain C).n) (criteria : ℕ → Bool)

omit bits same h in
/-- Their signature with the secret `k`, if it meets the criteria. -/
def turn (G : Spec.Hmac.HashFunction) (M : Bytes) (d : ℕ) (criteria : ℕ → Bool) (k : ℕ) : Option (ℕ × ℕ) :=
  (Spec.Ecdsa.signWith C d (Spec.Ecdsa.hashToInt C (G.hash M)) k).filter fun σ => criteria σ.1

omit bits same h in
/-- The body of our loop. -/
private def body {K} (T : Domain K) (H : Hash) (M : Bytes) (d k : ℕ) (criteria : ℕ → Bool)
    (again : IfEnds (Option (ℕ × ℕ))) : IfEnds (Option (ℕ × ℕ)) :=
  match T.mul k T.G with
  | none => again
  | some (x, _) =>
    if elementToInteger x % T.n = 0 ∨ ¬criteria (elementToInteger x % T.n) then again else
    match Sec1.hash H M with
    | none => some none
    | some h =>
      let s := (GF.ofNat T.n k)⁻¹ * .ofNat T.n (deriveInteger T h + elementToInteger x % T.n * d)
      if s = 0 then again else some (some (elementToInteger x % T.n, s.val))

private theorem pass (k : Interval (domain C).n) (again) :
    body (domain C) H M d k criteria again = (turn (C := C) G M d criteria k).elim again (some ∘ some) := by
  have : 1 ≤ d.val ∧ d.val ≤ C.n - 1 := d.2
  have : 1 ≤ k.val ∧ k.val ≤ C.n - 1 := k.2
  rw [body, turn, Spec.Ecdsa.signWith, if_yes (by omega), same.hash M h, hashToInt bits, ← base, ← mul,
    Sec1.hash, dif_yes h]
  cases Spec.Weierstrass.mul .. with
  | infinity => rfl
  | affine x =>
    have s (e r : ℕ) : Spec.Weierstrass.pow (Fin.ofNat C.n k) (C.n - 2) * (.ofNat _ e + .ofNat _ r * .ofNat _ d) =
        (GF.ofNat C.n k)⁻¹ * GF.ofNat C.n (e + r * d) :=
      congrArg₂ _ (Curve.pow (GF.ofNat ..) _) (Fin.ext (by simp [GF.ofNat, Fin.val_add, Fin.val_mul]))
    have cases (r : ℕ) (s : Fin C.n) :
        (if r = 0 ∨ ¬criteria r then again else if s = 0 then again else some (some (r, s.val))) =
        ((if r = 0 ∨ s = 0 then none else some (r, s.val)).filter fun σ => criteria σ.1).elim again (some ∘ some) := by
      by_cases r = 0 <;> by_cases s = 0 <;> by_cases criteria r <;> simp [*, Option.filter]
    simp only [s]; exact cases ..

/-- All curves, keys, draws, criteria and messages that the hash function admits. Theirs is one turn of the loop, and
has no value where the loop goes on. -/
theorem sign_turn (i : ℕ) : sign (domain C) H d M draw criteria i =
    (turn (C := C) G M d criteria (draw i)).elim (sign (domain C) H d M draw criteria (i + 1)) (some ∘ some) := by
  rw [sign]; exact pass bits same M h d criteria ..

/-- Our loop ends if and only if theirs has a value for some draw, and gives the first such value. -/
theorem sign_eq_some_iff (i : ℕ) (σ) : sign (domain C) H d M draw criteria i = some σ ↔ σ ≠ none ∧
    ∃ n, turn (C := C) G M d criteria (draw (i + n)) = σ ∧
      ∀ j < n, turn (C := C) G M d criteria (draw (i + j)) = none := by
  constructor
  · refine sign.partial_correctness (domain C) H d M draw criteria (fun i σ => σ ≠ none ∧ ∃ n,
      turn (C := C) G M d criteria (draw (i + n)) = σ ∧
      ∀ j < n, turn (C := C) G M d criteria (draw (i + j)) = none) ?_ i σ
    intro f ih i σ e
    replace e := (pass bits same M h d criteria (draw i) (f (i + 1))).symm.trans e
    cases t : turn (C := C) G M d criteria (draw i) <;> rw [t] at e
    · obtain ⟨s, n, e, no⟩ := ih _ _ e
      refine ⟨s, n + 1, by rwa [Nat.add_comm n, ← Nat.add_assoc], ?_⟩
      rintro (_ | j) hj
      exacts [t, by rw [Nat.add_comm j, ← Nat.add_assoc]; exact no j (by omega)]
    · cases e; exact ⟨nofun, 0, t, nofun⟩
  · rintro ⟨s, n, rfl, no⟩
    induction n generalizing i with
    | zero => rw [sign_turn bits same M h]; cases t : turn .. <;> simp_all
    | succ n ih =>
      rw [Nat.add_comm n, ← Nat.add_assoc] at s ⊢
      rw [sign_turn bits same M h, show turn _ _ _ _ (draw i) = none from no 0 (by omega)]
      exact ih _ (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1]; exact no _ (by omega)) s

end

/-- All curves, pairs of coordinates and natural numbers `r`, `s`. -/
theorem verifyWith (Q) (r s : ℕ) : Spec.Ecdsa.verifyWith C Q (Spec.Ecdsa.hashToInt C (G.hash M)) r s =
    verify (domain C) H (point Q) M r s := by
  have := NeZero.pos C.n
  have u (e : ℕ) : (Fin.ofNat C.n e * Spec.Weierstrass.pow (Fin.ofNat C.n s) (C.n - 2)).val =
      (GF.ofNat (domain C).n e * (GF.ofNat (domain C).n s)⁻¹).val :=
    congrArg (Fin.val <| _ * ·) (Curve.pow (GF.ofNat ..) _)
  rw [Bool.eq_iff_iff, verify, verifyWith_iff, Spec.Ecdsa.verifyWith, same.hash M h, hashToInt bits]
  rw [← base]
  simp only [u, ← mul, ← add, Sec1.hash, dif_yes h, Option.some.injEq, exists_and_left, exists_eq_left']
  generalize Spec.Weierstrass.add .. = R
  change _ ↔ (_ ∧ r ≤ C.n - 1) ∧ (_ ∧ s ≤ C.n - 1) ∧ ∃ x : Fin C.p, x.val % C.n = r ∧ _
  split_ifs with c
  · cases R <;> simp [point]
    exact ⟨fun e => ⟨by omega, by omega, _, e, _, rfl⟩, by rintro ⟨-, -, _, e, _, ⟨⟩⟩; exact e⟩
  · simp; omega

variable (len : C.len = mlen (.prime C.p)) [GF.OddPrime C.p] [(domain C).Valid]
include len

/-- All strings for the key and the signature. SEC 1 has no such form of signatures, and theirs reads `s` from all
octets after the first `len`. -/
theorem verify_eq (K S : Bytes) : Spec.Ecdsa.verify C K (Spec.Ecdsa.hashToInt C (G.hash M)) S =
    (K.length = 2 * C.len + 1 && (validated (domain C) K).any fun Q =>
      verify (domain C) H Q M (octetsToInteger (S.take C.len)) (octetsToInteger (S.drop C.len))) := by
  have e := decodePublicKey_valid len K
  rw [Spec.Ecdsa.verify]
  cases k : Spec.EcKey.decodePublicKey C K <;> rw [k] at e <;> split at e
  · simp [← e]
  · simp [‹¬K.length = _›]
  · simp [← e, ‹K.length = _›, verifyWith bits same M h, octetsToInteger_eq]
  · cases e

/-- All pairs of coordinates and all pairs of numbers that fit, each in their encoding. -/
theorem verify_encode (Q) {r s : ℕ} (hr : r < 2 ^ (8 * C.len)) (hs : s < 2 ^ (8 * C.len)) :
    Spec.Ecdsa.verify C (Spec.EcKey.encodePoint Q) (Spec.Ecdsa.hashToInt C (G.hash M)) (Spec.Ecdsa.encode C (r, s)) =
      (validatePublicKey (domain C) (Point.val (K := .prime C.p) (point Q)) &&
        verify (domain C) H (point Q) M r s) := by
  rw [Spec.Ecdsa.verify, decodePublicKey_encodePoint len, encode r s hr hs, Vector.toList_append,
    List.take_left' (by simp), List.drop_left' (by simp), octetsToInteger_eq, octetsToInteger_eq,
    octetsToInteger_integerToOctets, octetsToInteger_integerToOctets]
  cases validatePublicKey .. <;> simp [verifyWith bits same M h]

omit bits same h len [GF.OddPrime C.p] [(domain C).Valid]

/-- C.4: all keys in range, if `len` is also the length of `n`. -/
theorem privateKey_eq (len : C.len = ceilDiv (clog2 C.n) 8) (d : Interval (domain C).n) :
    Spec.Weierstrass.toBytes C.len d = (ASN1.privateKey (domain C) d).toList := by
  rw [len]; exact integerToOctets_eq ..

/-- Theirs also take keys and draws out of range, and refuse them. -/
theorem range {d : ℕ} (h : ¬(1 ≤ d ∧ d ≤ C.n - 1)) (e k M) : Spec.EcKey.publicKey C d = none ∧
    Spec.Ecdh.exchange C d M = none ∧ Spec.Ecdsa.signWith C d e k = none ∧ Spec.Ecdsa.signWith C k e d = none :=
  ⟨if_no (by omega) .., if_no (by omega) .., if_no (by omega) .., if_no (by omega) ..⟩

end Agree.Sec1
