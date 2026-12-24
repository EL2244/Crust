import Standards.Rfc9381
import Theorems.Rfc9381Second.Suites

/-! The two texts of RFC 9381 agree. A suite of the second text is carried to a suite of the first, and a result is
carried by `Except.toOption`, which forgets the reason for a refusal. -/
namespace Standards.Rfc9381Second.Agree
open Mathematics Rfc9381 Rfc8017

/-! ## Results, numbers and strings -/

section
variable {α β : Type} {e : Refusal}

@[simp] private theorem toOption_orElse (x : Option α) : (orElse e x).toOption = x := by cases x <;> rfl
@[simp] private theorem toOption_pure (a : α) : (pure a : Result α).toOption = some a := rfl
@[simp] private theorem toOption_map (x : Result α) (f : α → β) : (x.map f).toOption = x.toOption.map f := by
  cases x <;> rfl
private theorem toOption_bind (x : Result α) (f : α → Result β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl
private theorem bind_require (p : Prop) [Decidable p] (f : PLift p → Option β) :
    (require p e).toOption.bind f = if h : p then f ⟨h⟩ else none := by
  unfold require; split <;> rfl
@[simp] private theorem map_require (p : Prop) [Decidable p] (f : PLift p → β) :
    (f <$> require p e).toOption = if h : p then some (f ⟨h⟩) else none := by
  unfold require; split <;> rfl

end

theorem size_eq_k (n : ℕ) : size n = k n := by unfold size k modBits ceilDiv; omega

theorem size_eq_rolen (q : ℕ) [NeZero q] : size q = Rfc6979.rolen q := by
  rw [Rfc6979.rolen, Rfc6979.qlen, if_no (NeZero.ne q)]; exact size_eq_k q

def string_to_int : Endian → Bytes → ℕ
  | .big => OS2IP
  | .little => natOfBytesLE

def int_to_string : Endian → (a len : ℕ) → Option (Vector Byte len)
  | .big => I2OSP
  | .little => fun a len => (I2OSP a len).map Vector.reverse

theorem number {len : ℕ} (o : Endian) (X : Vector Byte len) : (o.number X).val = string_to_int o X := by
  obtain ⟨⟨X⟩, rfl⟩ := X
  rw [number_eq, finFunctionFinEquiv_apply]
  cases o
  · exact (Fintype.sum_equiv Fin.revPerm _ _ fun i => by
      have := i.2; simp [digits, Endian.place] at *; omega).trans (OS2IP_eq X).symm
  · exact (natOfBytesLE_eq X).symm

theorem string_eq_some {o : Endian} {a len : ℕ} {X} : int_to_string o a len = some X ↔ (o.number X).val = a := by
  rw [number]
  cases o
  · exact I2OSP_eq_some
  · simp only [int_to_string, string_to_int, Option.map_eq_some_iff, I2OSP_eq_some, OS2IP, natOfBytesBE]
    exact ⟨by rintro ⟨_, rfl, rfl⟩; simp, fun e => ⟨X.reverse, by simpa using e, by simp⟩⟩

theorem string (o : Endian) (a len : ℕ) :
    int_to_string o a len = if h : a < 256 ^ len then some (o.string ⟨a, h⟩) else none := by
  split
  · rw [string_eq_some, number_string]
  · exact Option.eq_none_iff_forall_ne_some.2 fun X e => ‹¬_› (string_eq_some.1 e ▸ Fin.isLt _)

/-! ## 4 RSA-FDH-VRF -/

namespace RSA
open Rfc9381Second.RSA
variable (S : Suite) (sizes : S.id.length + 2 ^ 32 < S.Hash.max) {salt : ℕ → Bytes → Option Bytes} {input : Bytes}

private theorem I2OSP_eq (a len : ℕ) :
    I2OSP a len = if h : a < 256 ^ len then some (Endian.big.string ⟨a, h⟩) else none := string .big a len

abbrev suite (salt : ℕ → Bytes → Option Bytes) : RSAFDHVRF := ⟨S.Hash, S.id, salt, sizes⟩

theorem MGF_salt (n : Modulus) (input : Bytes) : Rfc9381.MGF_salt n input = some (Rfc9381Second.RSA.salt n).toList := by
  rw [Rfc9381.MGF_salt, ← size_eq_k]
  simp [I2OSP_eq, Rfc9381Second.RSA.salt, lt_size, show size n < 4294967296 from n.2]

theorem suites : RSA_FDH_VRF_SHA256 = suite SHA256 (by decide) Rfc9381.MGF_salt ∧
    RSA_FDH_VRF_SHA384 = suite SHA384 (by decide) Rfc9381.MGF_salt ∧
    RSA_FDH_VRF_SHA512 = suite SHA512 (by decide) Rfc9381.MGF_salt := ⟨rfl, rfl, rfl⟩

theorem prove (key : Pair) (e : key.K.n = key.P.n) (hs : salt key.P.n input = some (S.salt key.P.n)) (alpha h) :
    (RSAFDHVRF_prove (suite S sizes salt) key.K alpha input h).map Vector.toList =
      ((S.prove key alpha).map Vector.toList).toOption := by
  unfold RSAFDHVRF_prove
  rw [e, ← size_eq_k]
  simp [Suite.prove, Suite.EM, toOption_bind, hs, I2OSP_eq, number, string_to_int]

theorem proof_to_hash {k : ℕ} (pi : Vector Byte k) (h) :
    S.proofToHash pi = .ok (RSAFDHVRF_proof_to_hash (suite S sizes salt) pi h) :=
  require_bind.2 ⟨by simp; omega, rfl⟩

theorem verify (P : Public) (hs : salt P.n input = some (S.salt P.n)) (alpha) (pi : Vector Byte (k P.val.n)) (h) :
    RSAFDHVRF_verify (suite S sizes salt) P alpha pi input h = (S.vrf.verify P alpha pi).toOption := by
  simp only [RSAFDHVRF_verify, VRF.verify, proof_to_hash S sizes (salt := salt) pi h]
  generalize RSAFDHVRF_proof_to_hash (suite S sizes salt) pi h = beta
  change salt P.val.n input = _ at hs
  revert pi; rw [← size_eq_k]; intro pi
  simp only [Suite.check, Suite.EM, toOption_bind, bind_require, number, string_to_int, toOption_orElse, toList_first,
    dif_yes (c := pi.toList.length = size P.n) pi.length_toList,
    List.take_of_length_le (l := pi.toList) (i := size P.n) pi.length_toList.le]
  by_cases lt : OS2IP pi.toList < P.val.n <;> simp [RSAVP1, hs, lt, Option.bind_assoc, Except.toOption]
  exact Option.bind_congr fun _ _ => (apply_ite (Option.bind · fun _ => some beta) _ (some ()) none).symm

theorem hash (key : Pair) (e : key.K.n = key.P.n) (hs : salt key.P.n input = some (S.salt key.P.n)) (alpha h) :
    some (RSAFDHVRF_hash (suite S sizes salt) key.K alpha input h) = (S.vrf.hash key alpha).map Except.toOption := by
  simp only [VRF.hash, Option.map_some, toOption_bind, ← prove S sizes key e hs alpha h, RSAFDHVRF_hash]
  cases RSAFDHVRF_prove (suite S sizes salt) key.K alpha input h <;>
    simp [proof_to_hash S sizes (salt := salt) _ h, Except.toOption]

end RSA

/-! ## 5 ECVRF -/

namespace EC
open Rfc9381Second.EC Mathematics.EC
variable {E : Type} [Zero E] [Sub E] [SMul ℕ E] [DecidableEq E]

/-- The operations of the first text, which are those of the second on the points that satisfy `On`. -/
structure Operations (O : EC.Options E) where
  add : E → E → E
  neg : E → E
  mul : ℕ → E → E
  decode : Bytes → Option E
  On : E → Prop
  sub_eq : ∀ P Q, add P (neg Q) = P - Q
  mul_eq : ∀ k {P}, On P → mul k P = k • P
  decode_eq : decode = O.decode
  cofactor : ∀ P : E, ¬O.cofactor > 1 → O.cofactor • P = P
  base : On O.B
  decoded : ∀ {s P}, O.decode s = some P → On P

abbrev options {O : EC.Options E} (R : Operations O) : Rfc9381.Options where
  Point := E
  identity := 0
  add := R.add
  neg := R.neg
  mul := R.mul
  fLen := O.fLen
  ptLen := O.ptLen
  q := O.q
  cLen := O.cLen
  cofactor := O.cofactor
  B := O.B
  Hash := O.Hash
  suite_string := O.id
  int_to_string := int_to_string O.endian
  string_to_int := string_to_int O.endian
  point_to_string P := O.encode P
  string_to_point := R.decode
  sizes := O.sizes
  too_large a len h := by rw [string, dif_no h.not_gt]
  short P := (O.encode P).2

section
variable {O : EC.Options E} (R : Operations O)

private theorem mul (k : ℕ) {P : E} (h : R.On P) :
    @HMul.hMul ℕ E E (instHMulNatPoint (options R)) k P = k • P := R.mul_eq k h
private theorem sub (P Q : E) : @HSub.hSub E E E (@instHSub E (instSubPoint (options R))) P Q = P - Q := R.sub_eq P Q

theorem qLen : (options R).qLen = size O.q := (size_eq_rolen _).symm

omit [Sub E] [SMul ℕ E] in
private theorem idle {H : Option E} : H = none ∨ H = some 0 ↔ H.filter (· ≠ 0) = none := by cases H <;> simp

private theorem loop {interpret} (on : ∀ s P, interpret s = some P → R.On P) (salt alpha : Bytes) (ctr H) :
    ECVRF_encode_to_curve_try_and_increment.while (options R) interpret salt alpha ctr H = (H.filter (· ≠ 0)).or
      (if h : _ then ((List.finRange 256).drop ctr).findSome? (O.attempt interpret (salt ++ alpha) h) else none) := by
  fun_induction ECVRF_encode_to_curve_try_and_increment.while (options R) interpret salt alpha ctr H
  next ctr H h e =>
    have : 256 ≤ ctr := by simpa [string] using e
    rw [idle.1 h]; simp [List.drop_of_length_le, this]
  next ctr H _ _ h _ e _ long =>
    rw [idle.1 h, dif_no (by simp +zetaDelta at long ⊢; omega)]; rfl
  next ctr H _ _ h c e _ short _ _ H' ih =>
    obtain ⟨lt, rfl⟩ : ∃ lt : ctr < 256 ^ 1, O.endian.string ⟨ctr, lt⟩ = c := by simpa [string] using e
    have short : O.id.length + (salt ++ alpha).length + 3 < O.Hash.max := by simp +zetaDelta at short ⊢; omega
    have : H'.filter (· ≠ 0) = O.attempt interpret (salt ++ alpha) short ⟨ctr, lt⟩ := by
      simp +zetaDelta only [Options.attempt, Options.oracle, Options.frame, Use.front, List.append_assoc]
      refine congrArg _ (Option.map_congr fun P hP => ?_)
      split
      · exact R.mul_eq _ (on _ _ hP)
      · exact (R.cofactor P ‹_›).symm
    rw [ih, this, idle.1 h, dif_yes short, dif_yes short, List.drop_eq_getElem_cons (i := ctr) (by simpa using lt),
      List.findSome?_cons, List.getElem_finRange]
    split <;> simp_all
  next ctr H h =>
    obtain ⟨P, e⟩ := Option.ne_none_iff_exists'.1 (mt idle.2 h)
    rw [e, (Option.filter_eq_some_iff.1 e).1]; rfl

theorem try_and_increment {interpret} (on : ∀ s P, interpret s = some P → R.On P) (salt alpha : Bytes) (h) :
    ECVRF_encode_to_curve_try_and_increment (options R) interpret salt alpha h =
      (O.tryAndIncrement interpret salt alpha h).toOption := by
  simp [ECVRF_encode_to_curve_try_and_increment, loop R on, Options.tryAndIncrement, toOption_bind, bind_require]

theorem DST (ID : Bytes) : Rfc9381.DST (options R) ID = O.DST ID := (DST_eq ..).symm

theorem h2c_suite {p : ℕ} [NeZero p] (T : Rfc9380.Suite (GF p) E) (salt alpha : Bytes) :
    ECVRF_encode_to_curve_h2c_suite (options R) T salt alpha = (O.h2cSuite T salt alpha).toOption := by
  rw [Options.h2cSuite, toOption_orElse, ← DST R]; rfl

theorem nonce_RFC6979 (x) (m : Text O.ptLen) (h) : (ECVRF_nonce_generation_RFC6979 (options R) x m h).map (·.val) =
    (O.nonce6979 x m h.2).map (·.val) := by
  simp only [Options.nonce6979, Option.map_map]; rfl

theorem nonce_RFC8032 (SK : Vector Byte 32) (m : Text O.ptLen) (h) :
    ECVRF_nonce_generation_RFC8032 (options R) SK m h = O.nonce8032 SK m h.1 := by
  have e (X : Vector Byte O.Hash.L) (h) : first 32 (X.toList.drop 32) h =
      .ofFn fun i : Fin 32 => X[32 + i.val]'(by simp at h; omega) := by ext1; simp
  simp only [ECVRF_nonce_generation_RFC8032, Options.nonce8032, Options.kString, number, e]

theorem challenge (X : Claim E) (U V : E) :
    ECVRF_challenge_generation (options R) X.Y X.H X.Gamma U V = O.challenge X U V := by
  simp [ECVRF_challenge_generation, Options.challenge, number, Options.oracle, Options.frame, Use.front]

theorem decode_proof (pi) : ECVRF_decode_proof (options R) pi =
    (O.decodeProof pi.toList).toOption.map fun D => (D.Gamma, D.c.val, D.s.val) := by
  simp [ECVRF_decode_proof, Options.decodeProof, toOption_bind, bind_require, number, qLen, R.decode_eq]
  simp only [← not_lt, ite_not]

theorem validate_key {Y : E} (h : R.On Y) : ECVRF_validate_key (options R) Y = !decide (O.Weak Y) := by
  simp [ECVRF_validate_key, mul R _ h, Options.Weak]; rfl

end

variable {S : Suite E} (R : Operations S.toOptions) {salt : Bytes → Bytes → Bytes} {input : Bytes}

abbrev suite (salt : Bytes → Bytes → Bytes) : ECVRF where
  toOptions := options R
  ECVRF_encode_to_curve salt alpha := (S.encodeToCurve salt alpha).toOption
  SK := S.SK
  ECVRF_nonce_generation SK m h := S.nonce SK ⟨m, h⟩
  x := S.scalar
  encode_to_curve_salt := salt

private theorem suite_eq {encode nonce} (e : ∀ salt alpha, encode salt alpha = (S.encodeToCurve salt alpha).toOption)
    (n : ∀ SK m h, nonce SK m h = S.nonce SK ⟨m, h⟩) :
    ⟨options R, encode, S.SK, nonce, S.scalar, salt⟩ = suite R salt := by
  rw [funext₂ e, funext₃ n]

theorem PK_string (SK) : (suite R salt).PK_string SK = S.publicKey SK :=
  congrArg (S.encode · |>.val) (R.mul_eq _ R.base)

theorem proof_to_hash (pi) : ECVRF_proof_to_hash (suite R salt) pi = (S.proofToHash pi.toList).toOption := by
  simp only [ECVRF_proof_to_hash, decode_proof, Options.proofToHash, toOption_map]
  cases e : S.decodeProof pi.toList; · rfl
  obtain ⟨_, -, g, -⟩ := decodeProof_iff.1 e
  simp [Except.toOption, Options.output, Options.oracle, Options.frame, Use.front, mul R _ (R.decoded g)]

variable (on : ∀ {salt alpha H}, S.encodeToCurve salt alpha = .ok H → R.On H) (hs : ∀ PK, salt PK input = S.salt PK)
include on hs

/-- The first text refuses a proof of another length than the stated one, which the ciphersuites never give. -/
theorem prove (validate : Bool) (SK alpha) :
    (ECVRF_prove (suite R salt) SK alpha input).map (·.map Vector.toList) = ((S.vrf validate).prove SK alpha).map
      (·.toOption.filter (·.length = S.ptLen + S.cLen + size S.q)) := by
  simp only [ECVRF_prove, PK_string, hs, Suite.prove, ECVRF.Y]
  cases e : S.encodeToCurve (S.salt (S.publicKey SK)) alpha; · rfl
  next H =>
  simp only [Except.toOption, mul R _ R.base, mul R _ (on e)]
  cases S.nonce SK (S.encode H); · rfl
  next k =>
  obtain ⟨s, e, es⟩ : ∃ s, int_to_string S.endian (S.respond (S.scalar SK) H k).s (options R).qLen = some s ∧
      s.toList = S.endian.string (fit (S.respond (S.scalar SK) H k).s) := by
    rw [qLen]; exact ⟨_, string_eq_some.2 (congrArg _ (number_string ..)), rfl⟩
  simp only [Options.respond] at e es
  simp only [Option.bind_eq_bind, Option.bind_some, challenge R ⟨_, H, S.scalar SK • H⟩, e,
    string_eq_some.2 (congrArg Fin.val (number_string ..))]
  split <;> rename_i h <;> simp [qLen] at h <;>
    simp [Except.map, Options.Proof.string, Options.respond, octets, Option.filter_some, es, h]

theorem verify (validate : Bool) (PK alpha pi) :
    ECVRF_verify (suite R salt) PK alpha pi validate input = ((S.vrf validate).verify PK alpha pi.toList).toOption := by
  simp only [ECVRF_verify, VRF.verify, Suite.check, Suite.readKey, proof_to_hash, decode_proof, hs, R.decode_eq,
    toOption_bind, toOption_orElse, bind_require]
  cases eY : S.decode PK; · rfl
  next Y =>
  cases eD : S.decodeProof pi.toList; · simp [Except.toOption]
  next D =>
  cases eH : S.encodeToCurve (S.salt PK) alpha; · simp [Except.toOption]
  next H =>
  obtain ⟨_, -, g, -⟩ := decodeProof_iff.1 eD
  simp [Except.toOption, validate_key R (R.decoded eY), mul R _ R.base, mul R _ (R.decoded eY), mul R _ (on eH),
    mul R _ (R.decoded g), sub, challenge R ⟨Y, H, D.Gamma⟩, Options.Consistent, Fin.ext_iff, pure, Except.pure]
  grind

/-- For suites with the stated properties, the proofs and the outputs are equal. -/
theorem prove_hash {A : Type} [AddCommGroup A] {M : Model S.toOptions A} (h : Sound M) (validate : Bool) (SK alpha) :
    (ECVRF_prove (suite R salt) SK alpha input).map (·.map Vector.toList) =
      ((S.vrf validate).prove SK alpha).map Except.toOption ∧
    ECVRF_hash (suite R salt) SK alpha input = ((S.vrf validate).hash SK alpha).map Except.toOption := by
  have first := (prove R on hs validate SK alpha).trans (Option.map_congr (g := Except.toOption) fun
    | .error _, _ => rfl
    | .ok _, e => let ⟨_, _, length, _⟩ := verify_prove M h validate e; Option.filter_eq_some_iff.2 ⟨rfl, by simpa⟩)
  refine ⟨first, ?_⟩
  have second := congrArg (Option.map (·.bind fun pi => (S.proofToHash pi).toOption)) first
  simp only [Option.map_map, Function.comp_def, Option.bind_map, ← proof_to_hash R (salt := salt)] at second
  simpa only [ECVRF_hash, VRF.hash, Option.map_map, Function.comp_def, toOption_bind] using second

omit on hs

/-- A suite of the first text and one of the second have the same keys, proofs, outputs and verdicts. -/
def Same (T : ECVRF) (S : Suite E) : Prop :=
  ∃ e : T.SK = S.SK, ∀ validate input alpha,
    (∀ SK, T.PK_string SK = S.publicKey (cast e SK) ∧
      (ECVRF_prove T SK alpha input).map (·.map Vector.toList) =
        ((S.vrf validate).prove (cast e SK) alpha).map Except.toOption ∧
      (ECVRF_hash T SK alpha input).map (·.map Vector.toList) =
        ((S.vrf validate).hash (cast e SK) alpha).map (·.toOption.map Vector.toList)) ∧
    ∀ PK pi, (ECVRF_verify T PK alpha pi validate input).map Vector.toList =
      ((S.vrf validate).verify PK alpha pi.toList).toOption.map Vector.toList

theorem same {A : Type} [AddCommGroup A] {M : Model S.toOptions A} (h : Sound M) (on : ∀ P, R.On (M.ι P)) :
    Same (suite R fun PK _ => S.salt PK) S := by
  have on {salt alpha H} (e : S.encodeToCurve salt alpha = .ok H) : R.On H := let ⟨P, e, _⟩ := h.point e; e ▸ on P
  refine ⟨rfl, fun validate input alpha => ⟨fun SK => ?_, fun PK pi => congrArg _ (verify R on (fun _ => rfl) ..)⟩⟩
  obtain ⟨proof, hash⟩ := prove_hash R (input := input) on (fun _ => rfl) h validate SK alpha
  exact ⟨PK_string .., proof, by rw [hash, Option.map_map]; rfl⟩

end EC

/-! ## 5.5 Ciphersuites -/

namespace P256
open Rfc9381Second.EC EC Sp800186

def operations (id : Byte) : Operations (P256.options id) where
  add := P256.add
  neg := Curve.neg
  mul := P256.mul
  decode := Sec1.octetsToPoint P256.toCurve
  On _ := True
  sub_eq _ _ := rfl
  mul_eq _ _ _ := rfl
  decode_eq := rfl
  cofactor P _ :=
    (iterate.eq_def _ _ _ 1).trans (congrArg (fun Q => P256.add (P256.add Q Q) P) (iterate.eq_def _ _ _ 0))
  base := trivial
  decoded _ := trivial

theorem options_eq : P256_SHA256 = EC.options (operations 1) := rfl

theorem TAI_eq : ECVRF_P256_SHA256_TAI = suite (S := P256.TAI) (operations 1) fun PK _ => PK :=
  suite_eq (S := P256.TAI) (operations 1) (try_and_increment (operations 1) (fun _ _ _ => trivial) · · _)
    fun _ _ _ => rfl

theorem SSWU_eq : ECVRF_P256_SHA256_SSWU = suite (S := P256.SSWU) (operations 2) fun PK _ => PK :=
  suite_eq (S := P256.SSWU) (operations 2) (h2c_suite (operations 2) _) fun _ _ _ => rfl

theorem TAI : Same ECVRF_P256_SHA256_TAI EC.P256.TAI :=
  TAI_eq ▸ same _ Mathematics.EC.P256.sound_TAI fun _ => trivial

theorem SSWU : Same ECVRF_P256_SHA256_SSWU EC.P256.SSWU :=
  SSWU_eq ▸ same _ Mathematics.EC.P256.sound_SSWU fun _ => trivial

end P256

namespace Edwards25519
open Rfc9381Second.EC EC Rfc7748 Rfc8032 Mathematics.EC.Edwards25519

attribute [local irreducible] Ed25519.encode Ed25519.decode Ed25519.secretScalar
  Rfc9380.edwards25519_XMD_SHA512_ELL2_NU

/-- The first text multiplies in extended coordinates, which gives the same result on the curve. -/
def operations (id : Byte) : Operations (Edwards25519.options id) where
  add := edwards25519.add
  neg := Edwards.neg
  mul := Ed25519.mul
  decode := EDWARDS25519_SHA512.string_to_point
  On := edwards25519.OnCurve
  sub_eq _ _ := rfl
  mul_eq k P h := (Ed25519.mul_eq k ⟨P, h⟩).trans (Edwards.Point.val_nsmul ..)
  decode_eq := funext fun s => dite_congr rfl
    (fun h => congrArg Ed25519.decode (Vector.toList_inj.1 (List.take_of_length_le h.le).symm)) fun _ => rfl
  cofactor _ h := absurd (by decide : 8 > 1) h
  base := edwards25519.base.2
  decoded {_ P} e := (decode_iff.1 e).1

theorem options_eq : EDWARDS25519_SHA512 = EC.options (operations 3) := rfl

theorem TAI_eq : ECVRF_EDWARDS25519_SHA512_TAI = suite (S := Edwards25519.TAI) (operations 3) fun PK _ => PK :=
  suite_eq (S := Edwards25519.TAI) (operations 3) (fun _ _ => .trans
    (congrArg (ECVRF_encode_to_curve_try_and_increment _ · _ _ _) (funext fun _ => congrFun (operations 3).decode_eq _))
    (try_and_increment (operations 3) (fun s _ => (operations 3).decoded (s := first 32 s.toList)) ..))
    fun SK m h => congrArg some (nonce_RFC8032 (operations 3) SK ⟨m, h⟩ _)

theorem ELL2_eq : ECVRF_EDWARDS25519_SHA512_ELL2 = suite (S := Edwards25519.ELL2) (operations 4) fun PK _ => PK :=
  suite_eq (S := Edwards25519.ELL2) (operations 4) (h2c_suite (operations 4) _)
    fun SK m h => congrArg some (nonce_RFC8032 (operations 3) SK ⟨m, h⟩ _)

theorem TAI : Same ECVRF_EDWARDS25519_SHA512_TAI EC.Edwards25519.TAI := TAI_eq ▸ same _ sound_TAI Subtype.property

theorem ELL2 : Same ECVRF_EDWARDS25519_SHA512_ELL2 EC.Edwards25519.ELL2 := ELL2_eq ▸ same _ sound_ELL2 Subtype.property

theorem validate_string (y : Vector Byte 32) : edwards25519.validate_string y = false ↔ Edwards25519.Listed y := by
  have this (a : ℕ) (X) : some X = EDWARDS25519_SHA512.int_to_string a 32 ↔ natOfBytesLE X.toList = a :=
    eq_comm.trans ((string_eq_some (o := .little)).trans (by rw [number]; rfl))
  have mask (h) : natOfBytesLE (y.set 31 (y[31] &&& 127#8) h) = _ := mask_eq y
  simp [edwards25519.validate_string, Edwards25519.Listed, this, mask, number, string_to_int, Edwards25519.bad_y2,
    or_iff_not_imp_left]

/-- The second algorithm of the first text is the test of the second. -/
theorem validate_key (P : edwards25519.Point) :
    edwards25519.ECVRF_validate_key P.1 = false ↔ (Edwards25519.options 3).Weak P.1 :=
  (validate_string _).trans (listed_iff 3 (by
    have := P.1.2.val_lt.trans (show p25519 < 2 ^ 255 by decide +kernel)
    rw [number, string_to_int, Ed25519.nat_encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, GF.ofNat_val]))

end Edwards25519

end Standards.Rfc9381Second.Agree
