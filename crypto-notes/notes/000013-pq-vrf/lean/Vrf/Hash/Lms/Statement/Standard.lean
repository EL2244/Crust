import Vrf.Hash.Lms.Statement.Scheme
/-! # The scheme on SHA-256 is LMS

LMS, its tables and SHA-256 are those of note 000014. The claims cover each row of Table 1 of RFC 8554 with each row of Table 2. -/
namespace Vrf.Hash.Lms
open Common Standards.Rfc8554
/-- Bytes in the form of note 000014, and the way back from `vec`. -/
def octets (x : Bytes) : Standards.Bytes := x.map .ofFin
def str {n : ℕ} (x : Vector Standards.Byte n) : Str n := fun i => x[i].toFin
/-- SHA-256 on the bytes of a point. A string that is too long for it gives 0. -/
def sha256 {p : ℕ} (x : Point p Bytes Bytes) : Node :=
  if h : (octets x.bytes).length < 2 ^ 61 then str (Standards.Fips180.SHA256.bytes (octets x.bytes) h) else 0
def Listed (O : LMOTS.ParameterSet) (P : LMS.ParameterSet) : Prop := O ∈ LMOTS.Table1 ∧ P ∈ LMS.Table2
variable [O : LMOTS.ParameterSet] [P : LMS.ParameterSet] (t : Listed O P) (b : Bool)
theorem Listed.sizes {O P} (t : Listed O P) : O.n = 32 ∧ P.m = 32 ∧ 0 < O.p := by
  obtain ⟨u, v⟩ := t
  simp only [LMOTS.Table1, LMS.Table2, List.mem_cons, List.not_mem_nil, or_false] at u v
  rcases u with rfl | rfl | rfl | rfl <;> rcases v with rfl | rfl | rfl | rfl | rfl <;> decide
/-- The shape of two rows. -/
@[reducible] def Listed.shape {O P} (t : Listed O P) (b : Bool) : Shape :=
  have := O.valid; have := P.valid; have := @LMOTS.bounds O
  ⟨P.h, O.p, 2 ^ O.w - 1, fun y i => (digits O t.sizes.1 y i).cast (by omega), by omega, ⟨t.sizes.2.2, by omega⟩, by omega, b⟩
/-- Keys and signatures with their codes of type. -/
def keyBytes (pk : Key) : Bytes := be 4 P.type ++ be 4 O.type ++ .ofFn pk
def onceBytes (π : Proof (t.shape b) Bytes) : Bytes := be 4 O.type ++ .ofFn π.2.1 ++ (List.ofFn fun i => .ofFn (π.2.2.1 i)).flatten
def sigBytes (q : ℕ) (π : Proof (t.shape b) Bytes) : Bytes := be 4 q ++ onceBytes t b π ++ be 4 P.type ++ (π.2.2.2.map .ofFn).flatten
/-- The strings that Algorithm 5 takes: from the seed as in Appendix A, or the starts of the chains. -/
def random (k : Private (t.shape b)) (id : Half) : LMS.Random :=
  k.elim (fun seed => LMS.pseudorandom (some (vec seed t.sizes.2.1)) (some (vec id)))
    fun x => ⟨some (vec id), fun q i => some (vec (x (q, i)) t.sizes.1)⟩

/-- The key, each value of K and each signature are those of the standard. -/
def Signs : Prop := ∀ [O : LMOTS.ParameterSet] [P : LMS.ParameterSet] (t : Listed O P) b k id,
  let s := t.shape b; let pk := key s (M := Id) sha256 k id
  ∃ sk, LMS.generatePrivateKey (random t b k id) = some sk ∧ (LMS.publicKey sk).toList = octets (keyBytes pk) ∧ ∀ q : Fin (2 ^ P.h),
    LMS.OTS_PUB_HASH sk q = vec (once s (M := Id) sha256 k id q) t.sizes.1 ∧ ∀ msg C hm, ∃ S,
      LMS.sign {sk with q := q.castSucc} (octets msg) (some (vec C t.sizes.1)) hm = some (S, {sk with q := q.succ}) ∧
      S.toList = octets (sigBytes t b q (sign s (M := Id) sha256 k pk q msg C))
/-- Under any key, the two verifiers accept the same proofs and find the same K. -/
def Verifies : Prop := ∀ [O : LMOTS.ParameterSet] [P : LMS.ParameterSet] (t : Listed O P) b pk (q : Fin (2 ^ P.h)) m π hm,
  let s := t.shape b
  LMS.verify LMOTS.Table1 LMS.Table2 (octets (keyBytes pk)) (octets (sigBytes t b q π)) (octets π.1) hm =
    (verify s (M := Id) sha256 pk q m π).isSome ∧
  LMOTS.candidate (octets (onceBytes t b π)) (octets π.1) (vec pk.salt) (ix q) hm =
    some (vec (extract s (M := Id) sha256 pk.salt q π) t.sizes.1) ∧ (sigBytes t b q π).length = size s π
/-- All that the standard accepts is a key, a slot and a proof of the scheme. -/
def Exhausts : Prop := ∀ K S msg hm, LMS.verify LMOTS.Table1 LMS.Table2 K S msg hm = VALID →
  ∃ (O : LMOTS.ParameterSet) (P : LMS.ParameterSet) (t : Listed O P), ∀ b, ∃ pk, ∃ q : Fin (2 ^ P.h), ∃ π,
    K = octets (keyBytes pk) ∧ S = octets (sigBytes t b q π) ∧ msg = octets π.1
/-- The stock shape is that of LMOTS_SHA256_N32_W8, at each height of Table 2. -/
def Stock : Prop := ∀ P ∈ LMS.Table2, ∃ t : Listed LMOTS.LMOTS_SHA256_N32_W8 P, ∀ hh b, stock P.h hh b = t.shape b
end Vrf.Hash.Lms
