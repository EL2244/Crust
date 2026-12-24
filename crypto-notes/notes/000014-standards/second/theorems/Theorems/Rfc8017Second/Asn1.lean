import Standards.Rfc8017.Lemmas
import Theorems.Rfc8017Second.Der

/-!
The two texts agree on the ASN.1 syntax. The first admits only positive integers in keys, and `down` carries its
keys to the second. The second admits only the identifiers that the sets of algorithms allow, and `up` carries
them to the first, which tells them apart by functions.
-/
namespace Standards.Rfc8017Second
open Rfc8017 (AlgorithmIdentifier)
open Syntax (value)

def RSAPublicKey.down (P : Rfc8017.PublicKey) : RSAPublicKey := ⟨P.n, P.e⟩
def OtherPrimeInfo.down (T : Rfc8017.Triplet) : OtherPrimeInfo := ⟨T.r, T.d, T.t⟩
def RSAPrivateKey.down (K : Rfc8017.RSAPrivateKey) : RSAPrivateKey :=
  ⟨K.version, K.modulus, K.publicExponent, K.privateExponent, K.prime1, K.prime2, K.exponent1, K.exponent2,
    K.coefficient,
    if h : K.otherPrimeInfos = [] then none
    else some ⟨K.otherPrimeInfos.map .down, by rw [List.length_map]; exact List.length_pos_iff.2 h⟩,
    by unfold Rfc8017.RSAPrivateKey.version; split <;> simp [*]⟩

def HashIdentifier.up {set} (a : HashIdentifier set) : AlgorithmIdentifier :=
  ⟨a.algorithm.up, a.parameters.map fun _ => .null⟩
def MaskGenAlgorithm.up : MaskGenAlgorithm → AlgorithmIdentifier
  | mgf1 a => ⟨id_mgf1.up, some (X690.value a.up)⟩
def PSourceAlgorithm.up : PSourceAlgorithm → AlgorithmIdentifier
  | pSpecified L => ⟨id_pSpecified.up, some (.octetString L)⟩
def RSAES_OAEP_params.up (a : RSAES_OAEP_params) : Rfc8017.RSAES_OAEP_params :=
  ⟨a.hashAlgorithm.up, a.maskGenAlgorithm.up, a.pSourceAlgorithm.up⟩
def RSASSA_PSS_params.up (a : RSASSA_PSS_params) : Rfc8017.RSASSA_PSS_params :=
  ⟨a.hashAlgorithm.up, a.maskGenAlgorithm.up, a.saltLength, a.trailerField⟩
def DigestInfo.up (a : DigestInfo) : Rfc8017.DigestInfo := ⟨a.digestAlgorithm.up, a.digest⟩
def PKCS1Algorithm.up : PKCS1Algorithm → AlgorithmIdentifier
  | null algorithm _ => ⟨algorithm.up, some .null⟩
  | RSAES_OAEP a => ⟨id_RSAES_OAEP.up, some (X690.value a.up)⟩
  | pSource a => a.up
  | RSASSA_PSS a => ⟨id_RSASSA_PSS.up, some (X690.value a.up)⟩

namespace Agree
open Rfc8017Second (RSAPublicKey OtherPrimeInfo RSAPrivateKey)

/-! ## A.1 -/

theorem positive {i : Int} {x : Positive} : positive i = some x ↔ i = x := by
  have := x.2
  unfold Rfc8017Second.positive; split <;> simp [Subtype.ext_iff] <;> omega

theorem RSAPublicKey.value (P) : X690.value P = (value (RSAPublicKey.down P)).up := rfl

theorem RSAPublicKey.key {K : RSAPublicKey} {P : PublicKey} : K.key = some P ↔ K = .down P.up := by
  cases K; cases P
  simp [Rfc8017Second.RSAPublicKey.key, Option.bind_eq_some_iff, positive, RSAPublicKey.down, PublicKey.up, bind]

theorem RSAPublicKey.decode (X : Bytes) :
    X690.decode X = (Rfc8017Second.decode RSAPublicKey X >>= (·.key)).map (·.up) := by
  refine Option.ext fun P => ?_
  obtain ⟨P, rfl⟩ := PublicKey.onto P
  rw [Agree.decode (value _)]
  simp only [Option.map_eq_some_iff, bind, Option.bind_eq_some_iff, key]
  exact ⟨fun h => ⟨P, ⟨_, h, rfl⟩, rfl⟩, fun ⟨_, ⟨_, h, e⟩, e'⟩ => e' ▸ e ▸ h⟩

theorem OtherPrimeInfo.value (T) : X690.value T = (value (OtherPrimeInfo.down T)).up := rfl

namespace RSAPrivateKey
variable (K : Rfc8017.RSAPrivateKey)

theorem value : X690.value K = (value (RSAPrivateKey.down K)).up := by
  obtain ⟨_, _, _, _, _, _, _, _, _ | _⟩ := K
  · rfl
  · simp [X690.value, Syntax.value, RSAPrivateKey.down, Value.up, Function.comp_def, OtherPrimeInfo.down]

theorem decode (X : Bytes) : X690.decode X = some K ↔ Rfc8017Second.decode RSAPrivateKey X = some (.down K) :=
  Agree.decode (value K)

theorem infos : (RSAPrivateKey.down K).infos = K.otherPrimeInfos.map .down := by
  unfold RSAPrivateKey.down Rfc8017Second.RSAPrivateKey.infos; split <;> simp [*]

private theorem positive_coe (x : Positive) : Rfc8017Second.positive x.val = some x := positive.2 rfl

theorem publicKey : some K.publicKey = (RSAPrivateKey.down K).publicKey.map (·.up) := by
  simp [Rfc8017Second.RSAPrivateKey.publicKey, RSAPrivateKey.down, Rfc8017Second.RSAPublicKey.key, positive_coe]; rfl

theorem firstForm : some K.firstForm = (RSAPrivateKey.down K).firstForm.map (·.up) := by
  simp [Rfc8017Second.RSAPrivateKey.firstForm, RSAPrivateKey.down, positive_coe]; rfl

private theorem mapM_positive {l : List OtherPrimeInfo} {T : List Triplet} :
    l.mapM (fun I => do some (⟨← Rfc8017Second.positive I.prime, ← Rfc8017Second.positive I.exponent,
      ← Rfc8017Second.positive I.coefficient⟩ : Triplet)) = some T ↔ l = T.map (.down ·.up) := by
  induction l generalizing T with
  | nil => cases T <;> simp
  | cons I l ih =>
    cases I
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, positive, pure] at *
    cases T <;> simp [ih, OtherPrimeInfo.down, Triplet.up]
    grind

theorem secondForm : some (.second K.secondForm) = (RSAPrivateKey.down K).secondForm.map (·.up) := by
  rw [Rfc8017Second.RSAPrivateKey.secondForm, infos,
    (mapM_positive (T := K.otherPrimeInfos.map fun T => ⟨T.r, T.d, T.t⟩)).2 (by simp [Triplet.up])]
  simp [RSAPrivateKey.down, positive_coe, PrivateKey.up, Quintuple.up, Triplet.up, Function.comp_def]; rfl

/-- A key of the second text that gives the keys of Section 3 is one of the first. -/
theorem onto (L : RSAPrivateKey) (h : L.publicKey.isSome ∧ L.firstForm.isSome ∧ L.secondForm.isSome) :
    ∃ K, RSAPrivateKey.down K = L := by
  obtain ⟨v, n, e, d, p, q, dP, dQ, qInv, o, hv⟩ := L
  simp only [Rfc8017Second.RSAPrivateKey.publicKey, Rfc8017Second.RSAPublicKey.key, Rfc8017Second.RSAPrivateKey.firstForm, Rfc8017Second.RSAPrivateKey.secondForm,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := h
  simp only [bind, Option.bind_eq_some_iff, positive] at h1 h2
  obtain ⟨n, rfl, e, rfl, -⟩ := h1
  obtain ⟨-, -, d, rfl, -⟩ := h2
  simp only [bind, Option.bind_eq_some_iff, positive] at h3
  obtain ⟨p, rfl, q, rfl, dP, rfl, dQ, rfl, qInv, rfl, T, hT, -⟩ := h3
  replace hT := mapM_positive.1 hT
  refine ⟨⟨n, e, d, p, q, dP, dQ, qInv, T.map (·.up)⟩, ?_⟩
  obtain _ | ⟨l, hl⟩ := o <;> cases T <;>
    simp_all [RSAPrivateKey.down, Rfc8017Second.RSAPrivateKey.infos, Rfc8017.RSAPrivateKey.version, Function.comp_def]
  simp [hT] at hl

private theorem isMod (y d r : Positive) (h : 3 ≤ r.val) :
    y.val = d.val % (r.val - 1) ↔ RSAPrivateKey.IsMod y.val d.val (r.val - 1) := by
  rw [← cast_pred, ← Int.natCast_inj, Int.natCast_emod]
  have : 0 < ((r.val - 1 : Nat) : Int) := by omega
  refine ⟨fun e => ⟨by omega, e ▸ Int.emod_lt_of_pos _ this, e ▸ Int.dvd_emod_sub_self⟩, fun ⟨a, b, c⟩ => ?_⟩
  rw [← Int.emod_eq_of_lt a b, Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd c)]

private theorem isInverse (y r : Positive) (x : Nat) :
    y.val < r.val ∧ Rfc8017.Congruent (x * y.val) 1 r.val ↔ RSAPrivateKey.IsInverse y.val x r.val := by
  simp [RSAPrivateKey.IsInverse, Congruent]

private theorem cast_prod (l : List Rfc8017.Triplet) :
    ((l.map OtherPrimeInfo.down).map (·.prime)).prod = (((l.map (·.r)).map (·.val)).prod : Nat) := by
  induction l <;> simp_all [OtherPrimeInfo.down]

/-- The first text asks in one definition that the keys be valid and that the other fields follow from them. -/
theorem Consistent : K.Valid ↔
    let r := K.secondForm.factors.map (·.val)
    K.publicKey.Valid r ∧ K.firstForm.Valid K.publicKey r ∧ (RSAPrivateKey.down K).Consistent := by
  refine and_congr_right fun ⟨⟨_, _, h, _⟩, _⟩ => and_congr_right' ?_
  replace h (x : Positive) (hx : x ∈ K.secondForm.factors) : 3 ≤ x.val :=
    ((IsOddPrime _).1 (h _ (List.mem_map_of_mem hx))).1
  unfold Rfc8017Second.RSAPrivateKey.Consistent
  generalize_proofs; generalize e : (RSAPrivateKey.down K).infos = l at *
  obtain rfl := (infos K).symm.trans e
  refine and_congr (isMod _ _ _ (h _ (by simp))) (and_congr (isMod _ _ _ (h _ (by simp))) ?_)
  rw [← and_assoc]
  refine and_congr (isInverse ..) ?_
  have step (j : Nat) (hj : j < K.otherPrimeInfos.length) (hi : 3 ≤ j + 3 ∧ j + 3 ≤ K.secondForm.u) :
      (K.secondForm.d (j + 3) hi).val = K.privateExponent.val % ((K.secondForm.r (j + 3)).val - 1) ∧
        (K.secondForm.t (j + 3) hi).val < K.secondForm.r (j + 3) ∧
        Rfc8017.Congruent (K.secondForm.R (j + 3) hi * K.secondForm.t (j + 3) hi) 1 (K.secondForm.r (j + 3)) ↔
      let I := OtherPrimeInfo.down K.otherPrimeInfos[j]
      RSAPrivateKey.IsMod I.exponent K.privateExponent.val (I.prime - 1) ∧ RSAPrivateKey.IsInverse I.coefficient
        (K.prime1.val * K.prime2.val * (((K.otherPrimeInfos.map OtherPrimeInfo.down).take j).map (·.prime)).prod)
        I.prime := by
    rw [isMod _ _ (K.secondForm.r (j + 3)) (h _ (List.getElem_mem _)), isInverse, ← List.map_take, cast_prod]
    simp [Rfc8017.SecondForm.d, Rfc8017.SecondForm.r, Rfc8017.SecondForm.t, Rfc8017.SecondForm.R,
      Rfc8017.RSAPrivateKey.secondForm, OtherPrimeInfo.down, Int.mul_assoc, List.map_take]
  refine ⟨fun H j => ?_, fun H ⟨i, hi⟩ _ => ?_⟩
  · have hj : j.val < K.otherPrimeInfos.length := by simpa using j.isLt
    simpa [RSAPrivateKey.down] using
      (step j hj _).1 (H ⟨j + 3, by omega, Nat.add_le_add_right hj 2⟩ (mem_between _))
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    have hj : j < K.otherPrimeInfos.length := Nat.le_of_add_le_add_right (b := 2) hi.2
    exact (step j hj hi).2 (by simpa [RSAPrivateKey.down] using H ⟨j, by simpa⟩)

end RSAPrivateKey

/-! ## A.2, B.1 -/

theorem identifiers :
    [Rfc8017.pkcs_1, Rfc8017.rsaEncryption, Rfc8017.id_RSAES_OAEP, Rfc8017.id_pSpecified, Rfc8017.id_RSASSA_PSS,
      Rfc8017.id_mgf1, Rfc8017.md2WithRSAEncryption, Rfc8017.md5WithRSAEncryption, Rfc8017.sha1WithRSAEncryption,
      Rfc8017.sha224WithRSAEncryption, Rfc8017.sha256WithRSAEncryption, Rfc8017.sha384WithRSAEncryption,
      Rfc8017.sha512WithRSAEncryption, Rfc8017.sha512_224WithRSAEncryption, Rfc8017.sha512_256WithRSAEncryption,
      Rfc8017.id_md2, Rfc8017.id_md5, Rfc8017.id_sha1, Rfc8017.id_sha224, Rfc8017.id_sha256, Rfc8017.id_sha384,
      Rfc8017.id_sha512, Rfc8017.id_sha512_224, Rfc8017.id_sha512_256] =
    [pkcs_1, rsaEncryption, id_RSAES_OAEP, id_pSpecified, id_RSASSA_PSS, id_mgf1, md2WithRSAEncryption,
      md5WithRSAEncryption, sha1WithRSAEncryption, sha224WithRSAEncryption, sha256WithRSAEncryption,
      sha384WithRSAEncryption, sha512WithRSAEncryption, sha512_224WithRSAEncryption, sha512_256WithRSAEncryption,
      id_md2, id_md5, id_sha1, id_sha224, id_sha256, id_sha384, id_sha512, id_sha512_224, id_sha512_256].map
      (·.up) := rfl

theorem OAEP_PSSDigestAlgorithms :
    Rfc8017.OAEP_PSSDigestAlgorithms.map (·.1) = OAEP_PSSDigestAlgorithms.map (·.up) := rfl
theorem PKCS1_v1_5DigestAlgorithms :
    Rfc8017.PKCS1_v1_5DigestAlgorithms.map (·.1) = PKCS1_v1_5DigestAlgorithms.map (·.up) := rfl
theorem signatureAlgorithms :
    Rfc8017.PKCS1_v1_5DigestAlgorithms = signatureAlgorithms.map fun (a, b) => (a.up, b.up) := rfl

theorem defaults : Rfc8017.sha1 = sha1.up ∧ Rfc8017.mgf1SHA1 = mgf1SHA1.up ∧
    Rfc8017.emptyString = emptyString ∧ Rfc8017.pSpecifiedEmpty = pSpecifiedEmpty.up ∧
    Rfc8017.trailerFieldBC = trailerFieldBC ∧ {} = RSAES_OAEP_params.up {} ∧ {} = RSASSA_PSS_params.up {} ∧
    Rfc8017.rSAES_OAEP_Default_Identifier = rSAES_OAEP_Default_Identifier.up ∧
    Rfc8017.rSASSA_PSS_Default_Identifier = rSASSA_PSS_Default_Identifier.up ∧
    Rfc8017.rsaEncryption.identifier = (PKCS1Algorithm.null rsaEncryption).up :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem HashIdentifier.value {set} (a : HashIdentifier set) : X690.value a.up = (value a).up := by
  obtain ⟨_, _ | _, _⟩ := a <;> rfl

theorem MaskGenAlgorithm.value : (a : MaskGenAlgorithm) → X690.value a.up = (value a).up
  | .mgf1 a => congrArg (fun v => X690.Value.sequence [.oid id_mgf1.up, v]) (HashIdentifier.value a)

theorem PSourceAlgorithm.value : (a : PSourceAlgorithm) → X690.value a.up = (value a).up
  | .pSpecified _ => rfl

theorem RSAES_OAEP_params.value (a : RSAES_OAEP_params) : X690.value a.up = (value a).up := by
  show _ = X690.Value.sequence (Value.upAll (_ ++ _ ++ _))
  simp only [upAll, List.map_append, ← component, ← HashIdentifier.value, ← MaskGenAlgorithm.value,
    ← PSourceAlgorithm.value]; rfl

theorem RSASSA_PSS_params.value (a : RSASSA_PSS_params) : X690.value a.up = (value a).up := by
  show _ = X690.Value.sequence (Value.upAll (_ ++ _ ++ _ ++ _))
  simp only [upAll, List.map_append, ← component, ← HashIdentifier.value, ← MaskGenAlgorithm.value]; rfl

theorem DigestInfo.value (a : DigestInfo) : X690.value a.up = (value a).up :=
  congrArg (fun v => X690.Value.sequence [v, .octetString a.digest]) (HashIdentifier.value a.digestAlgorithm)

theorem PKCS1Algorithm.value : (a : PKCS1Algorithm) → X690.value a.up = (value a).up
  | .null .. => rfl
  | .RSAES_OAEP a => congrArg (fun v => X690.Value.sequence [.oid id_RSAES_OAEP.up, v]) (RSAES_OAEP_params.value a)
  | .pSource a => PSourceAlgorithm.value a
  | .RSASSA_PSS a => congrArg (fun v => X690.Value.sequence [.oid id_RSASSA_PSS.up, v]) (RSASSA_PSS_params.value a)

/-- Each function of the first text gives what the second gives on its identifiers, and refuses all others. -/
theorem HashAlgorithm {a : AlgorithmIdentifier} {H : Hash} : Rfc8017.HashAlgorithm a = some H ↔
    ∃ b : HashAlgorithm, b.up = a ∧ hashFunction b.algorithm = some H := by
  have key : ∀ o ∈ Rfc8017Second.OAEP_PSSDigestAlgorithms, o ∉ [id_md2, id_md5] ∧
      Rfc8017.OAEP_PSSDigestAlgorithms.lookup o.up = hashFunction o := by
    simp only [Rfc8017Second.OAEP_PSSDigestAlgorithms, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> exact ⟨by decide, rfl⟩
  obtain ⟨id, p⟩ := a
  refine ⟨fun h => ?_, ?_⟩
  · unfold Rfc8017.HashAlgorithm at h
    split at h
    case isFalse => cases h
    have : id ∈ Rfc8017.OAEP_PSSDigestAlgorithms.map (·.1) := by
      obtain ⟨l, l', e, -⟩ := List.lookup_eq_some_iff.1 h
      simp [e]
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (OAEP_PSSDigestAlgorithms ▸ this)
    obtain rfl | rfl : p = none ∨ p = some .null := by assumption
    · exact ⟨⟨o, none, ho, fun m => absurd m (key o ho).1⟩, rfl, (key o ho).2 ▸ h⟩
    · exact ⟨⟨o, some (), ho, fun _ => rfl⟩, rfl, (key o ho).2 ▸ h⟩
  · rintro ⟨⟨o, p, ho⟩, ⟨⟩, h⟩
    rw [Rfc8017.HashAlgorithm, if_yes (by cases p <;> simp), (key o ho.1).2, h]

theorem hashFunction_isSome (a : Rfc8017Second.HashAlgorithm) : (hashFunction a.algorithm).isSome :=
  (by decide : ∀ o ∈ Rfc8017Second.OAEP_PSSDigestAlgorithms, (hashFunction o).isSome) _ a.h.1

theorem DigestAlgorithm {a : AlgorithmIdentifier} :
    Rfc8017.DigestAlgorithm a ↔ ∃ b : DigestAlgorithm, b.up = a := by
  obtain ⟨id, p⟩ := a
  have md (o : OID) : o.up ∈ [Rfc8017.id_md2, Rfc8017.id_md5] ↔ o ∈ [id_md2, id_md5] := by
    simp [show Rfc8017.id_md2 = id_md2.up from rfl, show Rfc8017.id_md5 = id_md5.up from rfl]
  rw [Rfc8017.DigestAlgorithm, PKCS1_v1_5DigestAlgorithms, decide_eq_true_iff]
  refine ⟨fun ⟨h, hp⟩ => ?_, ?_⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
    obtain rfl | ⟨rfl, hp⟩ := hp
    · exact ⟨⟨o, some (), ho, fun _ => rfl⟩, rfl⟩
    · exact ⟨⟨o, none, ho, fun m => absurd ((md o).2 m) hp⟩, rfl⟩
  · rintro ⟨⟨o, _ | _, ho⟩, ⟨⟩⟩
    · exact ⟨List.mem_map_of_mem ho.1, .inr ⟨rfl, fun m => nomatch ho.2 ((md o).1 m)⟩⟩
    · exact ⟨List.mem_map_of_mem ho.1, .inl rfl⟩

theorem MaskGenAlgorithm {a : AlgorithmIdentifier} {F} : Rfc8017.MaskGenAlgorithm a = some F ↔
    ∃ b : MaskGenAlgorithm, b.up = a ∧ b.function = some F := by
  obtain ⟨id, p⟩ := a
  refine ⟨fun h => ?_, ?_⟩
  · unfold Rfc8017.MaskGenAlgorithm at h
    split at h
    · cases h
    simp only [bind, Option.bind_eq_some_iff, HashAlgorithm] at h
    obtain ⟨v, rfl, _, hv, H, ⟨b, rfl, hb⟩, ⟨⟩⟩ := h
    obtain rfl : id = Rfc8017.id_mgf1 := by simp_all
    exact ⟨.mgf1 b, X690.ofValue_eq_some.1 hv ▸ rfl, by simp [MaskGenAlgorithm.function, hb, MGF1]⟩
  · rintro ⟨⟨b⟩, ⟨⟩, h⟩
    obtain ⟨H, hH, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Rfc8017.MaskGenAlgorithm, if_no (fun h => h rfl)]
    simp [HashAlgorithm.2 ⟨b, rfl, hH⟩, MGF1]

theorem PSourceAlgorithm {a : AlgorithmIdentifier} {L} :
    Rfc8017.PSourceAlgorithm a = some L ↔ (PSourceAlgorithm.pSpecified L).up = a := by
  obtain ⟨id, p⟩ := a
  unfold Rfc8017.PSourceAlgorithm
  simp only [PSourceAlgorithm.up, show id_pSpecified.up = Rfc8017.id_pSpecified from rfl]
  split
  · simp_all [eq_comm]
  · split <;> simp_all [eq_comm]

theorem RSAES_OAEP_params.options {a : Rfc8017.RSAES_OAEP_params} {x} :
    a.options = some x ↔ ∃ b : RSAES_OAEP_params, b.up = a ∧ b.options = some x := by
  obtain ⟨a, b, c⟩ := a
  simp only [Rfc8017.RSAES_OAEP_params.options, bind, Option.bind_eq_some_iff, HashAlgorithm, MaskGenAlgorithm,
    PSourceAlgorithm]
  constructor
  · rintro ⟨H, ⟨a, rfl, ha⟩, F, ⟨b, rfl, hb⟩, L, rfl, ⟨⟩⟩
    exact ⟨⟨a, b, .pSpecified L⟩, rfl, by simp [Rfc8017Second.RSAES_OAEP_params.options, ha, hb]⟩
  · rintro ⟨⟨a, b, ⟨L⟩⟩, ⟨⟩, h⟩
    simp only [Rfc8017Second.RSAES_OAEP_params.options, bind, Option.bind_eq_some_iff] at h
    obtain ⟨H, ha, F, hb, ⟨⟩⟩ := h
    exact ⟨H, ⟨a, rfl, ha⟩, F, ⟨b, rfl, hb⟩, L, rfl, rfl⟩

theorem RSASSA_PSS_params.options {a : Rfc8017.RSASSA_PSS_params} {x} :
    a.options = some x ↔ ∃ b : RSASSA_PSS_params, b.up = a ∧ b.options = some x := by
  obtain ⟨a, b, c, d⟩ := a
  constructor
  · intro h
    obtain c | c := c
    case negSucc => cases h
    by_cases hd : d = 1
    case neg => simp [Rfc8017.RSASSA_PSS_params.options, hd] at h
    simp only [Rfc8017.RSASSA_PSS_params.options, hd, bind, Option.bind_eq_some_iff, HashAlgorithm, MaskGenAlgorithm,
      ne_eq, not_true, ite_false] at h
    obtain ⟨H, ⟨a, rfl, ha⟩, F, ⟨b, rfl, hb⟩, ⟨⟩⟩ := h
    exact ⟨⟨a, b, .ofNat c, d, hd⟩, rfl, by simp only [Rfc8017Second.RSASSA_PSS_params.options, ha, hb]; rfl⟩
  · rintro ⟨⟨a, b, c | c, _, rfl⟩, ⟨⟩, h⟩
    case negSucc => cases h
    simp only [Rfc8017Second.RSASSA_PSS_params.options, bind, Option.bind_eq_some_iff] at h
    obtain ⟨H, ha, F, hb, ⟨⟩⟩ := h
    simp only [Rfc8017.RSASSA_PSS_params.options, HashAlgorithm.2 ⟨a, rfl, ha⟩, MaskGenAlgorithm.2 ⟨b, rfl, hb⟩]; rfl

/-- The second text admits a negative length of the salt as a value of the type, which gives no options. -/
theorem PKCS1Algorithm {a : AlgorithmIdentifier} : Rfc8017.PKCS1Algorithms a ↔
    ∃ b : PKCS1Algorithm, b.up = a ∧ ∀ p, b = .RSASSA_PSS p → 0 ≤ p.saltLength := by
  have mem (o : OID) : o.up ∈ Rfc8017.rsaEncryption :: Rfc8017.PKCS1_v1_5DigestAlgorithms.map (·.2) ↔
      o ∈ rsaEncryption :: Rfc8017Second.signatureAlgorithms.map (·.2) := by
    show _ ∈ (rsaEncryption :: Rfc8017Second.signatureAlgorithms.map (·.2)).map (·.up) ↔ _
    simp only [List.mem_map, OID.up_inj, exists_eq_right]
  obtain ⟨id, p⟩ := a
  refine ⟨fun h => ?_, ?_⟩
  · unfold Rfc8017.PKCS1Algorithms at h
    simp only [bind] at h
    repeat' split at h
    · rename_i hid
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1
        (show id ∈ (rsaEncryption :: Rfc8017Second.signatureAlgorithms.map (·.2)).map (·.up) from hid)
      obtain rfl := of_decide_eq_true h
      exact ⟨.null o ho, rfl, nofun⟩
    · subst id
      simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff, RSAES_OAEP_params.options] at h
      obtain ⟨_, _, ⟨v, rfl, hv⟩, b, rfl, -⟩ := h
      exact ⟨.RSAES_OAEP b, X690.ofValue_eq_some.1 hv ▸ rfl, nofun⟩
    · subst id
      simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff, RSASSA_PSS_params.options] at h
      obtain ⟨_, _, ⟨v, rfl, hv⟩, ⟨a, b, c | c, d⟩, rfl, h⟩ := h
      · exact ⟨.RSASSA_PSS ⟨a, b, .ofNat c, d⟩, X690.ofValue_eq_some.1 hv ▸ rfl, by rintro _ ⟨⟩; exact Int.natCast_nonneg c⟩
      · cases h
    · obtain ⟨L, h⟩ := Option.isSome_iff_exists.1 h
      exact ⟨.pSource _, PSourceAlgorithm.1 h, nofun⟩
  · have mask : (b : Rfc8017Second.MaskGenAlgorithm) → ∃ F, b.function = some F
      | .mgf1 b => Option.isSome_iff_exists.1 (Option.isSome_map.trans (hashFunction_isSome b))
    rintro ⟨⟨o, ho⟩ | ⟨a, b, ⟨L⟩⟩ | ⟨⟨L⟩⟩ | ⟨a, b, c, d⟩, ⟨⟩, h⟩
    · exact (if_yes ((mem o).2 ho) _ _).trans (decide_eq_true rfl)
    · obtain ⟨H, ha⟩ := Option.isSome_iff_exists.1 (hashFunction_isSome a)
      obtain ⟨F, hb⟩ := mask b
      rw [Rfc8017.PKCS1Algorithms, if_no (by dsimp only; decide), if_yes (by rfl), Option.bind_some, X690.ofValue_value]
      exact Option.isSome_iff_exists.2 ⟨(H, F, L), RSAES_OAEP_params.options.2
        ⟨_, rfl, by simp [Rfc8017Second.RSAES_OAEP_params.options, ha, hb]⟩⟩
    · rfl
    · obtain ⟨H, ha⟩ := Option.isSome_iff_exists.1 (hashFunction_isSome a)
      obtain ⟨F, hb⟩ := mask b
      obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (h _ rfl)
      rw [Rfc8017.PKCS1Algorithms, if_no (by dsimp only; decide), if_no (by dsimp only; decide), if_yes (by rfl),
        Option.bind_some, X690.ofValue_value]
      exact Option.isSome_iff_exists.2 ⟨(H, F, c), RSASSA_PSS_params.options.2
        ⟨⟨a, b, c, d⟩, rfl, by simp only [Rfc8017Second.RSASSA_PSS_params.options, ha, hb]; rfl⟩⟩

/-- The two texts decode the same strings to the same identifiers, parameters and digests. -/
theorem identifiers_decode (X : Bytes) :
    (∀ {set} (b : HashIdentifier set), X690.decode X = some b.up ↔ Rfc8017Second.decode _ X = some b) ∧
    (∀ b : Rfc8017Second.MaskGenAlgorithm, X690.decode X = some b.up ↔ Rfc8017Second.decode _ X = some b) ∧
    (∀ b : Rfc8017Second.PSourceAlgorithm, X690.decode X = some b.up ↔ Rfc8017Second.decode _ X = some b) ∧
    (∀ b : RSAES_OAEP_params, X690.decode X = some b.up ↔ Rfc8017Second.decode _ X = some b) ∧
    (∀ b : RSASSA_PSS_params, X690.decode X = some b.up ↔ Rfc8017Second.decode _ X = some b) ∧
    (∀ b : DigestInfo, X690.decode X = some b.up ↔ Rfc8017Second.decode _ X = some b) ∧
    (∀ b : Rfc8017Second.PKCS1Algorithm, X690.decode X = some b.up ↔ Rfc8017Second.decode _ X = some b) :=
  ⟨fun _ => decode (HashIdentifier.value _), fun _ => decode (MaskGenAlgorithm.value _),
    fun _ => decode (PSourceAlgorithm.value _), fun _ => decode (RSAES_OAEP_params.value _),
    fun _ => decode (RSASSA_PSS_params.value _), fun _ => decode (DigestInfo.value _),
    fun _ => decode (PKCS1Algorithm.value _)⟩

/-! ## 8.2, 9.2 -/

theorem EMSA_PKCS1_v1_5_ENCODE (Hash) (id : {id // id ∈ Rfc8017Second.PKCS1_v1_5DigestAlgorithms}) (M emLen) :
    Rfc8017.EMSA_PKCS1_v1_5_ENCODE Hash id.val.up M emLen = EMSA_PKCS1_v1_5_ENCODE Hash id M emLen := by
  unfold Rfc8017.EMSA_PKCS1_v1_5_ENCODE Rfc8017Second.EMSA_PKCS1_v1_5_ENCODE
  simp only [Nat.not_lt]
  refine dite_congr rfl (fun _ => rfl) fun hM => ?_
  rw [← DER (DigestInfo.value _)]
  refine bind_congr fun T => dite_congr rfl (fun _ => rfl) fun _ => congrArg some (octets_eq _ ?_)
  simp only [Vector.toList_cast, Vector.toList_append, Vector.toList_replicate, toList_first, List.take_length]; rfl

theorem RSASSA_PKCS1_V1_5_SIGN (Hash id) (K : PrivateKey) (M) :
    (Rfc8017.RSASSA_PKCS1_V1_5_SIGN Hash id.val.up K.up M).map (·.toList) =
      (RSASSA_PKCS1_V1_5_SIGN Hash id K M).map (·.toList) := by
  unfold Rfc8017.RSASSA_PKCS1_V1_5_SIGN Rfc8017Second.RSASSA_PKCS1_V1_5_SIGN
  rw [n, octetLength (n_ne_zero K)]
  simp only [RSASP1, EMSA_PKCS1_v1_5_ENCODE]
  rfl

theorem RSASSA_PKCS1_V1_5_VERIFY (Hash id) (P : PublicKey) (M S) :
    Rfc8017.RSASSA_PKCS1_V1_5_VERIFY Hash id.val.up P.up M S = RSASSA_PKCS1_V1_5_VERIFY Hash id P M S := by
  unfold Rfc8017.RSASSA_PKCS1_V1_5_VERIFY Rfc8017Second.RSASSA_PKCS1_V1_5_VERIFY
  rw [← octetLength (NeZero.ne P.n.val)]
  simp only [RSAVP1, EMSA_PKCS1_v1_5_ENCODE, I2OSP, OS2IP]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  obtain _ | m := Rfc8017Second.RSAVP1 P _
  · rfl
  dsimp only [PublicKey.up]
  cases Rfc8017Second.I2OSP m _ <;> rfl

end Agree
end Standards.Rfc8017Second
