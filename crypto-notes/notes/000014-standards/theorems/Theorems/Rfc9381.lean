import Theorems.Rfc9380.Suites
import Theorems.Rfc9381.Edwards25519
import Theorems.Rfc9381.P256
import Theorems.Rfc9381.RSA

/-! The four ciphersuites of 5.5 as a whole, the tags of 5.4.1.2 and the values in Appendix B that lie inside the
mappings. -/
namespace Standards.Rfc9381
open Rfc9380 Rfc8032 Rfc7748

/-- What sections 2 and 5 say of a ciphersuite: `H` is in `G`, proving fails only if `H` is not found, and every proof
is accepted with the value of VRF_hash. -/
structure ECVRF.Correct (S : ECVRF) (G : Set S.Point) : Prop where
  encode : ∀ salt alpha, ∀ H ∈ S.ECVRF_encode_to_curve salt alpha, H ∈ G
  prove : ∀ SK alpha salt, ECVRF_prove S SK alpha salt = some none ↔
    S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.PK_string SK) salt) alpha = none
  verify : ∀ SK alpha salt validate pi, ECVRF_prove S SK alpha salt = some (some pi) → ∃ beta,
    ECVRF_hash S SK alpha salt = some (some beta) ∧ ECVRF_verify S (S.PK_string SK) alpha pi validate salt = some beta

private theorem correct {S : ECVRF} {E : Type} [AddCommGroup E] (M : S.Model E)
    (encode : ∀ salt alpha, ∀ H ∈ S.ECVRF_encode_to_curve salt alpha, H ∈ M.G) (x : ∀ SK, ¬S.q ∣ S.x SK)
    (length : ∀ P, (S.point_to_string P).length = S.ptLen ∨
      P = S.identity ∧ ∀ salt alpha, S.ECVRF_encode_to_curve salt alpha ≠ some P) : S.Correct M.G := by
  refine ⟨encode, fun SK alpha salt => ⟨fun e => ?_, fun e => by simp [ECVRF_prove, e]⟩,
    fun SK alpha salt _ _ => ECVRF_verify_prove M (encode _ _) fun _ => x SK⟩
  refine Option.eq_none_iff_forall_ne_some.2 fun H hH => ?_
  obtain ⟨H, rfl, h⟩ := M.mem_G.1 (encode _ _ _ hH)
  rcases hk : S.ECVRF_nonce_generation SK _ (S.short (M.val H)) with _ | k
  · simp [ECVRF_prove, hH, hk] at e
  obtain ⟨r, e', l, -⟩ := ECVRF_prove_eq M hH hk
  obtain rfl := Option.some.inj (e.symm.trans e')
  obtain ⟨z, n⟩ := (length _).resolve_left (mt l.2 nofun)
  have o := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h)
    (addOrderOf_dvd_of_nsmul_eq_zero (M.injective (z.trans M.val_zero.symm)))
  rw [(M.prime.coprime_iff_not_dvd.2 (x SK)).gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at o
  exact n _ _ (by rw [hH, o, nsmul_zero])

attribute [local irreducible] Ed25519.encode Ed25519.decode Ed25519.mul Ed25519.secretScalar Fips180.SHA512

private theorem range (x : Sec1.Interval Sp800186.P256.n) : ¬Sp800186.P256.n ∣ x.1 :=
  have := x.2; Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private theorem length (P : Point (.prime Sp800186.P256.p)) :
    (P256_SHA256.point_to_string P).length = P256_SHA256.ptLen ∨ P = none := by
  rw [P256_sizes.2.2.2.2.2]; split <;> simp [*]

theorem ECVRF_P256_SHA256_TAI.correct : ECVRF_P256_SHA256_TAI.Correct P256_SHA256.model.G :=
  have h salt alpha H (e : ECVRF_P256_SHA256_TAI.ECVRF_encode_to_curve salt alpha = some H) :=
    P256_SHA256.model.try_and_increment_mem_G (h := by decide) (fun _ _ => P256_SHA256.model.on_curve) e
  Rfc9381.correct P256_SHA256.model (fun _ _ _ e => (h _ _ _ e).1) range
    fun P => (length P).imp_right fun z => ⟨z, fun _ _ e => (h _ _ _ e).2 z⟩

theorem ECVRF_P256_SHA256_SSWU.correct : ECVRF_P256_SHA256_SSWU.Correct P256_SHA256.model.G := by
  refine Rfc9381.correct model (fun _ _ H e => ?_) range fun P => (length P).imp_right fun z => ⟨z, fun _ _ e => ?_⟩
  · have := (P256.lands _ (.tail _ (.head _)) _ _ _ e).1
    rw [curves_eq.1] at this
    exact model.mem_G.2 ⟨⟨H, this⟩, rfl, (model.card.trans (one_mul _)) ▸ card_nsmul_eq_zero'⟩
  · obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 e
    subst z
    have (E : Weierstrass P256.F) (P) : E.mul 1 (some P) ≠ none := by simp [Weierstrass.mul, iterate, Weierstrass.add]
    exact this _ _ (Option.some.inj e)

theorem ECVRF_EDWARDS25519_SHA512_TAI.correct : ECVRF_EDWARDS25519_SHA512_TAI.Correct EDWARDS25519_SHA512.model.G :=
  Rfc9381.correct (S := ECVRF_EDWARDS25519_SHA512_TAI) EDWARDS25519_SHA512.model
    (fun _ _ _ e => (EDWARDS25519_SHA512.model.try_and_increment_mem_G (h := by decide)
      (fun _ _ => EDWARDS25519_SHA512.model.on_curve) e).1)
    not_dvd_secretScalar fun P => .inl (EDWARDS25519_sizes.2.2.2.2.2.2 P)

theorem ECVRF_EDWARDS25519_SHA512_ELL2.correct :
    ECVRF_EDWARDS25519_SHA512_ELL2.Correct EDWARDS25519_SHA512.model.G := by
  refine Rfc9381.correct model (fun _ _ H e => ?_) not_dvd_secretScalar fun P => .inl (EDWARDS25519_sizes.2.2.2.2.2.2 P)
  have : edwards25519.E.OnCurve H ∧ edwards25519.E.mul _ H = _ := edwards25519.lands _ (.tail _ (.head _)) _ _ _ e
  rw [curves_eq.2.2.2.2.2.1] at this
  exact model.mem_G.2 ⟨⟨H, this.1⟩, rfl, Subtype.ext ((Edwards.Point.val_nsmul ..).trans this.2)⟩

/-- The encodings of 5.4.1.2 fail only on an input that is too long for the hash function. -/
theorem h2c_suite_isSome (salt alpha : Bytes) :
    ((ECVRF_P256_SHA256_SSWU.ECVRF_encode_to_curve salt alpha).isSome ↔ salt.length + alpha.length + 100 < 2 ^ 61) ∧
    ((ECVRF_EDWARDS25519_SHA512_ELL2.ECVRF_encode_to_curve salt alpha).isSome ↔
      salt.length + alpha.length + 172 < 2 ^ 125) := by
  have xmd {H : Hash} {tag} (h : 48 ≤ 255 * H.L ∧ tag.length ≤ 255) :
      (expand_message_xmd H (salt ++ alpha) tag 48).isSome ↔
        H.B + (salt.length + alpha.length) + tag.length + 4 < H.max := by
    rw [← List.length_append]
    exact ⟨fun e => by_contra fun n => by simp [xmd_eq_none fun a => n a.2.2.2] at e,
      fun e => by rw [xmd_eq ⟨h.1, by decide, h.2, e⟩]; rfl⟩
  have l : (DST ECVRF_P256_SHA256_SSWU.toOptions P256_XMD_SHA256_SSWU_NU.ID).length = 32 ∧
      (DST ECVRF_EDWARDS25519_SHA512_ELL2.toOptions edwards25519_XMD_SHA512_ELL2_NU.ID).length = 40 := by
    decide +kernel
  have a := xmd (H := Fips180.SHA256.bytes) ⟨by decide, l.1.trans_le (by decide)⟩
  have b := xmd (H := Fips180.SHA512.bytes) ⟨by decide, l.2.trans_le (by decide)⟩
  constructor
  · refine .trans ((congrArg (· = true) (isSome_encode P256_XMD_SHA256_SSWU_NU ..)).to_iff.trans a) ?_
    rw [l.1]; change 64 + _ + _ + _ < 2 ^ 61 ↔ _; omega
  · refine .trans ((congrArg (· = true) (isSome_encode edwards25519_XMD_SHA512_ELL2_NU ..)).to_iff.trans b) ?_
    rw [l.2]; change 128 + _ + _ + _ < 2 ^ 125 ↔ _; omega

/-- There is a proof for every input that SHA-512 can take. -/
theorem ELL2_prove_isSome (SK alpha salt) :
    (∃ pi, ECVRF_prove ECVRF_EDWARDS25519_SHA512_ELL2 SK alpha salt = some (some pi)) ↔ alpha.length + 204 < 2 ^ 125 := by
  have k : (ECVRF_EDWARDS25519_SHA512_ELL2.PK_string SK).length = 32 := EDWARDS25519_sizes.2.2.2.2.2.2 _
  have h := (h2c_suite_isSome (ECVRF_EDWARDS25519_SHA512_ELL2.PK_string SK) alpha).2
  rw [Option.isSome_iff_ne_none, k] at h
  have h := (ECVRF_EDWARDS25519_SHA512_ELL2.correct.prove SK alpha salt).not.trans h
  rcases e : ECVRF_prove ECVRF_EDWARDS25519_SHA512_ELL2 SK alpha salt with _ | _ | pi
  · obtain ⟨_, -, e⟩ := ECVRF_prove_eq_none.1 e; cases e
  all_goals simp [e] at h ⊢; omega

/-- Example 11 has a proof. -/
theorem P256_TAI_prove_isSome (salt) :
    ∃ pi, ECVRF_prove ECVRF_P256_SHA256_TAI Kernel.SK Kernel.alpha salt = some (some pi) := by
  obtain ⟨PK, H, k⟩ := Kernel.example_11
  obtain ⟨P, hP, H⟩ := Option.map_eq_some_iff.1 (PK ▸ H)
  rcases e : ECVRF_prove ECVRF_P256_SHA256_TAI Kernel.SK Kernel.alpha salt with _ | _ | pi
  · obtain ⟨_, hQ, e⟩ := ECVRF_prove_eq_none.1 e
    cases hP.symm.trans hQ
    simp only [H] at e
    rw [e] at k; cases k
  · cases hP.symm.trans ((ECVRF_P256_SHA256_TAI.correct.prove ..).1 e)
  · exact ⟨pi, rfl⟩

/-- Without validation there is a key under which all inputs have one output. -/
theorem ELL2_unvalidated : ∃ PK beta, ∀ alpha salt, alpha.length + 204 < 2 ^ 125 →
    ∃ pi, ECVRF_verify ECVRF_EDWARDS25519_SHA512_ELL2 PK alpha pi false salt = some beta := by
  let S := ECVRF_EDWARDS25519_SHA512_ELL2
  have l : (S.point_to_string S.identity).length = 32 := EDWARDS25519_sizes.2.2.2.2.2.2 _
  refine ⟨S.point_to_string S.identity, S.Hash (S.suite_string ++ [0x03] ++ S.point_to_string S.identity ++ [0x00])
    (by decide +kernel), fun alpha salt h => ?_⟩
  obtain ⟨H, e⟩ := Option.isSome_iff_exists.1
    ((h2c_suite_isSome (S.point_to_string S.identity) alpha).2.2 (by omega))
  obtain ⟨H, -, rfl⟩ := ECVRF_EDWARDS25519_SHA512_ELL2.correct.encode _ _ _ e
  obtain ⟨pi, _, e⟩ := ECVRF_verify_identity ECVRF_EDWARDS25519_SHA512_ELL2.model (salt := salt) l e
  exact ⟨pi, e⟩

/-- `0xMN` is `int_to_string(M*16+N, 1)`. -/
theorem int_to_string_one (b : Byte) :
    P256_SHA256.int_to_string b.toNat 1 = some #v[b] ∧ EDWARDS25519_SHA512.int_to_string b.toNat 1 = some #v[b] :=
  ⟨P256_SHA256.model.int_to_string.2 rfl, EDWARDS25519_SHA512.model.int_to_string.2 rfl⟩

/-- The names of the ciphersuites are single octets, and differ within each construction. -/
theorem suite_strings :
    [RSA_FDH_VRF_SHA256, RSA_FDH_VRF_SHA384, RSA_FDH_VRF_SHA512].map (·.suite_string) = [[1], [2], [3]] ∧
    [ECVRF_P256_SHA256_TAI, ECVRF_P256_SHA256_SSWU, ECVRF_EDWARDS25519_SHA512_TAI, ECVRF_EDWARDS25519_SHA512_ELL2].map
      (·.suite_string) = [[1], [2], [3], [4]] := ⟨rfl, rfl⟩

/-- Without the check for suitability, the nonce is that of the signature on `h_string` wherever it is suitable. -/
theorem nonce_generation_RFC6979_eq (S : Options) {x h_string h k} (R)
    (e : ECVRF_nonce_generation_RFC6979 S x h_string h = some k)
    (hk : Rfc6979.suitable R x (bitsOfBytesMsb (S.Hash h_string h.1)) k) :
    Rfc6979.k S.Hash R x h_string h = some k := by
  obtain ⟨n, e, -, hn⟩ := (Rfc6979.search_eq_some ..).1 e
  exact (Rfc6979.search_eq_some ..).2 ⟨n, e, hk, fun j hj a => hn j hj ⟨a.1, rfl⟩⟩

/-- The length of the tags is not zero, so no input of the hash function in RFC 9380 ends like those of this document. -/
theorem DST_eq : ascii "ECVRF_" = [0x45, 0x43, 0x56, 0x52, 0x46, 0x5F] ∧
    ∀ tag ∈ [DST ECVRF_P256_SHA256_SSWU.toOptions P256_XMD_SHA256_SSWU_NU.ID,
      DST ECVRF_EDWARDS25519_SHA512_ELL2.toOptions edwards25519_XMD_SHA512_ELL2_NU.ID],
    (0 < tag.length ∧ tag.length ≤ 255) ∧ ∀ M, ¬DST_prime tag <:+ M ++ [0] := by
  refine ⟨by decide +kernel, fun tag h => ?_⟩
  have : 0 < tag.length ∧ tag.length ≤ 255 := by revert tag; decide +kernel
  exact ⟨this, not_suffix_zero this⟩

/-- B.2: `u`, `x1` and whether `gx1` is a square, which decides the abscissa that the mapping gives. -/
theorem examples_SSWU : ∀ e ∈ ([
      (0xdf565615a2372e8b31b8771f7503bafc144e48b05688b97958cc27ce29a8d810,
       0xe7e39eb8a4c982426fcff629e55a3e13516cfeb62c02c369b1e750316f5e94eb, false),
      (0xd8b0107f7e7aa36390240d834852f8703a6dc407019d6196bda5861b8fc00181,
       0xccc747fa7318b9486ce4044adbbecaa084c27be6eda88eb7b7f3d688fd0968c7, true),
      (0xe43c98c2ae06d13839fedb0303e5ee815896beda39be83fb11325b97976efdce,
       0xbe9e195a50f175d3563aed8dc2d9f513a5536c1e9aee1757d86c08d32d582a86, false)] : List (ℕ × ℕ × Bool)),
    let u : P256.F := .ofNat _ e.1
    let x1 := -P256.B / P256.A * (1 + inv0 (P256.Z ^ 2 * u ^ 4 + P256.Z * u ^ 2))
    x1.val = e.2.1 ∧ is_square (g P256.A P256.B x1) = e.2.2 ∧
      (P256_XMD_SHA256_SSWU_NU.f u).map (·.1) = some (if e.2.2 then x1 else P256.Z * u ^ 2 * x1) := by
  decide +kernel

/-- B.4: `u` and `gx1`, whose octets are in little-endian order, and whether `gx1` is a square, which decides the ordinate
that the mapping gives. -/
theorem examples_ELL2 : ∀ e ∈ ([
      (0x30f037b9745a57a9a2b8a68da81f397c39d46dee9d047f86c427c53f8b29a55c,
       0x8cb66318fb2cea01672d6c27a5ab662ae33220961607f69276080a56477b4a08, true),
      (0x3092f033b16d4d5f74a3f7dc7091fe434b449065152b95476f121de899bb773d,
       0x25d7fe7f82456e7078e99fdb24ef2582b4608357cdba9c39a8d535a3fd98464d, false),
      (0xf6675dc6d17fc790d4b3f1c6acf689a13d8b5815f23880092a925af94cd6fa24,
       0xa63d48e3247c903e22fdfb88fd9295e396712a5fe576af335dbe16f99f0af26c, true)] :
      List (BitVec 256 × BitVec 256 × Bool)),
    let value (x : BitVec 256) : F25519 := .ofNat _ (natOfBytesLE (bytesBE (n := 32) x))
    let x1 := -curve25519.J * inv0 (1 + curve25519.Z * value e.1 ^ 2)
    let s := if e.2.2 then x1 else -x1 - curve25519.J
    x1 ^ 3 + curve25519.J * x1 ^ 2 + x1 = value e.2.1 ∧ is_square (value e.2.1) = e.2.2 ∧
      (edwards25519_XMD_SHA512_ELL2_NU.f (value e.1)).2 = (s - 1) / (s + 1) := by
  decide +kernel

end Standards.Rfc9381
