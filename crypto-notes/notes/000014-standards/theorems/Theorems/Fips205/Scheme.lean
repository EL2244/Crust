import Standards.Fips205.Requirements
import Standards.X690.Lemmas
import Theorems.Fips198
import Theorems.Fips205.Addresses

/-! FIPS 205: keys, the external functions and the instantiations. -/
namespace Standards.Fips205

/-- `M′`, for the domain separator `s` and the content `X`. -/
def message (s : Byte) (ctx X : Bytes) : Bytes := s :: .ofNat 8 ctx.length :: ctx ++ X

private theorem bytes (s : ℕ) (ctx X : Bytes) :
    (toByte s 1 ++ toByte ctx.length 1 ++ ctx ++ X : Bytes) = message (.ofNat 8 s) ctx X := by
  have (x : ℕ) : (toByte x 1).toList = [.ofNat 8 x] := List.ext_getElem (by simp) (by simp [getElem_toByte])
  simp [this, message]

section
variable [ParameterSet]

/-- Figure 12: in a tree of height 3, the authentication path of `K₂` is `K₃`, `n₁,₀` and `n₂,₁`. -/
theorem figure12 (e : h' = 3) (M SK PK A) :
    (xmss_sign M SK ⟨2, by simp [e]⟩ PK A).getXMSSAUTH.toList = (xmss_node SK 3 0 PK A (by simp [e])).toList ++
      (xmss_node SK 0 1 PK A (by simp [e])).toList ++ (xmss_node SK 1 2 PK A (by simp [e])).toList := by
  obtain ⟨l, t, Y, x, y, z, rfl⟩ := exists_address A
  have path (k) (e : k = 3) (f : ℕ → 𝔹 n) : (Vector.ofFn fun j : Fin k => f j).flatten.toList =
      (f 0).toList ++ (f 1).toList ++ (f 2).toList := by
    subst e; rw [show (Vector.ofFn fun j : Fin 3 => f j) = #v[f 0, f 1, f 2] from rfl]; simp [Vector.flatten]; rfl
  rw [xmss_sign_eq, (XMSSSignature.get_append ..).2, path _ e fun j => xmssNode SK PK l t (2 / 2 ^ j ^^^ 1) j]
  simp only [xmss_node_eq]; rfl

/-! ## Keys -/

theorem PublicKeyCheck_eq_some (pk : Bytes) (PK : PublicKey) : PublicKeyCheck pk = some PK ↔ pk = PK.bytes := by
  unfold PublicKeyCheck PublicKey.bytes
  constructor
  · intro e
    split at e
    · obtain rfl := Option.some.inj e
      exact List.ext_getElem (by simpa) fun i _ _ => by simp [Vector.getElem_append]; grind
    · cases e
  · rintro rfl
    obtain ⟨_, _⟩ := PK
    rw [dif_yes (by simp)]
    dsimp only
    congr <;> ext1 i hi <;> simp [hi]

theorem PrivateKeyCheck_eq_some (sk : Bytes) (SK : PrivateKey) : PrivateKeyCheck sk = some SK ↔
    sk = SK.bytes ∧ SK = (slh_keygen_internal SK.seed SK.prf SK.PK.seed).1 := by
  have gen (SK : PrivateKey) : (slh_keygen_internal SK.seed SK.prf SK.PK.seed).2.root = SK.PK.root ↔
      SK = (slh_keygen_internal SK.seed SK.prf SK.PK.seed).1 :=
    ⟨fun e => by obtain ⟨_, _, _, _⟩ := SK; dsimp only at e; subst e; rfl, fun e => (congrArg (·.PK.root) e).symm⟩
  unfold PrivateKeyCheck PrivateKey.bytes
  constructor
  · intro e
    split at e
    · obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
      obtain rfl := Option.some.inj e
      exact ⟨List.ext_getElem (by simpa) fun i _ _ => by
        simp [Vector.getElem_append, -Vector.append_assoc]; grind, (gen _).1 c⟩
    · cases e
  · rintro ⟨rfl, c⟩
    have parts (e₁ e₂ e₃ e₄) (e : _ = 4 * n) :
        let sk := first (4 * n) ((SK.seed ++ SK.prf ++ SK.PK.seed ++ SK.PK.root).cast e).toList
        (⟨slice sk 0 n e₁, slice sk n (2 * n) e₂, slice sk (2 * n) (3 * n) e₃, slice sk (3 * n) (4 * n) e₄⟩ :
          PrivateKey) = SK := by
      obtain ⟨_, _, _, _⟩ := SK
      dsimp only
      congr <;> ext1 i hi <;> simp [Vector.getElem_append, -Vector.append_assoc] <;> grind
    rw [dif_yes (by simp)]
    extract_lets sk SK'
    rw [show SK' = SK from parts .., if_yes ((gen SK).2 c)]

/-- The private key holds a copy of the public key. -/
theorem keygen_copy (x y z : 𝔹 n) : (slh_keygen_internal x y z).1.PK = (slh_keygen_internal x y z).2 := rfl

theorem slh_keygen_eq (x y z : RBG n) :
    slh_keygen x y z = (do slh_keygen_internal (← x) (← y) (← z)) := by
  cases x <;> cases y <;> cases z <;> rfl

/-! ## Signatures -/

/-- The deterministic variant is the hedged one with `PK.seed` as its randomness. -/
theorem deterministic_eq (M SK pre) : slh_sign_internal M SK none pre = slh_sign_internal M SK (some SK.PK.seed) pre :=
  rfl

theorem slh_verify_internal_length {M SIG PK pre} (e : slh_verify_internal M SIG PK pre = true) :
    SIG.length = (1 + k * (1 + a) + h + d * len) * n := by
  by_contra c; simp [slh_verify_internal, c] at e

/-- The randomness that a variant passes to Algorithm 19, or `none` if the generator has failed. -/
def Variant.addrnd : Variant n → Option (Option (𝔹 n))
  | .hedged r => r.map some
  | .deterministic => some none

variable {M ctx SIG : Bytes} {v : Variant n} {PH : PreHash} {SK : PrivateKey} {PK : PublicKey}

theorem slh_sign_eq {pre} : slh_sign M ctx SK v pre = if ctx.length ≤ 255 then
    v.addrnd.map (slh_sign_internal (message 0 ctx M) SK · (by grind [message])) else none := by
  rcases v with (_ | _) | _ <;> by_cases c : 255 < ctx.length <;>
    simp [slh_sign, c, Variant.addrnd, -List.append_assoc, bytes, Nat.not_lt.1]

theorem hash_slh_sign_eq {takes pre} : hash_slh_sign M ctx PH SK v takes pre = if ctx.length ≤ 255 then
    v.addrnd.map (slh_sign_internal (message 1 ctx ((PH.switch M takes).1 ++ (PH.switch M takes).2)) SK ·
      (by grind [message])) else none := by
  rcases v with (_ | _) | _ <;> by_cases c : 255 < ctx.length <;>
    simp [hash_slh_sign, c, Variant.addrnd, ← bytes, Nat.not_lt.1]

theorem slh_verify_eq {pre} : slh_verify M SIG ctx PK pre =
    (ctx.length ≤ 255 && slh_verify_internal (message 0 ctx M) SIG PK (by grind [message])) := by
  by_cases c : 255 < ctx.length <;> simp [slh_verify, c, -List.append_assoc, bytes, Nat.not_lt.1]

theorem hash_slh_verify_eq {takes pre} : hash_slh_verify M SIG ctx PH PK takes pre = (ctx.length ≤ 255 &&
    slh_verify_internal (message 1 ctx ((PH.switch M takes).1 ++ (PH.switch M takes).2)) SIG PK
      (by grind [message])) := by
  by_cases c : 255 < ctx.length <;> simp [hash_slh_verify, c, ← bytes, Nat.not_lt.1]

private theorem verifies {x y z} (hk : slh_keygen x y z = some (SK, PK)) (M r pre) :
    slh_verify_internal M (slh_sign_internal M SK r pre) PK pre = true := by
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;> cases hk
  exact slh_verify_internal_slh_sign_internal ..

theorem slh_verify_slh_sign {x y z pre SIG} (hk : slh_keygen x y z = some (SK, PK))
    (hs : slh_sign M ctx SK v pre = some SIG) : slh_verify M SIG ctx PK pre = true := by
  simp only [slh_sign_eq, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at hs
  obtain ⟨c, r, -, rfl⟩ := hs
  simp [slh_verify_eq, c, verifies hk]

theorem hash_slh_verify_hash_slh_sign {x y z takes pre SIG} (hk : slh_keygen x y z = some (SK, PK))
    (hs : hash_slh_sign M ctx PH SK v takes pre = some SIG) : hash_slh_verify M SIG ctx PH PK takes pre = true := by
  simp only [hash_slh_sign_eq, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at hs
  obtain ⟨c, r, -, rfl⟩ := hs
  simp [hash_slh_verify_eq, c, verifies hk]

/-- Footnote 18: the digest has at least `2 n` bytes, with SHA-256 and SHAKE128 only in category 1. -/
theorem digest_length (M : Bytes) : ∀ x ∈ [(PreHash.SHA_256, category = 1), (.SHA_512, True),
    (.SHAKE128, category = 1), (.SHAKE256, True)], ∀ pre, 2 * n ≤ (x.1.switch M pre).2.length ↔ x.2 := by
  have := Parameters.range.1
  simp only [List.forall_mem_cons, PreHash.switch, Vector.length_toList, category]
  grind

/-- 10.2.2: of the four functions shown, those are appropriate whose digests are long enough. -/
theorem appropriate_iff (M : Bytes) : ∀ PH ∈ [PreHash.SHA_256, .SHA_512, .SHAKE128, .SHAKE256], ∀ pre,
    PH.Appropriate ↔ PermittedDigest (PH.switch M pre).2 := by
  simpa [PreHash.Appropriate, PermittedDigest, iff_comm] using digest_length M
end

/-- `M′` determines the domain separator, the context and the content. -/
theorem message_inj {s s' : Byte} {ctx ctx' X X' : Bytes} (hc : ctx.length ≤ 255 ∧ ctx'.length ≤ 255)
    (e : message s ctx X = message s' ctx' X') : s = s' ∧ ctx = ctx' ∧ X = X' := by
  simp only [message, List.cons_append, List.cons.injEq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at e ⊢
  exact ⟨e.1, List.append_inj e.2.2 (by omega)⟩

/-- In the pure version, an empty context gives two zero bytes. -/
theorem message_empty (M : Bytes) : message 0 [] M = 0 :: 0 :: M := rfl

/-- In the pre-hash version, the content determines the object identifier and the digest. -/
theorem content_inj {PH PH' : PreHash} {M M' pre pre' a a'}
    (h : (X690.Value.oid a).encode = some (PH.switch M pre).1)
    (h' : (X690.Value.oid a').encode = some (PH'.switch M' pre').1)
    (e : (PH.switch M pre).1 ++ (PH.switch M pre).2 = (PH'.switch M' pre').1 ++ (PH'.switch M' pre').2) :
    a = a' ∧ (PH.switch M pre).2 = (PH'.switch M' pre').2 :=
  have := X690.Value.append_inj h h' e
  ⟨X690.Value.oid.inj this.1, this.2.2⟩

/-- The four constants are the DER encodings of the object identifiers in the comments of the text. -/
theorem OID_eq (M : Bytes) : ∀ x ∈ [(PreHash.SHA_256, 1), (.SHA_512, 3), (.SHAKE128, 11), (.SHAKE256, 12)], ∀ pre,
    some (x.1.switch M pre).1 = (X690.Value.oid [2, 16, 840, 1, 101, 3, 4, 2, x.2]).encode := by
  simp only [List.forall_mem_cons, PreHash.switch]
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, by simp⟩ <;> decide +kernel

/-! ## Instantiations -/

/-- `H` is `T₂`. -/
theorem H_eq_T (P : Parameters) : ∀ S ∈ {S | S = SHAKE P ∨ (∃ e, S = SHA2_1 P e) ∨ ∃ e, S = SHA2_3_5 P e},
    ∀ p A M, S.H p A M = S.T 2 p A (M.cast (by omega)) := by
  rintro _ (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) p A M <;> rfl

theorem HMAC_SHA_256_eq (K text pre) : HMAC_SHA_256 K text pre = Rfc2104.HMAC Fips180.SHA256.bytes K text pre :=
  Vector.toList_inj.1 (bitsOfBytesMsb_inj ((bitsOfBytesMsb_bytesOfBitsMsb _).trans
    (Fips198.HMAC_Msb (B := 64) (L := 32) (max := 2 ^ 61) (@Fips180.SHA256) (by decide) (by decide) K text _ _ pre)))

theorem HMAC_SHA_512_eq (K text pre) : HMAC_SHA_512 K text pre = Rfc2104.HMAC Fips180.SHA512.bytes K text pre :=
  Vector.toList_inj.1 (bitsOfBytesMsb_inj ((bitsOfBytesMsb_bytesOfBitsMsb _).trans
    (Fips198.HMAC_Msb (B := 128) (L := 64) (max := 2 ^ 125) (@Fips180.SHA512) (by decide) (by decide) K text _ _ pre)))

end Standards.Fips205
