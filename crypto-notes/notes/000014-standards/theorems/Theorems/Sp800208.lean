import Standards.Sp800208
import Theorems.Rfc8391.Formats
import Theorems.Rfc9858

/-! # What SP 800-208 asserts -/
namespace Standards.Sp800208
open Rfc8391 hiding XMSS XMSSMT PrivateKey XMSS_keyGen getIdx

/-! ## 2 to 4, 6.1 and 7.1: LMS and HSS -/

theorem T192_bits (X : Bytes) (h) : bitsOfBytesMsb (T192 X h) = (bitsOfBytesMsb X).take 192 := by
  rw [show 192 = 8 * 24 from rfl, ← bitsOfBytesMsb_take, T192, toList_first]

/-- 3.1, Figures 1 and 2: a chain of WOTS+ that is continued from the signature of a digit ends in the public key. -/
theorem chain_verifies [WOTS] (x SEED ADRS) (N : Fin w) :
    chain x 0 N SEED ADRS >>= (chain · N (w - 1 - N) SEED ADRS) = chain x 0 (w - 1) SEED ADRS := by
  have := N.isLt
  rw [chain_eq (by omega), Option.bind_eq_bind, Option.bind_some, chain_eq (by omega), chain_eq (by omega),
    ← List.foldl_append, show w - 1 = N + (w - 1 - N) by omega, ← List.range'_append_1]
  simp

/-- 3.1: an increase in a digit makes the checksum smaller. -/
theorem checksum_lt_of_lt [WOTS] (N : Vector (Fin w) (len_1 n w)) (k : Fin (len_1 n w)) (x : Fin w) (h : N[k] < x) :
    checksum (N.set k x) < checksum N := by
  simp only [checksum_eq]
  refine List.sum_lt_sum _ _ (fun i _ => ?_) ⟨k, by simp, ?_⟩ <;>
    simp only [Fin.getElem_fin, Vector.getElem_set] at * <;> grind

/-- Figure 3: the digits that LM-OTS signs for a digest of 32 bits. -/
theorem figure3 :
    let _ : Rfc8554.LMOTS.ParameterSet := ⟨0, ⟨64, 4, 2 ^ 61, fun _ _ => 0, by decide⟩, 4, 4, 10, 8, by decide⟩
    List.ofFn (Rfc8554.LMOTS.digit #v[0x63, 0xF1, 0xE9, 0x0B]) =
      [0x6, 0x3, 0xF, 0x1, 0xE, 0x9, 0x0, 0xB, 0x3, 0xD] := by decide +kernel

/-- The bases `b` that the parameters `w` of the LM-OTS parameter sets stand for. -/
theorem footnote1 : Table1.map (2 ^ ·.w) = [2, 4, 16, 256] := by decide

theorem footnote2 : len_1 32 16 = 64 ∧ len_2 32 16 = 3 := by decide

/-- Figure 4: for `k₂` the signer provides `h₃`, `h₀₁` and `h₄₋₇`. -/
theorem figure4 [Functions] [Height 3] (SK : Rfc8391.PrivateKey 3) (ADRS) : buildAuth SK 2 ADRS =
    #v[Node SK ADRS 0 3 (by decide), Node SK ADRS 1 0 (by decide), Node SK ADRS 2 1 (by decide)] := by
  ext1 j hj
  rw [getElem_buildAuth]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals rfl

/-- Figure 5: `k_b,6` lies under `root_b,1`, which `k_a,1` signs. -/
theorem figure5 : let _ : Rfc8391.XMSSMT := {Rfc8391.SHA2_256 with h := 4, d := 2, OID := 0}
    (XMSSMT.tree 6 0, (XMSSMT.leaf 6 1).val) = (1, 1) := by decide

theorem footnote3 : (XMSSMT.approved.map (·.d)).max? = some 12 := by decide

/-- Figure 6: a step of a chain. -/
theorem figure6 (input SEED : 𝔹 32) (ADRS : Address) :
    let H (i : Fin 4) (a b : 𝔹 32) := SHA256 (toByte i 32 ++ a ++ b)
    let ADDR (i) := ((ADRS.setHashAddress 0).setKeyAndMask i).bytes
    @chain WOTSP_SHA2_256 input 0 1 SEED ADRS = some (H 0 (H 3 SEED (ADDR 0)) (input ^^^ H 3 SEED (ADDR 1))) :=
  @chain_eq WOTSP_SHA2_256 _ _ _ _ _ (by decide)

/-- 4: the parameter sets in the tables of a hash function use it. RFC 9858 thus defines the same functions. -/
theorem tables_hash (H : HashFunction) :
    (∀ P ∈ H.tables.1, P.hash = H.hash) ∧ ∀ P ∈ H.tables.2, P.hash = H.hash := by
  cases H <;> simp only [HashFunction.tables, Table1, Table2, Table3, Table4, Table5, Table6, Table7, Table8,
    List.forall_mem_cons] <;> and_intros <;> first | rfl | nofun

theorem lmots_columns : [Table1, Table3, Table5, Table7].map (·.map fun P => (P.n, P.w, P.p)) =
    let n32 := [(32, 1, 265), (32, 2, 133), (32, 4, 67), (32, 8, 34)]
    let n24 := [(24, 1, 200), (24, 2, 101), (24, 4, 51), (24, 8, 26)]
    [n32, n24, n32, n24] := by decide

theorem lms_columns : [Table2, Table4, Table6, Table8].map (·.map fun P => (P.m, P.h)) =
    [32, 24, 32, 24].map fun m => [5, 10, 15, 20, 25].map (m, ·) := by decide

/-- 4: the approved sets are those of RFC 8554 and RFC 9858. -/
theorem tables_eq : LMOTS.approved = Rfc9858.table1 ∧ LMS.approved = Rfc9858.table2 := ⟨rfl, rfl⟩

/-- 8.1, 8.2: the tables of two hash functions go together only if these are the same. -/
theorem LMS.conforms_tables (H H' : HashFunction) : Conforms H.tables.1 H'.tables.2 ↔ H = H' := by
  have first (H : HashFunction) : ∃ P ∈ H.tables.1, P ∈ LMOTS.approved := by
    cases H <;> exact ⟨_, .head _, by simp [LMOTS.approved, Table1, Table3, Table5, Table7]⟩
  have second (H : HashFunction) : ∃ Q ∈ H.tables.2, Q ∈ LMS.approved := by
    cases H <;> exact ⟨_, .head _, by simp [LMS.approved, Table2, Table4, Table6, Table8]⟩
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨P, hP, -⟩ := first H
    obtain ⟨Q, hQ, -, e⟩ := h.2 P hP
    rw [(tables_hash H).1 P hP, (tables_hash H').2 Q hQ] at e
    have := congrArg (fun H => (H.B, H.L)) e
    cases H <;> cases H' <;> first | rfl | cases this
  · rintro rfl
    obtain ⟨Q, hQ, a⟩ := second H
    exact ⟨first H, fun P hP => ⟨Q, hQ, a, by rw [(tables_hash H).1 P hP, (tables_hash H).2 Q hQ]⟩⟩

/-- 8.1, 8.2: a module supports an approved set of each kind. -/
theorem LMS.Conforms.approved {ots lms} (h : Conforms ots lms) :
    (∃ P ∈ ots, P ∈ LMOTS.approved) ∧ ∃ Q ∈ lms, Q ∈ LMS.approved :=
  have ⟨P, hP, _⟩ := h.1
  ⟨h.1, (h.2 P hP).imp fun _ h => ⟨h.1, h.2.1⟩⟩

section
open Rfc8554 Rfc9858
variable {H : HashFunction} {L : Nat}

theorem Level.registered (P : Level H) : P.Registered table1 table2 ∧ P.lms.m = P.ots.n := by
  have := P.approved
  refine ⟨Rfc9858.registered ?_ ?_, ?_⟩
  · rw [← tables_eq.2]; cases H <;> simp_all [HashFunction.tables, LMS.approved]
  · rw [← tables_eq.1]; cases H <;> simp_all [HashFunction.tables, LMOTS.approved]
  · rw [P.lms.valid.1, P.ots.valid.1, (tables_hash H).1 _ this.1, (tables_hash H).2 _ this.2]

/-- 6.1: the keys are among those of RFC 8554, for which `HSS.After.valid` says that all signatures are valid. -/
theorem HSS.after_generate {P : Vector (Level H) L} {random C sk} (h : 1 ≤ L ∧ L ≤ 8) {pub}
    (e : HSS.generateKeyPair P random C h = some (pub, sk)) : HSS.After table1 table2 pub 0 sk :=
  .generate (fun i => by simpa using P[i].registered.1) e rfl

theorem HSS.after_sign {pub k} {sk : HSS.PrivateKey L} {msg random C h S next} (a : HSS.After table1 table2 pub k sk)
    (e : HSS.sign sk msg random C h = some (S, next)) : HSS.After table1 table2 pub (k + 1) next :=
  .sign a e

/-- 4: every tree at a level has the same parameter sets. -/
theorem HSS.sign_levels {sk : HSS.PrivateKey L} {msg random C h S next}
    (e : HSS.sign sk msg random C h = some (S, next)) (i : Fin L) : next.prv[i].toLevel = sk.prv[i].toLevel :=
  Rfc8554.HSS.sign_levels e i

/-- 6.1, 8.2: every signature in the life of a key is valid. -/
theorem HSS.verify_sign {pub k} {sk : HSS.PrivateKey L} {msg random C h S next}
    (a : HSS.After table1 table2 pub k sk) (e : HSS.sign sk msg random C h = some (S, next)) :
    Sp800208.HSS.verify pub S msg h = VALID := a.valid.2.2 e

theorem LMS.sound_generate {P : Level H} {random prv pub} (e : LMS.generate P random = some (prv, pub)) :
    prv.Sound table1 table2 ∧ pub.toList = prv.publicKey :=
  ⟨(HSS.generate_eq_some e).1.sound P.registered.1, (HSS.generate_eq_some e).2⟩

theorem LMS.verify_sign {prv : HSS.Prv} {msg C h S next} (a : prv.Sound table1 table2)
    (e : HSS.lms_signature msg prv C h = some (S, next)) :
    Sp800208.LMS.verify prv.publicKey S msg h = VALID ∧ next.Sound table1 table2 ∧ next.publicKey = prv.publicKey :=
  have same := (HSS.lms_signature_eq_some e).1.same.2.1
  ⟨same ▸ (HSS.signed a e).1.1, (HSS.signed a e).2, same⟩

/-- 6.1: one `SEED` gives every private element, as in Appendix A of RFC 8554. -/
theorem LMS.generate_elements (P : Level H) (I SEED) : let _ := P.lms; let _ := P.ots
    ∃ key, LMS.generate P ⟨some I, some SEED⟩ = some (⟨P.toLevel, key⟩, LMS.publicKey key) ∧ key.I = I ∧
      ∀ q i, key.OTS_PRIV[q].x[i] = LMS.x SEED I q i := by
  obtain ⟨key, e, h⟩ := @LMS.generatePrivateKey_pseudorandom P.lms P.ots SEED I
  exact ⟨key, by simp [LMS.generate, HSS.generate, Seeds.expand, e], h⟩

/-- 7.1: what the external device puts together is a valid HSS signature. -/
theorem HSS.External.verify {prv₀ prv₁ : HSS.Prv} {C₀ C₁ msg h sig₀ sig₁ next₀ next₁}
    (h₀ : prv₀.Sound table1 table2) (h₁ : prv₁.Sound table1 table2)
    (e₀ : HSS.lms_signature prv₁.publicKey prv₀ C₀ prv₁.length_publicKey = some (sig₀, next₀))
    (e₁ : HSS.lms_signature msg prv₁ C₁ h = some (sig₁, next₁)) :
    Sp800208.HSS.verify (publicKey prv₀.publicKey) (signature sig₀ prv₁.publicKey sig₁) msg h = VALID := by
  let sk : HSS.PrivateKey 2 := ⟨#v[next₀, prv₁], #v[next₀.publicKey, prv₁.publicKey], #v[sig₀], by omega⟩
  have ⟨a, b⟩ := HSS.signed h₀ e₀
  have c : sk.Consistent table1 table2 := fun i _ _ => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨b, rfl, fun _ _ => a⟩
    · exact ⟨h₁, rfl, fun _ => by omega⟩
  have lt := (HSS.lms_signature_eq_some e₁).1.1
  have := Rfc8554.HSS.verify_sign c (msg := msg) (random := fun _ => @LMS.pseudorandom (_) (_) none none)
    (C := fun _ => C₁) (hm := h) (S := signature sig₀ prv₁.publicKey sig₁)
    (next := {sk with prv := sk.prv.set 1 next₁}) (by
      rw [HSS.sign_eq, HSS.sign.while, if_no (by simp [sk]; omega)]
      simp [HSS.renew, between, sk, e₁, signature])
  rw [publicKey, ← (HSS.lms_signature_eq_some e₀).1.same.2.1]
  exact this.1

end

/-! ## 5: parameter sets of XMSS and XMSS^MT -/

theorem table9 : Table9.map (fun (_, P) => (P.n, P.w, @len P)) =
    [(32, 16, 67), (24, 16, 51), (32, 16, 67), (24, 16, 51)] := by decide

theorem xmss_columns : XMSS.approved.map (fun P : XMSS => (n, w, len, P.h)) =
    [(32, 67), (24, 51), (32, 67), (24, 51)].flatMap fun (n, len) => [10, 16, 20].map (n, 16, len, ·) := by decide

theorem xmssmt_columns : XMSSMT.approved.map (fun P : XMSSMT => (n, w, len, P.h, P.d)) =
    [(32, 67), (24, 51), (32, 67), (24, 51)].flatMap fun (n, len) =>
      [(20, 2), (20, 4), (40, 2), (40, 4), (40, 8), (60, 3), (60, 6), (60, 12)].map (n, 16, len, ·) := by decide

/-- 5.1 to 5.4: the tables of a section use its functions and its row of Table 9. -/
theorem families : let F := [SHA2_256, SHA2_192, SHAKE256_256, SHAKE256_192]
    XMSS.approved.map (·.toFamily) = F.flatMap (.replicate 3) ∧
    XMSSMT.approved.map (·.toFamily) = F.flatMap (.replicate 8) ∧ Table9.map (·.2) = F.map (·.toWOTS) := ⟨rfl, rfl, rfl⟩

/-- 5.1 to 5.4, B.2: the sets in the tables of a hash function use the WOTS+ set with the given identifier. -/
theorem xmss_wots (H : HashFunction) : (∀ P ∈ H.xmss.2.1, Table9.lookup H.xmss.1 = some P.toWOTS) ∧
    ∀ P ∈ H.xmss.2.2, Table9.lookup H.xmss.1 = some P.toWOTS := by
  cases H <;> simp only [HashFunction.xmss, Table10, Table11, Table12, Table13, Table14, Table15, Table16, Table17,
    List.forall_mem_cons] <;> and_intros <;> first | rfl | nofun

/-- 5.1: the two tables come from RFC 8391. -/
theorem tables_rfc : Table10.map (·.toXMSS) = XMSS.registry.take 3 ∧
    Table11.map (·.toXMSSMT) = XMSSMT.registry.take 8 := ⟨rfl, rfl⟩

theorem fits_iff (ℓ : Nat) : SHA2_192.fits ℓ ↔ 8 * (4 + 3 * 24 + ℓ) < 2 ^ 64 := by simp only [fits]; omega

/-- B: the new identifiers continue the registries of RFC 8391. -/
theorem identifiers : (WOTS.registry ++ Table9.tail).map (·.1.toNat) = .range' 1 7 ∧
    XMSS.registry.map (·.OID.toNat) ++ (Table12 ++ Table14 ++ Table16).map (·.OID.toNat) = .range' 1 21 ∧
    XMSSMT.registry.map (·.OID.toNat) ++ (Table13 ++ Table15 ++ Table17).map (·.OID.toNat) = .range' 1 56 := by decide

/-- B.3: the lengths of the index, of a reduced signature and of the array of these. -/
theorem xdr_lengths : [Table13, Table15, Table17].map (·.map fun P : XMSSMT => (ceilDiv P.h 8, len + P.h / P.d, P.d)) =
    let n24 := [(3, 61, 2), (3, 56, 4), (5, 71, 2), (5, 61, 4), (5, 56, 8), (8, 71, 3), (8, 61, 6), (8, 56, 12)]
    let n32 := [(3, 77, 2), (3, 72, 4), (5, 87, 2), (5, 77, 4), (5, 72, 8), (8, 87, 3), (8, 77, 6), (8, 72, 12)]
    [n24, n32, n24] := by decide

/-! ## 7.2 and 8.1: XMSS and XMSS^MT -/

/-- Algorithm 10': what earlier passes of the loops leave in `ADRS` changes neither a private string nor the root. -/
theorem loops_address [Family] {k : Nat} [Height k] (ADRS : Address) (i j) (SK : Rfc8391.PrivateKey k) :
    let left := (ADRS.setOTSAddress i).setChainAddress j
    (∀ S SEED, wots_sk (k := k) S SEED left = wots_sk S SEED ADRS) ∧
      ∀ s t h, treeHash SK s t left h = treeHash SK s t ADRS h := by
  refine ⟨fun S SEED => funext fun _ => ?_, (tree_congr (M' := SK.SEED) (SEED := SK.SEED) SK (by address)).1⟩
  have e (a b) : (((ADRS.setOTSAddress i).setChainAddress j).setOTSAddress a).setChainAddress b =
      (ADRS.setOTSAddress a).setChainAddress b := Address.ext (by address)
  unfold wots_sk sk
  simp only [e]

/-- 8.1: the key pair is one that Algorithm 10 gives, for which `XMSS.After.valid` of RFC 8391 says that each index
is used once and all signatures are valid. -/
theorem XMSS.after_keyGen [P : XMSS] {S SK_PRF SEED SK PK} (e : XMSS_keyGen S SK_PRF SEED = some (SK, PK)) :
    XMSS.After PK 0 SK ∧ getOID PK = P.OID := by
  cases S <;> cases SK_PRF <;> cases SEED <;> cases e
  rename_i S SK_PRF SEED
  have := XMSS_keyGen_eq_some.2 ⟨wots_sk S SEED .zero, SK_PRF, SEED, fun _ _ => rfl, rfl, rfl, rfl⟩
  exact ⟨.keyGen this, (Rfc8391.XMSS.pair_keyGen this).2.2⟩

/-- 8.2: a verifier runs Algorithm 14 or 17 for the approved set that the key names. -/
theorem verify_iff (Sig M PK : Bytes) :
    (∀ hM, XMSS.verify Sig M PK hM ↔ ∃ P : XMSS, ∃ hP : P ∈ XMSS.approved, ∃ (Sig' : XMSS.Signature) (PK' : PublicKey),
      Sig = Sig' ∧ PK = PK' ∧ getOID PK' = P.OID ∧ XMSS_verify Sig' M PK' (hM _ (List.mem_map_of_mem hP))) ∧
    ∀ hM, XMSSMT.verify Sig M PK hM ↔ ∃ P : XMSSMT, ∃ hP : P ∈ XMSSMT.approved,
      ∃ (Sig' : XMSSMT.Signature) (PK' : PublicKey),
        Sig = Sig' ∧ PK = PK' ∧ getOID PK' = P.OID ∧ XMSSMT_verify Sig' M PK' (hM _ (List.mem_map_of_mem hP)) := by
  refine ⟨fun hM => (XMSS.verify_iff (by decide) ..).trans ⟨?_, fun ⟨_, hP, h⟩ => ⟨_, List.mem_map_of_mem hP, h⟩⟩,
    fun hM => (XMSSMT.verify_iff (by decide) ..).trans ⟨?_, fun ⟨_, hP, h⟩ => ⟨_, List.mem_map_of_mem hP, h⟩⟩⟩ <;>
    rintro ⟨_, hP, h⟩ <;> obtain ⟨P, hP', rfl⟩ := List.mem_map.1 hP <;> exact ⟨P, hP', h⟩

/-- 5, footnote 5: the other sets of RFC 8391 are not approved. -/
theorem footnote5 : (∀ P ∈ XMSS.registry.drop 3, P.OID ∉ XMSS.approved.map (·.OID)) ∧
    ∀ P ∈ XMSSMT.registry.drop 8, P.OID ∉ XMSSMT.approved.map (·.OID) := by decide

section
variable [P : XMSSMT]
open Rfc8391.XMSSMT (h d d_range)

/-- 6.2, footnote 6: with `d = 1`, Algorithm 10' gives the key pair of 8.1. -/
theorem keyGen_one_layer (hd : d = 1) (L t PK_MT S SEED SK_PRF) :
    (XMSS'_keyGen L t PK_MT S (fun _ => SEED) SK_PRF).map (fun x => (x.1.toPrivateKey, x.2)) =
      @XMSS_keyGen {P with h := h / d, height := Height.le} S SK_PRF SEED := by
  have top : L.val = d - 1 := by omega
  have z : t.val = 0 := by have := t.isLt; simp only [top, Nat.sub_self, Nat.zero_mul] at this; omega
  have : address L t = .zero := by
    simp only [address, z, show L.val = 0 by omega, BitVec.ofNatLT_eq_ofNat]
    exact congrArg Address.mk (by decide +kernel)
  cases S <;> cases SK_PRF <;> cases SEED <;> simp [XMSS'_keyGen, XMSS_keyGen, XMSS_keyGen.delayed, top, this, z]
  exact ⟨rfl, rfl⟩

/-- The root of the tree that `SK` holds. -/
def PrivateKey.own {L : Fin d} (SK : PrivateKey L) : 𝔹 n := Node SK.toPrivateKey (address L SK.t) (h / d) 0 (by simp)

theorem keyGen_spec {L t PK_MT S SEED SK_PRF SK PK} (e : XMSS'_keyGen L t PK_MT S SEED SK_PRF = some (SK, PK)) :
    SK.t = t ∧ SK.idx = t.val * 2 ^ (h / d) ∧ getRoot PK = SK.own ∧ getSEED PK = SK.SEED ∧
      if top : L.val = d - 1 then SK.root = SK.own
      else SK.root = getRoot (PK_MT top) ∧ SK.SEED = getSEED (PK_MT top) := by
  by_cases top : L.val = d - 1 <;>
    simp only [XMSS'_keyGen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, get_treeHash_root, top, ↓reduceDIte] at e ⊢ <;>
    obtain ⟨S, -, SEED, hs, prf, -, rfl, rfl⟩ := e <;>
    simp only [parts_key, PrivateKey.own, true_and] <;>
    exact ⟨Node_key (by rfl) (by rfl) .., by first | exact Node_key (by rfl) (by rfl) .. | exact hs.symm⟩

theorem getOID_keyGen {L t PK_MT S SEED SK_PRF SK PK} (e : XMSS'_keyGen L t PK_MT S SEED SK_PRF = some (SK, PK)) :
    getOID PK = P.OID := by
  by_cases top : L.val = d - 1 <;>
    simp only [XMSS'_keyGen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, top, ↓reduceDIte] at e <;>
    obtain ⟨_, -, _, -, _, -, -, rfl⟩ := e <;>
    rw [getOID, show first 4 _ _ = bytesBE (n := 4) P.OID by simp [← Vector.toList_inj, -Vector.append_assoc],
      toInt_bytesBE]

/-- 8.1: different trees of a level have no index in common. -/
theorem PrivateKey.Usable.tree {L : Fin d} {SK SK' : PrivateKey L} (a : SK.Usable) (b : SK'.Usable)
    (e : SK.idx = SK'.idx) : SK.t = SK'.t :=
  Fin.ext ((Nat.div_eq_of_lt_le a.1 a.2).symm.trans (e ▸ Nat.div_eq_of_lt_le b.1 b.2))

/-- Algorithm 12', 8.1: the signature carries the index, and the index of the key grows. -/
theorem sign_spec {L : Fin d} (M) (SK : PrivateKey L) (hM hi) :
    (XMSS'_sign M SK hM hi).1 = {SK with idx := SK.idx + 1} ∧ getIdx (XMSS'_sign M SK hM hi).2 = SK.idx := by
  simp only [XMSS'_sign, getIdx, part_three, toInt_toByte, BitVec.toNat_ofNatLT, and_self]

private theorem treeSig_key {SK SK' : Rfc8391.PrivateKey (h / d)} (e : SK.wots_sk = SK'.wots_sk)
    (e' : SK.SEED = SK'.SEED) (M i A) : treeSig M SK i A = treeSig M SK' i A := by
  have : buildAuth SK i A = buildAuth SK' i A := Vector.ext fun j hj => by
    rw [getElem_buildAuth, getElem_buildAuth, Node_key e e']
  simp only [treeSig, this, e, e']

/-- 7.2: Algorithms 10' and 12' serve any number of layers. Let there be a key on each layer, at the place that the
index on layer 0 names. If each signs the root of the tree below, the parts make up a valid signature. -/
theorem layers_verify {PK_MT} {SK : (L : Fin d) → PrivateKey L} {m : Fin d → Bytes}
    (hm : ∀ L : Fin d, (L.val > 0 → (m L).length = n) ∧ (¬L.val > 0 → fits (m L).length)) (hi : ∀ L, (SK L).Usable)
    {L₀ : Fin d} (zero : L₀.val = 0) (index : ∀ L, (SK L).idx = (SK L₀).idx / 2 ^ (L * (h / d)))
    (keys : ∀ L, (SK L).root = getRoot PK_MT ∧ (SK L).SEED = getSEED PK_MT ∧ (L.val = d - 1 → (SK L).own = (SK L).root))
    (roots : ∀ L L' : Fin d, L'.val = L + 1 → m L' = (SK L).own) (hM) :
    let Sig L := (XMSS'_sign (m L) (SK L) (hm L) (hi L)).2
    XMSSMT_verify (part (Sig L₀) 0 (ceilDiv h 8) ++ part (Sig L₀) (ceilDiv h 8) n ++
      (Vector.ofFn fun L => getSig (Sig L)).flatten.cast XMSSMT.length_reduced) (m L₀) PK_MT hM := by
  have := two_pow_n
  have := d_range
  have := tree_le (SK L₀).t
  have lt : (SK L₀).idx < 2 ^ h := Nat.lt_of_lt_of_le (hi L₀).2 this.1
  let idx : BitVec 64 := .ofNatLT (SK L₀).idx (by omega)
  let SK_MT : XMSSMT.PrivateKey :=
    ⟨(SK L₀).idx, fun _ y => (SK y).wots_sk, (SK L₀).SK_PRF, getRoot PK_MT, getSEED PK_MT⟩
  have t (L) : (SK L).idx / 2 ^ (h / d) = (SK L).t := Nat.div_eq_of_lt_le (hi L).1 (hi L).2
  have place (i) (L : Fin d) (e : (XMSSMT.tree i L).toNat = (SK L).t) : XMSSMT.place i L = address L (SK L).t := by
    simp only [XMSSMT.place, address, BitVec.ofNatLT_eq_ofNat, ← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have here (j hj) : XMSSMT.place idx j = address ⟨j, hj⟩ (SK ⟨j, hj⟩).t := place idx ⟨j, hj⟩ (by
    simp [XMSSMT.tree, Nat.shiftRight_eq_div_pow, idx, ← t, index ⟨j, hj⟩, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      Nat.succ_mul])
  have leaf (j hj) : (XMSSMT.leaf idx j).val = (SK ⟨j, hj⟩).idx - (SK ⟨j, hj⟩).t * 2 ^ (h / d) := by
    rw [XMSSMT.leaf, leastSignificant, val_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← t,
      Nat.mul_comm _ (2 ^ _), ← Nat.mod_def, index]; norm_cast
  have pair : XMSSMT.Pair SK_MT PK_MT := by
    have top : d - 1 < d := by omega
    have := (SK ⟨_, top⟩).t.isLt
    refine ⟨?_, rfl, rfl⟩
    rw [XMSSMT.root, place 0 ⟨_, top⟩ (by simpa [XMSSMT.tree, eq_comm] using this)]
    exact ((keys ⟨_, top⟩).1.symm.trans ((keys _).2.2 rfl).symm).trans (Node_key (by rfl) (by exact (keys _).2.1) ..)
  have parts := XMSSMT.parts_signature (idx := (SK L₀).idx) (h₁ := by omega) (by omega)
  simp only [XMSS'_sign, getSig, part_three, zero, Nat.lt_irrefl, gt_iff_lt, ↓reduceDIte]
  refine XMSSMT.verify_parts pair _ _ hM idx (by simp [idx]; omega) (by omega) (parts ..).1 lt fun j hj => ?_
  rw [(parts ..).2.2, (parts ..).2.1, Vector.getElem_ofFn, here j hj,
    treeSig_key (SK := XMSSMT.key SK_MT idx j hj) (SK' := {(SK ⟨j, hj⟩).toPrivateKey with idx := (SK ⟨j, hj⟩).idx + 1})
      rfl (keys _).2.1.symm]
  congr 1
  · cases j with
    | zero =>
      obtain rfl : L₀ = ⟨0, hj⟩ := Fin.ext zero
      simp only [XMSSMT.signed, Nat.lt_irrefl, ↓reduceDIte, (keys _).1]; rfl
    | succ j =>
      have below := roots ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
      simp only [XMSSMT.signed, XMSSMT.root, here j (by omega), Nat.succ_pos, ↓reduceDIte]
      refine .trans (Vector.toList_inj.1 ?_)
        (Node_key (SK := (SK ⟨j, by omega⟩).toPrivateKey) (by rfl) (by exact (keys _).2.1) ..)
      rw [toList_first, below]; exact List.take_of_length_le (by simp)
  · exact Fin.ext (leaf j hj).symm

private theorem total {L t PK_MT S SEED SK_PRF} (hs : ∀ e, (SEED e).isSome) :
    ∃ SK PK, XMSS'_keyGen L t PK_MT (some S) SEED (some SK_PRF) = some (SK, PK) := by
  by_cases top : L.val = d - 1
  · obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (hs top); simp [XMSS'_keyGen, top, e]
  · simp [XMSS'_keyGen, top]

/-- 7.2: for every index Algorithm 10' gives such keys. -/
theorem layers_exist {idx} (lt : idx < 2 ^ h) (S SK_PRF : Fin d → 𝔹 n) (SEED : 𝔹 n) :
    ∃ PK_MT, ∀ L : Fin d, ∃ t SK PK,
      XMSS'_keyGen L t (fun _ => PK_MT) (S L) (fun _ => SEED) (SK_PRF L) = some (SK, PK) ∧
      PrivateKey.Usable {SK with idx := idx / 2 ^ (L * (h / d))} ∧
      SK.root = getRoot PK_MT ∧ SK.SEED = getSEED PK_MT ∧ (L.val = d - 1 → SK.own = SK.root) := by
  have ⟨_, _, e⟩ := d_range
  let top : Fin d := ⟨d - 1, by omega⟩
  obtain ⟨SK_MT, PK_MT, g⟩ := total (L := top) (t := ⟨0, Nat.two_pow_pos _⟩) (PK_MT := fun e => absurd rfl e)
    (S := S top) (SEED := fun _ => some SEED) (SK_PRF := SK_PRF top) fun _ => rfl
  refine ⟨PK_MT, fun L => ?_⟩
  have ht : idx / 2 ^ (L * (h / d)) / 2 ^ (h / d) < 2 ^ ((d - 1 - L) * (h / d)) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, ← Nat.pow_add, ← Nat.succ_mul,
      ← Nat.add_mul, show d - 1 - L + L.val.succ = d by omega, e]
    exact lt
  obtain ⟨SK, PK, g'⟩ := total (L := L) (t := ⟨_, ht⟩) (PK_MT := fun _ => PK_MT) (S := S L)
    (SEED := fun _ => some SEED) (SK_PRF := SK_PRF L) fun _ => rfl
  have k := keyGen_spec g'
  refine ⟨_, SK, PK, g', ⟨?_, ?_⟩, ?_⟩
  · rw [k.1]; exact Nat.div_mul_le_self ..
  · rw [k.1]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.two_pow_pos _)
  by_cases hL : L.val = d - 1
  · obtain rfl : L = top := Fin.ext hL
    have z : (⟨_, ht⟩ : Tree top) = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext (by simpa [top] using ht)
    have same : some (SK, PK) = some (SK_MT, PK_MT) := by
      rw [← g, ← g', z]; simp [XMSS'_keyGen, top]
    cases same
    rw [dif_yes hL] at k
    exact ⟨k.2.2.2.2.trans k.2.2.1.symm, k.2.2.2.1.symm, fun _ => k.2.2.2.2.symm⟩
  · rw [dif_no hL] at k
    exact ⟨k.2.2.2.2.1, k.2.2.2.2.2, fun e => absurd e hL⟩

variable [T : TwoLayers]

/-- The top-level module holds the tree whose root and seed are in `PK_MT`. -/
def Holds (PK_MT : PublicKey) (SK_MT : PrivateKey top) : Prop :=
  getRoot PK_MT = SK_MT.own ∧ getSEED PK_MT = SK_MT.SEED

/-- `SK` belongs to `PK_MT`, and `Sig` signs its root with key pair `t` of the top-level tree. -/
def Certified (PK_MT : PublicKey) (SK : PrivateKey bottom) (Sig : Signature) : Prop :=
  SK.root = getRoot PK_MT ∧ SK.SEED = getSEED PK_MT ∧ ∃ SK_MT : PrivateKey top, Holds PK_MT SK_MT ∧
    ∃ ht, getSig Sig = treeSig SK.own SK_MT.toPrivateKey ⟨SK.t, ht⟩ (address top SK_MT.t)

private theorem top_zero (t : Tree top) : t.val = 0 := by
  have := t.isLt; simp only [show d - 1 - 1 = 0 by have := T.two; omega, Nat.zero_mul] at this; omega

/-- 6.2, 7.2.2: if the index of the top-level key has reached `t`, the same holds for the next `t`, which is
greater. No two key pairs are thus made from the same strings. -/
theorem External.next_tree {SK_MT : PrivateKey top} {t k M hM hi} (h : SK_MT.idx = t) :
    let (next, SigPK) := XMSS'_sign M (SK_MT.skip k) hM hi
    t < getIdx SigPK + 1 ∧ next.idx = getIdx SigPK + 1 := by
  simp only [sign_spec, PrivateKey.skip, and_true]; omega

/-- 7.2.2: the loop ends with a key pair whose root is signed by key pair `t` of the top-level tree. -/
theorem External.while_spec {modules PK_MT SK_MT t next t' SK Sig} (hm : Holds PK_MT SK_MT)
    (e : keygen.while modules PK_MT SK_MT t = some (next, t', SK, Sig)) :
    Holds PK_MT next ∧ SK_MT.idx ≤ t' ∧ next.idx = t' + 1 ∧ SK.t = t' ∧ SK.idx = t' * 2 ^ (h / d) ∧ getIdx Sig = t' ∧
      Certified PK_MT SK Sig := by
  fun_induction keygen.while modules PK_MT SK_MT t with | case1 SK_MT t ht ih => ?_ | case2 => cases e
  obtain ⟨⟨SK', PK⟩, g, e⟩ := Option.bind_eq_some_iff.1 e
  have g := keyGen_spec g
  rw [dif_no (by have := T.two; simp; omega)] at g
  dsimp only at e
  split at e; swap; · cases e
  rename_i hi
  have s := sign_spec (getRoot PK) (SK_MT.skip (modules.skip t)) (by simp) hi
  have hm' : Holds PK_MT (XMSS'_sign (getRoot PK) (SK_MT.skip (modules.skip t)) (by simp) hi).1 :=
    ⟨hm.1.trans (Node_key (by rfl) (by rfl) ..), hm.2⟩
  have idx : (SK_MT.skip (modules.skip t)).idx = SK_MT.idx + modules.skip t := rfl
  split at e
  · have := ih _ hi hm' e
    exact ⟨this.1, Nat.le_trans (by rw [s.1]; simp; omega) this.2.1, this.2.2⟩
  · rename_i same
    rw [ne_eq, not_not, s.2] at same
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine ⟨hm', by omega, by simp [s.1, same], by simp [g.1], g.2.1, s.2.trans same,
      g.2.2.2.2.1, g.2.2.2.2.2, _, hm', by simpa [g.1, T.two] using ht, ?_⟩
    simp only [XMSS'_sign, getSig, part_three, top, Nat.one_pos, ↓reduceDIte, g.2.2.1, g.1, same]
    congr 1
    · exact Vector.toList_inj.1 (List.take_of_length_le (by simp))
    · exact Fin.ext (by simp [top_zero])

omit P T in
private theorem forIn_some {α σ : Type} (I : Nat → σ → Prop) {f : α → σ → Option (ForInStep σ)}
    (step : ∀ a k s x, I k s → f a s = some x → ∃ s', x = .yield s' ∧ I (k + 1) s') (l : List α) {k s r}
    (start : I k s) (e : forIn l s f = some r) : I (k + l.length) r := by
  induction l generalizing k s with
  | nil => cases e; exact start
  | cons a l ih =>
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 ((List.forIn_cons ..).symm.trans e)
    obtain ⟨s', rfl, h⟩ := step a k s x start hx
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih h e

omit P T in
private theorem forIn_total {α σ : Type} (I : Nat → σ → Prop) {f : α → σ → Option (ForInStep σ)} {N}
    (step : ∀ a k s, k < N → I k s → ∃ s', f a s = some (.yield s') ∧ I (k + 1) s') (l : List α) {k s}
    (start : I k s) (h : k + l.length ≤ N) : ∃ r, forIn l s f = some r ∧ I (k + l.length) r := by
  induction l generalizing k s with
  | nil => exact ⟨s, rfl, start⟩
  | cons a l ih =>
    obtain ⟨s', e, h'⟩ := step a k s (by simp at h; omega) start
    simpa [e, Nat.add_assoc, Nat.add_comm 1] using ih h' (by simp at h; omega)

private theorem holds_keyGen {t PK_MT S SEED SK_PRF SK PK}
    (e : XMSS'_keyGen top t PK_MT S SEED SK_PRF = some (SK, PK)) : Holds PK SK ∧ SK.idx = 0 :=
  have g := keyGen_spec e
  ⟨⟨g.2.2.1, g.2.2.2.1⟩, by simp [g.2.1, top_zero]⟩

/-- 7.2.2, 8.1: every key pair is certified, and no one-time key of the top-level tree signs twice. -/
theorem External.keygen_spec {count S SEED SK_PRF modules PK_MT SigPK SK}
    (e : keygen count S SEED SK_PRF modules = some (PK_MT, SigPK, SK)) :
    SK.length = count ∧ SigPK.map (·.1) = SK.map (·.t.val) ∧ (SigPK.map (getIdx ·.2)).Pairwise (· < ·) ∧
      ∀ sk ∈ SK, sk.idx = sk.t.val * 2 ^ (h / d) ∧
        ∃ Sig, SigPK.lookup sk.t.val = some Sig ∧ Certified PK_MT sk Sig := by
  simp only [keygen, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨SK_MT, PK⟩, g, r, e, last⟩ := e
  obtain ⟨rfl, rfl, rfl⟩ : PK = PK_MT ∧ r.2.2.1 = SigPK ∧ r.2.2.2 = SK := by simpa [Prod.ext_iff] using last
  have := forIn_some (fun k (s : PrivateKey top × Nat × List (Nat × Signature) × List (PrivateKey bottom)) =>
    Holds PK s.1 ∧ s.1.idx = s.2.1 ∧ (∀ x ∈ s.2.2.1, x.1 < s.2.1 ∧ getIdx x.2 = x.1) ∧ s.2.2.2.length = k ∧
      s.2.2.1.map (·.1) = s.2.2.2.map (·.t.val) ∧ (s.2.2.1.map (getIdx ·.2)).Pairwise (· < ·) ∧
      ∀ sk ∈ s.2.2.2, sk.idx = sk.t.val * 2 ^ (h / d) ∧
        ∃ Sig, s.2.2.1.lookup sk.t.val = some Sig ∧ Certified PK sk Sig)
    ?_ _ (k := 0) (by simp [holds_keyGen g]) e
  · simpa using this.2.2.2
  rintro - k ⟨M, t, sigs, sks⟩ x ⟨a, b, c, rfl, m, p, all⟩ e
  dsimp only at *
  obtain ⟨⟨next, t', sk, Sig⟩, w, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨a', le, b', rfl, i, j, cert⟩ := while_spec a w
  refine ⟨_, rfl, a', b', ?_, by simp, by simp_all, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    · have := c x hx; exact ⟨by omega, this.2⟩
    · exact ⟨by omega, j⟩
  · simp only [List.map_append, List.pairwise_append, p, List.map_cons, List.map_nil, List.pairwise_singleton,
      List.mem_map, List.mem_singleton, true_and]
    rintro _ ⟨x, hx, rfl⟩ _ rfl
    have := c x hx; omega
  · simp only [List.mem_append, List.mem_singleton, List.lookup_append]
    rintro sk' (hx | rfl)
    · obtain ⟨e, Sig', l, cert'⟩ := all sk' hx
      exact ⟨e, Sig', by simp [l], cert'⟩
    · refine ⟨i, Sig, ?_, cert⟩
      rw [List.lookup_eq_none_iff.2 fun x hx => by have := c x hx; simp; omega]; simp

/-- 7.2.2: if no index is skipped and no generator fails, the key pairs have the tree addresses 0, 1, 2, … -/
theorem External.keygen_plain {count} (hc : count ≤ 2 ^ (h / d)) (S SEED SK_PRF) (S' SK_PRF' : Nat → 𝔹 n) :
    ∃ PK_MT SigPK SK, keygen count (some S) (some SEED) (some SK_PRF) ⟨(S' ·), (SK_PRF' ·), fun _ => 0⟩ =
      some (PK_MT, SigPK, SK) ∧ SigPK.map (·.1) = List.range count := by
  obtain ⟨SK_MT, PK, g⟩ := total (L := top) (t := ⟨0, Nat.two_pow_pos _⟩) (S := S) (SK_PRF := SK_PRF)
    (SEED := fun _ => some SEED) (PK_MT := fun e => absurd (by have := T.two; simp; omega) e) fun _ => rfl
  simp only [keygen, g, Option.bind_eq_bind, Option.bind_some]
  refine Exists.elim (forIn_total
    (fun k (s : PrivateKey top × Nat × List (Nat × Signature) × List (PrivateKey bottom)) =>
    s.1.idx = k ∧ s.2.1 = k ∧ s.2.2.1.map (·.1) = List.range k) (N := count) ?_ (List.finRange count)
    (k := 0) (s := (SK_MT, 0, [], [])) (by simp [holds_keyGen g]) (by simp)) fun r i =>
      ⟨_, _, _, (congrArg (Option.bind · _) i.1).trans rfl, by simpa using i.2.2.2⟩
  rintro - k ⟨M, t, sigs, sks⟩ lt ⟨a, rfl, m⟩
  have ht : t < 2 ^ ((d - 1 - bottom) * (h / d)) := by simp [T.two] at *; omega
  obtain ⟨sk, pk, g⟩ := total (L := bottom) (t := ⟨t, ht⟩) (S := S' t) (SK_PRF := SK_PRF' t) (PK_MT := fun _ => PK)
    (SEED := fun e => absurd e (by have := T.two; simp; omega)) fun e => absurd e (by have := T.two; simp; omega)
  have hi : (M.skip 0).Usable := by simp [PrivateKey.Usable, PrivateKey.skip, top_zero] at *; omega
  have s := sign_spec (getRoot pk) (M.skip 0) (by simp) hi
  rw [keygen.while]
  simp only [ht, g, s, ↓reduceDIte, Option.bind_eq_bind, Option.bind_some]
  rw [dif_yes hi]
  simp_all [PrivateKey.skip, List.range_succ]

omit P T in
private theorem flatten_two {α : Type} {k s : Nat} (hk : k = 2) (v : Vector (Vector α s) k) :
    v.flatten.toList = v[0].toList ++ v[1].toList := by
  subst hk
  obtain ⟨⟨_ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩, h⟩ := v <;> simp at h
  simp [Vector.flatten, Vector.toList]

/-- 7.2: the external device gives the signature of Algorithm 16 of RFC 8391 under a key that belongs to `PK_MT`. -/
theorem External.sign_eq {PK_MT SK Sig SigPK} (c : Certified PK_MT SK Sig) (l : SigPK.lookup SK.t.val = some Sig)
    (M hM hi) : ∃ SK_MT hi', XMSSMT.Pair SK_MT PK_MT ∧
      sign M SK SigPK hM hi = some ({SK with idx := SK.idx + 1}, (XMSSMT_sign M SK_MT hM hi').2) := by
  obtain ⟨root, seed, SK₁, holds, ht, sig⟩ := c
  have := T.two
  have := two_pow_n
  have := tree_le SK.t
  let SK_MT : XMSSMT.PrivateKey :=
    ⟨SK.idx, fun _ y => if y.val = 0 then SK.wots_sk else SK₁.wots_sk, SK.SK_PRF, SK.root, SK.SEED⟩
  have t : SK.idx / 2 ^ (h / d) = SK.t := Nat.div_eq_of_lt_le hi.1 hi.2
  have hi' : SK_MT.idx < 2 ^ h := Nat.lt_of_lt_of_le hi.2 this.1
  obtain ⟨idx, parts, e, all⟩ := XMSSMT.sign_eq M SK_MT hM hi'
  obtain ⟨s, all⟩ := all (by omega) (by omega) (by omega) (by omega)
  have tree₀ : (XMSSMT.tree idx 0).toNat = SK.t := by simp [XMSSMT.tree, Nat.shiftRight_eq_div_pow, e, SK_MT, t]
  have tree₁ (i : BitVec 64) (hi : i.toNat < 2 ^ h) : (XMSSMT.tree i 1).toNat = SK₁.t := by
    have := XMSSMT.tree_lt hi (j := 1) (by omega)
    simp only [show d - 1 - 1 = 0 by omega, Nat.zero_mul] at this; rw [top_zero]; omega
  have place {L : Fin d} {t : Tree L} {i} (e : (XMSSMT.tree i L).toNat = t) : XMSSMT.place i L = address L t := by
    simp only [XMSSMT.place, address, BitVec.ofNatLT_eq_ofNat, ← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨SK_MT, hi', ⟨?_, root.symm, seed.symm⟩, ?_⟩
  · simp only [XMSSMT.root, show d - 1 = 1 by omega, place (L := top) (tree₁ 0 (Nat.two_pow_pos _))]
    exact (root.trans holds.1).trans (Node_key (by rfl) (by exact holds.2.symm.trans seed.symm) ..)
  have leaf (j) : (XMSSMT.leaf idx j).val = SK.idx / 2 ^ (j * (h / d)) % 2 ^ (h / d) := by
    rw [XMSSMT.leaf, leastSignificant, val_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]; norm_cast
  have split := Nat.div_add_mod' SK.idx (2 ^ (h / d))
  simp only [sign, sign_spec, Option.bind_eq_bind, s, ← Nat.div_mul_self_eq_mod_sub_self,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _), t, l, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    true_and, ← Vector.toList_inj, Vector.toList_cast, Vector.toList_append, flatten_two T.two]
  simp only [all, sig, XMSS'_sign, XMSSMT.signed, XMSSMT.root, place (L := bottom) tree₀,
    place (L := top) (tree₁ idx (e ▸ hi')), Nat.lt_irrefl, ↓reduceDIte, Vector.toList_append, List.append_assoc]
  rw [show XMSSMT.leaf idx 0 = ⟨SK.idx - SK.t * 2 ^ (h / d), by have := hi.2; grind⟩ from
      Fin.ext (by simp [leaf, ← t]; omega),
    show XMSSMT.leaf idx 1 = ⟨SK.t, ht⟩ from Fin.ext (by simp [leaf, t, Nat.mod_eq_of_lt ht]),
    treeSig_key (SK := XMSSMT.key SK_MT idx 0 _) (SK' := {SK.toPrivateKey with idx := SK.idx + 1}) rfl rfl,
    treeSig_key (SK := XMSSMT.key SK_MT idx 1 _) (SK' := SK₁.toPrivateKey) rfl (seed.trans holds.2),
    Node_key (SK := XMSSMT.key SK_MT idx 0 _) (SK' := SK.toPrivateKey) rfl rfl]
  rfl

/-- 7.2: every signature of a bottom-level module, completed by the external device, is accepted under `PK_MT`. -/
theorem External.verify {count S SEED SK_PRF modules PK_MT SigPK SK}
    (e : keygen count S SEED SK_PRF modules = some (PK_MT, SigPK, SK)) {sk} (hs : sk ∈ SK) (idx M hM hi) :
    ∃ Sig, sign M {sk with idx} SigPK hM hi = some ({sk with idx := idx + 1}, Sig) ∧
      XMSSMT_verify Sig M PK_MT hM = true := by
  obtain ⟨-, Sig, l, root, seed, SK₁, holds, ht, sig⟩ := (keygen_spec e).2.2.2 sk hs
  obtain ⟨SK_MT, hi', pair, e⟩ := sign_eq (SK := {sk with idx}) ⟨root, seed, SK₁, holds, ht,
    sig.trans (congrArg (treeSig · _ _ _) (Node_key (by rfl) (by rfl) ..))⟩ l M hM hi
  exact ⟨_, e, XMSSMT_verify_sign pair M hM hi'⟩

/-- 7.2, 8.2: also as a string, if the parameter set is approved. -/
theorem External.verify_string (hP : P ∈ XMSSMT.approved) {count S SEED SK_PRF modules PK_MT SigPK SK}
    (e : keygen count S SEED SK_PRF modules = some (PK_MT, SigPK, SK)) {sk} (hs : sk ∈ SK) (idx M hM hi) :
    ∃ Sig, sign M {sk with idx} SigPK (hM _ (List.mem_map_of_mem hP)) hi = some ({sk with idx := idx + 1}, Sig) ∧
      XMSSMT.verify Sig.toList M PK_MT.toList hM := by
  obtain ⟨Sig, s, v⟩ := verify e hs idx M _ hi
  refine ⟨Sig, s, ((verify_iff ..).2 hM).2 ⟨P, hP, Sig, PK_MT, rfl, rfl, ?_, v⟩⟩
  simp only [keygen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at e
  obtain ⟨_, g, _, -, rfl, -⟩ := e
  exact getOID_keyGen g

end

/-- 7: in the example, 20 key pairs can be made, and 10 of them give 10 000 signatures. -/
theorem example_modules (S SEED SK_PRF) (S' SK_PRF' : Nat → 𝔹 32) :
    let P := XMSSMT_SHA2_20_2_256; let _ : TwoLayers := ⟨rfl⟩
    (External.keygen 20 (some S) (some SEED) (some SK_PRF) ⟨(S' ·), (SK_PRF' ·), fun _ => 0⟩).isSome ∧
      10000 ≤ 10 * 2 ^ (P.h / P.d) := by
  intro P _
  obtain ⟨_, _, _, e, -⟩ := External.keygen_plain (count := 20) (by decide) S SEED SK_PRF S' SK_PRF'
  exact ⟨Option.isSome_of_eq_some e, by decide⟩

end Standards.Sp800208
