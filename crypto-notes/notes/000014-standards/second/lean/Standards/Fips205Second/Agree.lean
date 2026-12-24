import Standards.Basic.Lemmas
import Standards.Fips205
import Standards.Fips205Second

/-! The two texts of FIPS 205 define the same functions. Each theorem has the name of the definitions that it
equates, with the first text on the left. Parameters, keys, variants and pre-hash functions are structures of each
text, and `values`, `functions`, `pk`, `sk`, `variant` and `preHash` carry those of the first into the second. -/
namespace Standards.Fips205Second.Agree

/-! ## Definitions without parameters -/

theorem Trunc : @Fips205.Trunc = @Fips205Second.Trunc := rfl

theorem gen_len₂.while (w c l k h h') :
    Fips205.gen_len₂.while w c l k h = Fips205Second.gen_len₂.while w c l k h' := by
  fun_induction Fips205.gen_len₂.while w c l k h <;> rw [Fips205Second.gen_len₂.while] <;> simp [*]
  apply_assumption

theorem gen_len₂ : @Fips205.gen_len₂ = @Fips205Second.gen_len₂ := by
  funext n l h; exact gen_len₂.while ..

theorem strings : @Fips205.strings = @Fips205Second.strings := rfl
theorem toInt : @Fips205.toInt = @Fips205Second.toInt := rfl
theorem toByte : Fips205.toByte = Fips205Second.toByte := rfl

theorem base_2b.while {ℓ used} (X : Vector Byte ℓ) (b) (s : base_2b.State used) (h h') :
    (Fips205.base_2b.while X b s.in s.bits s.total h).1 =
      let r := (Fips205Second.base_2b.while X b s h').1; (r.in, r.bits, r.total) := by
  fun_induction Fips205Second.base_2b.while X.toList b s h' with
  | case1 s _ more ih => rw [Fips205.base_2b.while, dif_yes more]; exact ih (by have := s.count; simp at *; omega)
  | case2 s _ done => rw [Fips205.base_2b.while, dif_no done]

theorem base_2b.for {ℓ L} (X : Vector Byte ℓ) (b out) (ho : out ≤ L) (baseb : Vector (Fin (2 ^ b)) L) (h₁ h₂)
    {s v} (hs : Fips205Second.base_2b.for X b out h₁ = (s, v)) (e : ∀ j (hj : j < out), baseb[j] = v[j]) (h) :
    Fips205.base_2b.for X b out s.in s.bits s.total baseb h = (Fips205Second.base_2b.for X b L h₂).2 := by
  induction hk : L - out generalizing out baseb with
  | zero =>
    obtain rfl : out = L := by omega
    rw [Fips205.base_2b.for, dif_no (by omega), hs]; exact Vector.ext e
  | succ c ih =>
    have more : out < L := by omega
    have := Nat.mul_le_mul_right b more
    have := Nat.succ_mul out b
    rw [Fips205.base_2b.for, dif_yes more]
    have := base_2b.while X b s (by have := s.count; omega) (by simp; omega)
    simp only [this]
    refine ih (out + 1) more _ (Nat.le_trans (Nat.mul_le_mul_right b more) h₂)
      (by rw [Fips205Second.base_2b.for, hs]) (fun j hj => ?_) _ (by omega)
    rw [Vector.getElem_set, Vector.getElem_push]
    split <;> split <;> first | omega | rfl | exact e ..

theorem base_2b {ℓ} (X : Vector Byte ℓ) (b L h) :
    Fips205.base_2b X b L h = Fips205Second.base_2b X b L (by simpa using h) :=
  base_2b.for X b 0 (Nat.zero_le L) 0 (by omega) _ rfl (by omega) _

theorem types : [Fips205.WOTS_HASH, Fips205.WOTS_PK, Fips205.TREE, Fips205.FORS_TREE, Fips205.FORS_ROOTS,
    Fips205.WOTS_PRF, Fips205.FORS_PRF] = [WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF] := rfl

theorem Address.setLayerAddress : Fips205.Address.setLayerAddress = Fips205Second.Address.setLayerAddress := rfl
theorem Address.setTreeAddress : Fips205.Address.setTreeAddress = Fips205Second.Address.setTreeAddress := rfl
theorem Address.setTypeAndClear : Fips205.Address.setTypeAndClear = Fips205Second.Address.setTypeAndClear := rfl
theorem Address.setKeyPairAddress : Fips205.Address.setKeyPairAddress = Fips205Second.Address.setKeyPairAddress := rfl
theorem Address.setChainAddress : Fips205.Address.setChainAddress = Fips205Second.Address.setChainAddress := rfl
theorem Address.setTreeHeight : Fips205.Address.setTreeHeight = Fips205Second.Address.setTreeHeight := rfl
theorem Address.setHashAddress : Fips205.Address.setHashAddress = Fips205Second.Address.setHashAddress := rfl
theorem Address.setTreeIndex : Fips205.Address.setTreeIndex = Fips205Second.Address.setTreeIndex := rfl
theorem Address.getKeyPairAddress : Fips205.Address.getKeyPairAddress = Fips205Second.Address.getKeyPairAddress := rfl
theorem Address.getTreeIndex : Fips205.Address.getTreeIndex = Fips205Second.Address.getTreeIndex := rfl
theorem Address.c : Fips205.Address.c = Fips205Second.Address.c := rfl

theorem Compressed.setLayerAddress :
    Fips205.CompressedAddress.setLayerAddress = Fips205Second.Compressed.setLayerAddress := rfl
theorem Compressed.setTreeAddress :
    Fips205.CompressedAddress.setTreeAddress = Fips205Second.Compressed.setTreeAddress := rfl
theorem Compressed.setTypeAndClear :
    Fips205.CompressedAddress.setTypeAndClear = Fips205Second.Compressed.setTypeAndClear := rfl
theorem Compressed.setKeyPairAddress :
    Fips205.CompressedAddress.setKeyPairAddress = Fips205Second.Compressed.setKeyPairAddress := rfl
theorem Compressed.setChainAddress :
    Fips205.CompressedAddress.setChainAddress = Fips205Second.Compressed.setChainAddress := rfl
theorem Compressed.setTreeHeight :
    Fips205.CompressedAddress.setTreeHeight = Fips205Second.Compressed.setTreeHeight := rfl
theorem Compressed.setHashAddress :
    Fips205.CompressedAddress.setHashAddress = Fips205Second.Compressed.setHashAddress := rfl
theorem Compressed.setTreeIndex :
    Fips205.CompressedAddress.setTreeIndex = Fips205Second.Compressed.setTreeIndex := rfl
theorem Compressed.getKeyPairAddress :
    Fips205.CompressedAddress.getKeyPairAddress = Fips205Second.Compressed.getKeyPairAddress := rfl
theorem Compressed.getTreeIndex :
    Fips205.CompressedAddress.getTreeIndex = Fips205Second.Compressed.getTreeIndex := rfl

theorem SHA256 : @Fips205.SHA_256 = @Fips205Second.SHA256 := rfl
theorem SHA512 : @Fips205.SHA_512 = @Fips205Second.SHA512 := rfl
theorem SHAKE128 : @Fips205.SHAKE128 = @Fips205Second.SHAKE128 := rfl
theorem SHAKE256 : @Fips205.SHAKE256 = @Fips205Second.SHAKE256 := rfl
theorem HMAC_SHA256 : @Fips205.HMAC_SHA_256 = @Fips205Second.HMAC_SHA256 := rfl
theorem HMAC_SHA512 : @Fips205.HMAC_SHA_512 = @Fips205Second.HMAC_SHA512 := rfl

theorem MGF1_SHA256 (s l h) : Fips205.MGF1_SHA_256 s l h.symm = Fips205Second.MGF1_SHA256 s l h := rfl
theorem MGF1_SHA512 (s l h) : Fips205.MGF1_SHA_512 s l h.symm = Fips205Second.MGF1_SHA512 s l h := rfl

/-! ## Parameters -/

@[reducible] def values [P : Fips205.Parameters] : Parameters where
  n := P.n; h := P.h; d := P.d; a := P.a; k := P.k; lgw := P.lg_w
  shape := ⟨P.range.1, P.range.2.1.2, P.range.2.2.1⟩
  fit := P.range.2.2.2

@[reducible] def functions [P : Fips205.ParameterSet] : @Functions values :=
  @Functions.mk values (P.fits · = true) @P.PRF_msg @P.H_msg P.PRF @P.T P.H P.F

attribute [local instance] values functions

section
variable [P : Fips205.Parameters]
theorem w : Fips205.w = Fips205Second.w := rfl
theorem len₁ : Fips205.len₁ = Fips205Second.len₁ := rfl
theorem len₂ : Fips205.len₂ = Fips205Second.len₂ := rfl
theorem len : Fips205.len = Fips205Second.len := rfl
theorem h' : Fips205.h' = Fips205Second.h' := rfl
theorem t : Fips205.t = Fips205Second.t := rfl
theorem m : Fips205.m = Fips205Second.m := rfl
end

/-! ## Algorithms 5 to 20 -/

section
variable [P : Fips205.ParameterSet]

theorem chain : @Fips205.chain P = @Fips205Second.chain _ _ := rfl
theorem wots_pkGen : Fips205.wots_pkGen = Fips205Second.wots_pkGen := rfl

omit P in
theorem shift (x : Nat) : (8 - x % 8) % 8 = ((8 - (x mod 8 : Fin 8)) mod 8 : Fin 8).val := by simp; omega

theorem wots_sign (M s p A) : Fips205.wots_sign M s p A = (Fips205Second.wots_sign M s p A).flatten := by
  simp only [Fips205.wots_sign, Fips205.wots_msg, shift, base_2b, List.forIn_pure_yield_eq_foldl, pure_bind,
    Id.run_pure, Fips205Second.wots_sign]
  rfl

theorem wots_pkFromSig (σ M p A) :
    Fips205.wots_pkFromSig σ M p A = Fips205Second.wots_pkFromSig (Fips205Second.strings σ) M p A := by
  simp only [Fips205.wots_pkFromSig, Fips205.wots_msg, shift, base_2b, List.forIn_pure_yield_eq_foldl, pure_bind,
    Id.run_pure, Fips205Second.wots_pkFromSig]
  rfl

theorem xmss_node (s i z p A h) : Fips205.xmss_node s i z p A h = Fips205Second.xmss_node s i z p A h := by
  induction z generalizing i with
  | zero => rw [Fips205.xmss_node, Fips205Second.xmss_node]; rfl
  | succ z ih => rw [Fips205.xmss_node, Fips205Second.xmss_node]; simp only [Nat.add_sub_cancel, ih]; rfl

theorem xmss_sign : Fips205.xmss_sign = Fips205Second.xmss_sign := by
  funext M s i p A; simp only [Fips205.xmss_sign, xmss_node, wots_sign]; rfl

theorem getWOTSSig (σ : Fips205.XMSSSignature) :
    Fips205Second.strings σ.getWOTSSig = XMSSSignature.getWOTSSig σ := rfl
theorem getXMSSAUTH (σ : Fips205.XMSSSignature) :
    Fips205Second.strings σ.getXMSSAUTH = XMSSSignature.getXMSSAUTH σ := rfl

theorem xmss_pkFromSig : Fips205.xmss_pkFromSig = Fips205Second.xmss_pkFromSig := by
  funext i σ M p A; simp only [Fips205.xmss_pkFromSig, wots_pkFromSig]; rfl

theorem ht_sign : Fips205.ht_sign = Fips205Second.ht_sign := by
  funext M s p i j; simp only [Fips205.ht_sign, xmss_sign, xmss_pkFromSig]; rfl

theorem getXMSSSignature : @Fips205.HTSignature.getXMSSSignature P = @HTSignature.getXMSSSignature _ := rfl

theorem ht_verify : Fips205.ht_verify = Fips205Second.ht_verify := by
  funext M σ p i j r; simp only [Fips205.ht_verify, xmss_pkFromSig]; rfl

theorem fors_skGen : Fips205.fors_skGen = Fips205Second.fors_skGen := rfl

theorem fors_node (s i z p A h) : Fips205.fors_node s i z p A h = Fips205Second.fors_node s i z p A h := by
  induction z generalizing i with
  | zero => rw [Fips205.fors_node, Fips205Second.fors_node]; rfl
  | succ z ih => rw [Fips205.fors_node, Fips205Second.fors_node]; simp only [Nat.add_sub_cancel, ih]; rfl

theorem fors_sign : Fips205.fors_sign = Fips205Second.fors_sign := by
  funext md s p A; simp only [Fips205.fors_sign, fors_node, base_2b]; rfl

theorem getSK : Fips205.FORSSignature.getSK = FORSSignature.getSK := rfl
theorem getAUTH (σ : Fips205.FORSSignature) (i) : Fips205Second.strings (σ.getAUTH i) = FORSSignature.getAUTH σ i := rfl

theorem fors_pkFromSig : Fips205.fors_pkFromSig = Fips205Second.fors_pkFromSig := by
  funext σ md p A; simp only [Fips205.fors_pkFromSig, base_2b]; rfl

def pk (K : Fips205.PublicKey) : PublicKey := ⟨K.seed, K.root⟩
def sk (K : Fips205.PrivateKey) : PrivateKey := ⟨K.seed, K.prf, pk K.PK⟩

theorem PublicKey.bytes (K : Fips205.PublicKey) : K.bytes = (pk K).bytes := rfl
theorem PrivateKey.bytes (K : Fips205.PrivateKey) : K.bytes = (sk K).bytes := rfl

theorem slh_keygen_internal (s r p) :
    (Fips205.slh_keygen_internal s r p).map sk pk = Fips205Second.slh_keygen_internal s r p := by
  simp only [Fips205.slh_keygen_internal, xmss_node]; rfl

theorem checkPublicKey (x) : (Fips205.PublicKeyCheck x).map pk = Fips205Second.checkPublicKey x := by
  unfold Fips205.PublicKeyCheck Fips205Second.checkPublicKey
  split
  · rw [dif_no (not_not_intro ‹_›)]; rfl
  · rw [dif_yes ‹_›]; rfl

theorem checkPrivateKey (x) : (Fips205.PrivateKeyCheck x).map sk = Fips205Second.checkPrivateKey x := by
  unfold Fips205.PrivateKeyCheck Fips205Second.checkPrivateKey
  split
  · rw [dif_no (not_not_intro ‹_›)]
    simp only [← slh_keygen_internal]
    split
    next e => exact ((if_no (not_not_intro e) ..).trans (by rw [← e]; rfl)).symm
    next e => exact (if_yes e ..).symm
  · rw [dif_yes ‹_›]; rfl

theorem getR : Fips205.Signature.getR = Signature.getR := rfl
theorem getSIG_FORS : Fips205.Signature.getSIG_FORS = Signature.getSIG_FORS := rfl
theorem getSIG_HT : Fips205.Signature.getSIG_HT = Signature.getSIG_HT := rfl

theorem slh_sign_internal (M K r h) :
    Fips205.slh_sign_internal M K r h = Fips205Second.slh_sign_internal M (sk K) r h := by
  simp only [Fips205.slh_sign_internal, fors_sign, fors_pkFromSig, ht_sign]; cases r <;> rfl

theorem slh_verify_internal (M σ K h) :
    Fips205.slh_verify_internal M σ K h = Fips205Second.slh_verify_internal M σ (pk K) h := by
  simp only [Fips205.slh_verify_internal, fors_pkFromSig, ht_verify]; rfl

/-! ## Algorithms 21 to 25 -/

theorem slh_keygen (s r p) : (Fips205.slh_keygen s r p).map (·.map sk pk) = Fips205Second.slh_keygen s r p := by
  cases s <;> cases r <;> cases p <;> first | rfl | exact congrArg some (slh_keygen_internal ..)

def variant : Fips205.Variant Fips205.n → Variant
  | .hedged r => .hedged r
  | .deterministic => .deterministic

def preHash : Fips205.PreHash → PreHash
  | .SHA_256 => .SHA256
  | .SHA_512 => .SHA512
  | .SHAKE128 => .SHAKE128
  | .SHAKE256 => .SHAKE256
  | .other OID H => ⟨OID, H.L, (· < H.max), @H.hash⟩

omit P in
theorem takes (PH : Fips205.PreHash) : PH.takes = (preHash PH).Takes := by cases PH <;> rfl

omit P in
theorem switch (PH : Fips205.PreHash) (M h) :
    PH.switch M h = ((preHash PH).OID, ((preHash PH).hash M (takes PH ▸ h)).toList) := by cases PH <;> rfl

omit P in
/-- The first text takes another pre-hash function as a `Hash`, which has a longest input, and the second as any
function. For a function of the second with output that is not empty and for each bound `N`, a single function of the
first agrees with it on all the messages shorter than `N` that it takes. -/
theorem switch_covers (PH' : PreHash) (pos : 0 < PH'.L) (N : Nat) : ∃ PH : Fips205.PreHash,
    ∀ M h', M.length < N → ∃ h, PH.switch M h = (PH'.OID, (PH'.hash M h').toList) := by
  classical
  refine ⟨.other PH'.OID ⟨PH'.L, PH'.L, N + 2 * PH'.L + 1,
    fun M _ => if h : PH'.Takes M.length then PH'.hash M h else 0, by omega⟩, fun M h' _ => ⟨?_, ?_⟩⟩
  · show M.length < N + 2 * PH'.L + 1; omega
  · simp [Fips205.PreHash.switch, h']

theorem slh_sign (M ctx K v h) :
    Fips205.slh_sign M ctx K v h = Fips205Second.slh_sign M ctx (sk K) (variant v) h := by
  simp only [Fips205.slh_sign, Fips205Second.slh_sign, slh_sign_internal]
  split
  · rfl
  · rcases v with ⟨_ | _⟩ | _ <;> rfl

theorem slh_verify (M σ ctx K h) : Fips205.slh_verify M σ ctx K h = Fips205Second.slh_verify M σ ctx (pk K) h := by
  simp only [Fips205.slh_verify, slh_verify_internal]; rfl

/-- The preconditions of Algorithms 23 and 25 are the same. -/
theorem hash_pre (M ctx : Bytes) (PH : Fips205.PreHash) :
    (∃ h, Fips205.fits (2 + ctx.length + (PH.switch M h).1.length + (PH.switch M h).2.length)) ↔
    (preHash PH).Takes M.length ∧ Takes (1 + 1 + ctx.length + (preHash PH).OID.length + (preHash PH).L) := by
  simp only [switch, takes, Vector.length_toList, exists_prop]; rfl

theorem hash_slh_sign (M ctx PH K v h₁ h₂) : Fips205.hash_slh_sign M ctx PH K v h₁ h₂ =
    Fips205Second.hash_slh_sign M ctx (preHash PH) (sk K) (variant v) ((hash_pre ..).1 ⟨h₁, h₂⟩) := by
  simp only [Fips205.hash_slh_sign, Fips205Second.hash_slh_sign, slh_sign_internal, switch]
  split
  · rfl
  · rcases v with ⟨_ | _⟩ | _ <;> rfl

theorem hash_slh_verify (M σ ctx PH K h₁ h₂) : Fips205.hash_slh_verify M σ ctx PH K h₁ h₂ =
    Fips205Second.hash_slh_verify M σ ctx (preHash PH) (pk K) ((hash_pre ..).1 ⟨h₁, h₂⟩) := by
  simp only [Fips205.hash_slh_verify, slh_verify_internal, switch]; rfl

/-- Every key and variant of the second text comes from exactly one of the first. -/
theorem bijective : (∀ K', ∃ K, pk K = K' ∧ ∀ L, pk L = K' → L = K) ∧
    (∀ K', ∃ K, sk K = K' ∧ ∀ L, sk L = K' → L = K) ∧
    ∀ v', ∃ v, variant v = v' ∧ ∀ u, variant u = v' → u = v := by
  refine ⟨fun ⟨a, b⟩ => ⟨⟨a, b⟩, rfl, fun _ e => by cases e; rfl⟩,
    fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c, d⟩, rfl, fun _ e => by cases e; rfl⟩, fun v' => ?_⟩
  cases v' with
  | hedged r => exact ⟨.hedged r, rfl, fun u e => by cases u <;> cases e; rfl⟩
  | deterministic => exact ⟨.deterministic, rfl, fun u e => by cases u <;> cases e; rfl⟩

end

/-! ## Parameter sets -/

theorem Functions.ext [Parameters] {f g : Functions} (takes : ∀ ℓ, f.Takes ℓ ↔ g.Takes ℓ)
    (prf : ∀ a b M h h', f.PRF_msg a b M h = g.PRF_msg a b M h')
    (msg : ∀ a b c M h h', f.H_msg a b c M h = g.H_msg a b c M h')
    (rest : f.PRF = g.PRF ∧ @f.T = @g.T ∧ f.H = g.H ∧ f.F = g.F) : f = g := by
  cases f; cases g
  obtain rfl := funext fun ℓ => propext (takes ℓ)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
  congr
  · funext a b M h; exact prf ..
  · funext a b c M h; exact msg ..

attribute [local irreducible] Fips202.SHAKE256 Fips180.SHA256 Fips180.SHA512 Fips198.HMAC Rfc8017.MGF1

theorem SHAKE (P) : @functions (Fips205.SHAKE P) = @Fips205Second.SHAKE (@values P) :=
  Functions.ext (fun _ => iff_of_true rfl trivial) (fun _ _ _ _ _ => by simp only [PRF_msg, Vector.toList_append]; rfl)
    (fun _ _ _ _ _ _ => by simp only [H_msg, Vector.toList_append]; rfl) ⟨rfl, rfl, rfl, rfl⟩

/-- The second text also allows layers and trees that do not fit a compressed address. -/
theorem SHA2_category1 (P h) : @functions (Fips205.SHA2_1 P h) = @Fips205Second.SHA2_category1 (@values P) h.1 :=
  Functions.ext (fun _ => decide_eq_true_iff) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => by simp only [H_msg, Vector.toList_append]; rfl) ⟨rfl, rfl, rfl, rfl⟩

theorem SHA2_categories3and5 (P h) :
    @functions (Fips205.SHA2_3_5 P h) = @Fips205Second.SHA2_categories3and5 (@values P) h.1 :=
  Functions.ext (fun _ => decide_eq_true_iff) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => by simp only [H_msg, Vector.toList_append]; rfl) ⟨rfl, rfl, rfl, rfl⟩

/-- A parameter set of the first text, where the security category follows from `n`. -/
def set (P : Fips205.ParameterSet) (category : Nat := Fips205.category) : ParameterSet := ⟨values, functions, category⟩

theorem SLH_DSA_SHA2_128s : set Fips205.SLH_DSA_SHA2_128s = Fips205Second.SLH_DSA_SHA2_128s :=
  congrArg (ParameterSet.mk _ · _) (SHA2_category1 ..)
theorem SLH_DSA_SHAKE_128s : set Fips205.SLH_DSA_SHAKE_128s = Fips205Second.SLH_DSA_SHAKE_128s :=
  congrArg (ParameterSet.mk _ · _) (SHAKE ..)
theorem SLH_DSA_SHA2_128f : set Fips205.SLH_DSA_SHA2_128f = Fips205Second.SLH_DSA_SHA2_128f :=
  congrArg (ParameterSet.mk _ · _) (SHA2_category1 ..)
theorem SLH_DSA_SHAKE_128f : set Fips205.SLH_DSA_SHAKE_128f = Fips205Second.SLH_DSA_SHAKE_128f :=
  congrArg (ParameterSet.mk _ · _) (SHAKE ..)
theorem SLH_DSA_SHA2_192s : set Fips205.SLH_DSA_SHA2_192s = Fips205Second.SLH_DSA_SHA2_192s :=
  congrArg (ParameterSet.mk _ · _) (SHA2_categories3and5 ..)
theorem SLH_DSA_SHAKE_192s : set Fips205.SLH_DSA_SHAKE_192s = Fips205Second.SLH_DSA_SHAKE_192s :=
  congrArg (ParameterSet.mk _ · _) (SHAKE ..)
theorem SLH_DSA_SHA2_192f : set Fips205.SLH_DSA_SHA2_192f = Fips205Second.SLH_DSA_SHA2_192f :=
  congrArg (ParameterSet.mk _ · _) (SHA2_categories3and5 ..)
theorem SLH_DSA_SHAKE_192f : set Fips205.SLH_DSA_SHAKE_192f = Fips205Second.SLH_DSA_SHAKE_192f :=
  congrArg (ParameterSet.mk _ · _) (SHAKE ..)
theorem SLH_DSA_SHA2_256s : set Fips205.SLH_DSA_SHA2_256s = Fips205Second.SLH_DSA_SHA2_256s :=
  congrArg (ParameterSet.mk _ · _) (SHA2_categories3and5 ..)
theorem SLH_DSA_SHAKE_256s : set Fips205.SLH_DSA_SHAKE_256s = Fips205Second.SLH_DSA_SHAKE_256s :=
  congrArg (ParameterSet.mk _ · _) (SHAKE ..)
theorem SLH_DSA_SHA2_256f : set Fips205.SLH_DSA_SHA2_256f = Fips205Second.SLH_DSA_SHA2_256f :=
  congrArg (ParameterSet.mk _ · _) (SHA2_categories3and5 ..)
theorem SLH_DSA_SHAKE_256f : set Fips205.SLH_DSA_SHAKE_256f = Fips205Second.SLH_DSA_SHAKE_256f :=
  congrArg (ParameterSet.mk _ · _) (SHAKE ..)

/-- Every parameter set of the second text comes from one of the first. -/
theorem set_surjective (Q : ParameterSet) : ∃ P, set P Q.category = Q := by
  obtain ⟨V, f, c⟩ := Q
  have := @lgw_range V
  classical
  exact ⟨@Fips205.ParameterSet.mk ⟨V.n, V.h, V.d, V.a, V.k, V.lgw, V.shape.1, ⟨this.1, V.shape.2.1⟩, V.shape.2.2, V.fit⟩
      (fun ℓ => decide (f.Takes ℓ)) (fun a b M h => f.PRF_msg a b M (of_decide_eq_true h))
      (fun a b c M h => f.H_msg a b c M (of_decide_eq_true h)) f.PRF @f.T f.H f.F,
    congrArg (ParameterSet.mk V · c) (Functions.ext (fun _ => decide_eq_true_iff) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩)⟩

end Standards.Fips205Second.Agree
