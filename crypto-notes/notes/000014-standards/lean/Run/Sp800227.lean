import Run.Sp80038d
import Run.Sp800108
import Run.Sp80090b
import Standards.Rfc7748
import Standards.Sp800227

/-! The constructions run on one KEM `U` whose data are bytes. Its parameter sets 512, 768 and 1024 are those of
ML-KEM, and every other number is a small KEM made of SHA-256, in which an odd number makes decapsulation give another
key. The other components are as small. A computation that does not end gives 0. -/
namespace Run.Sp800227
open Standards Standards.Sp800227 Standards.Sp80056c Standards.Sp800108 Run.Modes

def result {α : Type} (f : α → List Value) (x : Result α) : Option (List Value) :=
  some (match x.run with | none => [.int 0] | some none => [.fail] | some (some a) => f a)

def out (x : Bits) : Value := Fips180.output x
def sha (x : Bytes) : Bytes := if h : _ then Standards.Fips180.SHA256.bytes x h else []
def xor (x y : Bytes) : Bytes := List.zipWith (· ^^^ ·) x y
def number (p : Nat) : Bytes := bytesBE (n := 2) (.ofNat _ p)
def exactly (n : Nat) (x : Bytes) : Result (Vector Byte n) := .ofOption (vector? n x)

/-- Randomness fails unless it has `n` bytes, and the single byte 0 never ends. -/
def draw (n : Nat) (r : Bytes) : Result Bytes := if r = [0] then OptionT.mk none else (·.toList) <$> exactly n r

def mlkem? : Nat → Option ML_KEM.ParamSets
  | 512 => some ⟨_, .head _⟩
  | 768 => some ⟨_, .tail _ (.head _)⟩
  | 1024 => some ⟨_, .tail _ (.tail _ (.head _))⟩
  | _ => none

@[reducible] def U : KEM where
  ParamSets := Nat
  EK _ := Bytes
  DK _ := Bytes
  CT _ := Bytes
  K _ := Bytes
  R _ := Bytes
  S _ := Bytes
  KeyGen p r := match mlkem? p with
    | some P => do let (ek, dk) ← ML_KEM.KeyGen P (vector? 32 (r.take 32), vector? 32 (r.drop 32)); return (ek, dk)
    | none => do let dk ← draw 32 r; return (sha (number p ++ dk), dk)
  Encaps p ek s := match mlkem? p with
    | some P => do let (K, c) ← ML_KEM.Encaps P (← exactly _ ek) (vector? 32 s); return (K, c)
    | none => do let s ← draw 32 s; return (sha (ek ++ s), xor s (sha ek))
  Decaps p dk c := match mlkem? p with
    | some P => do return ← ML_KEM.Decaps P (← exactly _ dk) (← exactly _ c)
    | none => do
      let ek := sha (number p ++ dk)
      let K := sha (ek ++ xor (← draw 32 c) (sha ek))
      return if p % 2 = 1 then sha K else K

@[reducible] def Ξ : Sym Bytes where
  M := Bytes
  CT := Bytes
  S := Bytes
  Enc K m s := do return (← draw 16 s) ++ m.map (· + (sha (K ++ s)).headD 0)
  Dec K c := do let s ← draw 16 (c.take 16); return (c.drop 16).map (· - (sha (K ++ s)).headD 0)

/-- A certificate is a byte, which is 1 if it is valid, followed by the key. -/
@[reducible] def C : Certificates Bytes := ⟨Bytes, (·.head? = some 1), List.tail⟩

@[reducible] def Sig (p : Nat) : Signatures Bytes (Figure9.Transcript U p C) :=
  let σ (vk : Bytes) : Figure9.Transcript U p C → Bytes
    | (ek, p, vk', c, cert) => sha (vk ++ ek ++ number p ++ vk' ++ c ++ cert)
  ⟨Bytes, Bytes, Bytes, fun sk M s => do return (← draw 1 s) ++ σ (sha sk) M, fun vk s M => return s.tail = σ vk M⟩

@[reducible] def composite : Composite.Choice U U :=
  .hashed (·.1 ≠ 0) SHA3_256 List.flatten fun p => str (number p.1.1, number p.1.2)

def KDF (K : Bytes) : Result (Vector Bool (128 + 200)) :=
  .ofOption (OneStep.KDM (Option1 SHA_256 1000 (by simp [SHA_256])) K [])
def A : Tagging 128 := ⟨HMAC SHA_256 ⟨.head _, by omega⟩, 72, by decide⟩
def halves (K : Bytes) : Result (Bytes × Bytes) := return ((sha K).take 16, (sha K).drop 16)
def low (x : Bytes) : Bool := (sha x).headD 0 % 2 = 1

def two (x : Bytes × Bytes) : List Value := [.bytes x.1, .bytes x.2]
def one (x : Bytes) : List Value := [.bytes x]
def verdict (b : Bool) : List Value := [.bits [b]]

/-- An operation on numbers followed by byte strings. -/
def op (name : String) (f : List Nat → List Bytes → Option (List Value)) : Op :=
  (name, fun args => f (args.filterMap fun | .int (.ofNat n) => some n | _ => none)
    (args.filterMap fun | .bytes x => some x | _ => none))

instance (x) : Decidable (PermittedEphemeral x) := by unfold PermittedEphemeral; infer_instance
instance {μ} (A : MACAlgorithm μ) (k d) : Decidable (PermittedMAC A k d) := by unfold PermittedMAC; infer_instance
instance (x r) : Decidable (PermittedElements x r) := by unfold PermittedElements; infer_instance
instance (s d) : Decidable (RecommendedParameterSet s d) := by unfold RecommendedParameterSet; infer_instance
instance (x) : Decidable (RecommendedSeparators x) := by unfold RecommendedSeparators; infer_instance
instance (k x) : Decidable (PermittedKC_Key k x) := by unfold PermittedKC_Key; infer_instance
instance (s g ℓ) : Decidable (RecommendedNonce s g ℓ) := by unfold RecommendedNonce; infer_instance
instance (s ℓ) : Decidable (RecommendedNonce.feasible s ℓ) := by unfold RecommendedNonce.feasible; infer_instance

def protocols : List Op := [
  op "KeyGen" fun | [p], [r] => result two (U.KeyGen p r) | _, _ => none,
  op "Encaps" fun | [p], [ek, s] => result two (U.Encaps p ek s) | _, _ => none,
  op "Decaps" fun | [p], [dk, c] => result one (U.Decaps p dk c) | _, _ => none,
  op "correctness" fun | [p], [r, s] => result two (correctness U p r s) | _, _ => none,
  op "Figure4" fun | [p], [r, s] => result two (Figure4.run U p r s) | _, _ => none,
  op "KeyAgreement" fun
    | [p], [rA, rB, sA, sB] => result two (KeyAgreement.run U p (return sha <| · ++ ·) rA rB sA sB)
    | _, _ => none,
  op "DoNotUse" fun
    | [], [a, b] => do
      let (a, b, two) := (str a, str b, fun x : Bits × Bits => [out x.1, out x.2])
      (← result two (DoNotUse.KeyGen () a)) ++ (← result two (DoNotUse.Encaps () a b)) ++
        (← result ([out ·]) (DoNotUse.Decaps () a b))
    | _, _ => none,
  op "IND-CPA" fun
    | [p, b], [r, s, K₁] => result verdict (IND_CPA U p (fun ek c K => return low (ek ++ c ++ K)) r s K₁ (b = 1))
    | _, _ => none,
  -- The adversary asks for the ciphertext with a mask added.
  op "IND-CCA" fun
    | [p, b], [r, s, K₁, mask] => result verdict
      (IND_CCA U p (fun ek c K O => return low (ek ++ c ++ K ++ (← O (xor c mask)))) r s K₁ (b = 1))
    | _, _ => none,
  op "Figure5.Bob" fun
    | [p], [IDB, ExtraB, ek, IDA, ExtraA, s] => result (fun (c, t, K) => [.bytes c, out t, out K])
      (Figure5.Bob U p KDF A (str IDB) (str ExtraB) ek (str IDA) (str ExtraA) s)
    | _, _ => none,
  op "Figure5.Alice" fun
    | [p], [ek, dk, IDA, ExtraA, c, t, IDB, ExtraB] => result ([out ·])
      (Figure5.Alice U p KDF A ek dk (str IDA) (str ExtraA) c (str t) (str IDB) (str ExtraB))
    | _, _ => none,
  -- With 1, the key-confirmation key is zero.
  op "Figure5" fun
    | [p, lax], [IDA, ExtraA, IDB, ExtraB, r, s] => result (fun (a, b) => [out a, out b]) (Figure5.run U p
      (fun K => do if lax = 1 then return zeros 128 ++ (split (← KDF K)).2 else KDF K) A
      (str IDA) (str ExtraA) (str IDB) (str ExtraB) r s)
    | _, _ => none,
  op "MAC_Data2" fun
    | [], [ek, c, IDA, ExtraA, IDB, ExtraB] =>
      some [out (Figure5.MAC_Data₂ U 0 ek c (str IDA) (str ExtraA) (str IDB) (str ExtraB))]
    | _, _ => none,
  op "Figure6.Bob" fun
    | [p], [ek, ID, s, s'] => result (fun ((c, ccert), cert, H) => two (c, ccert) ++ two (cert, H))
      (Figure6.Bob₁ U p Ξ (return sha ·) (fun ek ID => return ID ++ ek) ek ID s s')
    | _, _ => none,
  op "Figure6.Alice" fun
    | [p], [dk, c, ccert] => result one (Figure6.Alice U p Ξ (return sha ·) dk c ccert)
    | _, _ => none,
  op "Figure6" fun
    | [p], [ek, dk, ID, s, s'] =>
      result one (Figure6.run U p Ξ (return sha ·) (fun ek ID => return ID ++ ek) ek dk ID s s')
    | _, _ => none,
  op "Composite" fun
    | [p₁, p₂], [r₁, r₂, s₁, s₂] => if h : _ then result id do
        let π := Composite.kem composite
        let (ek, dk, ek') ← π.KeyGen ⟨(p₁, p₂), h⟩ (r₁, r₂)
        let (K, c) ← π.Encaps ⟨(p₁, p₂), h⟩ ek (s₁, s₂)
        return [out (str ek), out (str dk), out (str ek'), out (str c), out (str K), out (← π.Decaps _ (dk, ek') c)]
      else none
    | _, _ => none,
  op "keysOnly" fun
    | [p₁, p₂], [r₁, r₂, s₁, s₂] => result two (correctness (Composite.kem (π₁ := U) (π₂ := U)
      (.keysOnly (fun _ => True) fun p K₁ K₂ => return sha (number p.1.1 ++ K₁ ++ K₂))) ⟨(p₁, p₂), trivial⟩
      (r₁, r₂) (s₁, s₂))
    | _, _ => none,
  op "KD-PKE" fun
    | [p], [r, m, s, s'] => result id do
      let π := KD_PKE U fun _ => Ξ
      let (ek, dk) ← π.KeyGen p r
      let c ← π.Encrypt p ek m (s, s')
      return two (ek, dk) ++ two c ++ one (← π.Decrypt p dk c)
    | _, _ => none,
  op "KEMfromPKE" fun
    | [p], [r, m, s, s'] => result id do
      let π := KEMfromPKE (KD_PKE U fun _ => Ξ)
      let (ek, dk) ← π.KeyGen p r
      let (K, c) ← π.Encaps p ek (m, s, s')
      return two (ek, dk) ++ two c ++ two (K, ← π.Decaps p dk c)
    | _, _ => none,
  op "Figure7" fun | [p], [m, r, s, s'] => result one (Figure7.run U p Ξ m r s s') | _, _ => none,
  -- With 1, the MAC accepts every tag.
  op "Figure8" fun
    | [p, lax], [dk, cert, s] => result two (Figure8.run U p C (fun K c => return sha (K ++ c))
      (fun K c t => return lax = 1 ∨ t = sha (K ++ c)) dk cert s)
    | _, _ => none,
  op "Figure9.Bob" fun
    | [p], [vk, sk, cert, ek, s, s'] => result (fun (a, b) => two a ++ two b)
      (Figure9.Bob U p C (Sig p) halves vk sk cert ek s s')
    | _, _ => none,
  op "Figure9.Alice" fun
    | [p], [ek, dk, cert, σ, c] => result two (Figure9.Alice U p C (Sig p) halves ek dk cert σ c)
    | _, _ => none,
  op "Figure9" fun
    | [p], [vk, sk, cert, r, s, s'] => result (fun (a, b) => two a ++ two b)
      (Figure9.run U p C (Sig p) halves vk sk cert r s s')
    | _, _ => none,
  op "Figure10" fun
    | [p], [dk, cert, r, sB, s] => result two (Figure10.run U p C (return sha <| · ++ ·) dk cert r sB s)
    | _, _ => none,
  op "Figure10.turns" fun
    | [p], [dkB, cert, r, sB, ek, cB, s, dk, c] => result id do
      let (sent, kept) ← Figure10.Alice₁ U p C cert r sB
      let (c', K) ← Figure10.Bob U p dkB ek cB s
      return two sent ++ two kept ++ one c' ++ two K ++ one (← Figure10.Alice₂ U p dk c)
    | _, _ => none,
  op "Figure11.turns" fun
    | [p, pA, pB], [certA, certB, r, sB, dkB, ekA, ek, cB, s, sA, dkA, dk, c, cA] => result id do
      let key ← Figure11.Bob₁ U pA C certA
      let (sent, kept) ← Figure11.Alice₁ U U p pB C certB r sB
      let (sent', K, kept') ← Figure11.Bob₂ U U U p pA pB dkB ekA ek cB s sA
      return one key ++ two sent ++ two kept ++ two sent' ++ one K ++ two kept' ++
        two (← Figure11.Alice₂ U U p pA dkA dk c cA)
    | _, _ => none,
  op "Figure11" fun
    | [p, pA, pB], [dkA, certA, dkB, certB, r, sB, s, sA] =>
      result two (Figure11.run U U U p pA pB C C (return sha <| · ++ · ++ ·) dkA certA dkB certB r sB s sA)
    | _, _ => none,
  op "combine" fun
    | [L], S => some [if h : _ then
        ((combine (OneStep.KDM (L := L) (Option1 SHA_256 4000 (by simp [SHA_256])) · []) List.flatten S h).map
          (out ·)).getD .fail else .fail]
    | _, _ => none,
  op "strength" fun
    | [s, ℓ], [] => some [.int (strength s ℓ none)]
    | [s, ℓ, k], [] => some [.int (strength s ℓ (some k))]
    | _, _ => none,
  op "PermittedEphemeral" fun | [], ek => verdict (PermittedEphemeral (ek.map str)) | _, _ => none,
  op "PermittedElements" fun | r :: x, [] => verdict (PermittedElements x r) | _, _ => none,
  op "RecommendedParameterSet" fun | [s, d], [] => verdict (RecommendedParameterSet s d) | _, _ => none,
  op "RecommendedSeparators" fun | [], x => verdict (RecommendedSeparators (x.map str)) | _, _ => none,
  op "RecommendedNonce" fun
    | [s, g, ℓ], [] => some [.bits [RecommendedNonce s g ℓ, RecommendedNonce.feasible s ℓ]]
    | _, _ => none,
  op "MAC_Data" fun
    | [k], [a, b, c, d, e, f] => do
      some [out (MAC_Data (← [.KC_1_E, .KC_2_E, .KC_1_D, .KC_2_D][k]?) (str a) (str b) (str c) (str d) (str e) (str f))]
    | _, _ => none,
  op "byRole" fun
    | [k], [a, b, c, d, e, f] => do
      let label ← [.KC_1_E, .KC_2_E, .KC_1_D, .KC_2_D][k]?
      some [out (MAC_Data.byRole label (str a) (str b) (str c) (str d) (str e) (str f))]
    | _, _ => none,
  op "next" fun
    | [k], [] => do
      let label : KC_Step_Label ← [.KC_1_E, .KC_2_E, .KC_1_D, .KC_2_D][k]?
      some [label.next.elim .fail (.bytes ·.string)]
    | _, _ => none,
  op "PermittedKC_Key" fun | [], k :: x => verdict (PermittedKC_Key (str k) (x.map str)) | _, _ => none,
  -- The KDF reverses the string, and fails on an empty one.
  op "concatenated" fun
    | [], x => some [if h : _ then
        (concatenated (fun K => if K = [] then none else some K.reverse) (x.map str) h).elim .fail out else .fail]
    | _, _ => none,
  op "Eph_D" fun
    | [s], [ek] => some [out (Eph_D s (str ek) none)]
    | [s], [ek, nonce] => some [if h : _ then out (Eph_D s (str ek) (some ⟨str nonce, h⟩)) else .fail]
    | _, _ => none,
  op "str" fun | [], [x] => do some [.bits (str (← vector? x.length x))] | _, _ => none]

/-- One-step derivation with hash function number `H`. -/
def derive (H L : Nat) : Option (Bytes → Sp80056a.KeyDerivation L) := do
  let (_, H) ← Sp800108.hashes[H]?
  if h : _ then some fun info => Sp80056a.oneStep (Option1 H 20000 h) (str info) else none

/-- The experiment on row `i` of Table 24 of SP 800-56A. The fixed information is `info`, followed by the last `ℓ`
bytes of each coordinate of the ciphertext. One string is for extra random bits, and more are candidates. Bob gets the
point `(u, v)` in place of the encapsulation key unless `u` is 0, and Alice `(x, y)` in place of the ciphertext. -/
def ecdh : Op := op "ECDH-KEM" fun
  | [i, H, L, ℓ, k, u, v, x, y], info :: strings => do
    let p ← Sp80056a.table24.attach[i]?
    let number (l : Nat) (b : Bytes) : Option (Vector Bool l) := some (bitsMsb (.ofNat l (natOfBytesBE b)))
    let random : List Bytes → ECDH.Random p.1.1.2 := fun
      | [b] => .inl (number _ b)
      | bs => .inr fun j => bs[j]?.bind (number _)
    let both (P : Option (Nat × Nat)) : List Nat := P.toList.flatMap fun (a, b) => [a, b]
    let KDM ← derive H L
    let π := ECDH_KEM (fun Q => KDM (info ++ (both Q).flatMap (bytesBE (n := ℓ) <| .ofNat _ ·))) fun _ => .fully
    result id do
      let (ek, dk) ← π.KeyGen p (random (strings.take k))
      let (K, c) ← π.Encaps p (if u = 0 then ek else some (u, v)) (random (strings.drop k))
      let K' ← π.Decaps p dk (if x = 0 then c else some (x, y))
      return (both ek).map (.int ·) ++ [.int dk.val, out K] ++ (both c).map (.int ·) ++ [out K']
  | _, _ => none

/-- The experiment on row `i` of Table 2 of SP 800-56B, from the primes and the candidates for `Z`. The fixed
information has the ciphertext between `a` and `b`. Alice gets `other` in place of the ciphertext unless it is empty. -/
def rsasve : Op := op "RSASVE-KEM" fun
  | [i, format, H, L, e, s, p, q], a :: b :: other :: strings => do
    let row ← Sp80056b.table2.attach[i]?
    let KDM ← derive H L
    let π := RSASVE_KEM Rat s (← [.basic, .primeFactor, .crt][format]?) fun C => KDM (a ++ C ++ b)
    let parts : Sp80056b.PrivateKey → List Nat
      | .basic K => [K.n, K.d]
      | .primeFactor K => [K.p, K.q, K.d]
      | .crt K => [K.dP, K.dQ, K.qInv]
    result id do
      let (ek, dk) ← π.KeyGen (row, e) (fun j => some (if j = 0 then some (p, q) else none), fun _ _ => ⟨2, by omega⟩)
      let (K, c) ← π.Encaps (row, e) ek fun n j => strings[j]?.bind (vector? n)
      let K' ← π.Decaps (row, e) dk (if other = [] then c else other)
      return ([ek.n.val, ek.e.val] ++ parts dk).map (.int ·) ++ [out K, .bytes c, out K']
  | _, _ => none

@[reducible] def X25519_KEM : KEM where
  ParamSets := Unit
  EK _ := Bytes
  DK _ := Bytes
  CT _ := Bytes
  K _ := Bytes
  R _ := Bytes
  S _ := Bytes
  KeyGen _ r := do return (Rfc7748.publicKey25519 (← exactly _ r), r)
  Encaps _ ek s := do let s ← exactly _ s; return (Rfc7748.X25519 s (← exactly _ ek), Rfc7748.publicKey25519 s)
  Decaps _ dk c := do return Rfc7748.X25519 (← exactly _ dk) (← exactly _ c)

/-- X-Wing, the example in 4.6, is the composite of ML-KEM-768 and X25519 under Equation 15 with an encoding that
leaves out `c₁` and `ek₁`. Alice gets `c` in place of the ciphertext. -/
def xwing : Op := op "X-Wing" fun
  | [], [r₁, r₂, s₁, s₂, c, label] => result id do
    let π := Composite.kem (π₁ := U) (π₂ := X25519_KEM)
      (.hashed (fun _ => True) SHA3_256 (fun x => ((x.eraseIdx 4).eraseIdx 2).flatten) fun _ => str label)
    let p := ⟨(768, ()), trivial⟩
    let (ek, dk) ← π.KeyGen p (r₁, r₂)
    let (K, c') ← π.Encaps p ek (s₁, s₂)
    return [out (str ek), out (str c'), out (str K), out (← π.Decaps p dk (c.take 1088, c.drop 1088))]
  | _, _ => none

/-- The algorithm for keys of `μ` bits, from the length of the output and one more string. -/
abbrev Row := (μ L : Nat) → Bits → Option (MACAlgorithm μ)

def sized {ν : Nat} (A : MACAlgorithm ν) (μ : Nat) : Option (MACAlgorithm μ) := if h : ν = μ then some (h ▸ A) else none

def rows : List (String × Row) :=
  (["SHA-256", "SHA-512/256", "SHA-384", "SHA-512", "SHA3-256", "SHA3-384", "SHA3-512"].zip HMAC.hashes.attach).map
    (fun (s, H) => ("HMAC-" ++ s, fun _ _ _ => if h : _ then some (HMAC H.1 ⟨H.2, h⟩) else none)) ++
  Sp800108.variants.map (fun (s, v) => (s, fun _ L S => if h : _ then some (KMAC v L S h) else none)) ++ [
  ("CMAC", fun μ _ _ => sized AES_128_CMAC μ <|> sized AES_192_CMAC μ <|> sized AES_256_CMAC μ),
  ("GMAC", fun μ _ IV => let L := Sp80038d.all
    sized (AES_128_GMAC L IV) μ <|> sized (AES_192_GMAC L IV) μ <|> sized (AES_256_GMAC L IV) μ)]

def tagging (row : Row) (key extra : Value) (L t : Nat) : Option (Option ((μ : Nat) × Tagging μ × Vector Bool μ)) := do
  let (key, extra) := (← bits key, ← bits extra)
  some do
    let A ← row key.length L extra
    if h : _ then some ⟨_, ⟨A, t, h⟩, ← vector? _ key⟩ else none

def ops : List Op :=
  ecdh :: rsasve :: xwing :: protocols ++ rows.flatMap (fun (s, row) => show List Op from [
    ("row-" ++ s, fun
      | [.int (.ofNat μ), .int (.ofNat L), .int (.ofNat s)] =>
        some (((row μ L []).map fun A => [.int A.MacOutputBits, .bits [A.supports s]]).getD [.fail])
      | _ => none),
    ("PermittedMAC-" ++ s, fun
      | [.int (.ofNat μ), .int (.ofNat key), .int (.ofNat desired)] => do
        verdict (PermittedMAC (← row μ 128 []) key desired)
      | _ => none),
    ("MacTag-" ++ s, fun
      | [key, data, .int (.ofNat L), extra, .int (.ofNat t)] => do
        let some ⟨_, A, key⟩ ← tagging row key extra L t | some [.fail]
        result ([out ·]) (A.MacTag key (← bits data))
      | _ => none),
    ("Ver-" ++ s, fun
      | [key, data, .int (.ofNat L), extra, .int (.ofNat t), tag] => do
        let some ⟨_, A, key⟩ ← tagging row key extra L t | some [.fail]
        result verdict (A.Ver key (← bits data) (← bits tag))
      | _ => none)]) ++
  Sp800108.hashes.map (fun (s, H) => op ("KeyCombine-" ++ s) fun
    | [L], [a, b, c, d, e, f, g] => result (fun K => [out (K.toList.take L)])
      (KeyCombine H List.flatten (str a) (str b) (str c) (str d) (str e) (str f) (str g))
    | _, _ => none) ++ show List Op from [
  ("truncate", fun | [.bits K, .int (.ofNat ℓ)] => some [if h : _ then .bits (truncate K ℓ h) else .fail] | _ => none),
  ("parse", fun
    | .bits K :: args =>
      let lengths := args.filterMap fun | .int (.ofNat n) => some n | _ => none
      some (if h : _ then (parse K lengths h).map .bits else [.fail])
    | _ => none),
  ("split", fun
    | [.bits X, .int (.ofNat μ)] => do let (a, b) := split (← vector? (μ + (X.length - μ)) X); some [.bits a, .bits b]
    | _ => none)]

end Run.Sp800227
