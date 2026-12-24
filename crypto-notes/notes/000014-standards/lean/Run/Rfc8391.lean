import Run.Value
import Standards.Rfc8391.Requirements

/-! An array of strings and an address are given as bytes. A family of functions is a number from 1 to 4, in the
order of 5.1, and is followed by `w`, or by `w` and the heights. An operation that takes an identifier refuses an
unknown one, and strings of the wrong length. The WOTS+ keys of a whole private key come from one seed `S` in the
way of the implementations that wrote the vectors: the seed of a key pair is `PRF(S, ADRS)` for its OTS address,
and 3.1.7 expands it. -/
namespace Run.Rfc8391
open Standards Standards.Rfc8391

def address? (x : Bytes) : Option Address := do
  some ⟨(array (k := 8) (s := 4) (← vector? 32 x)).map toInt⟩

def strings? (k s : Nat) (x : Bytes) : Option (Vector (𝔹 s) k) := array <$> vector? (k * s) x

def one {a : Nat} (x : 𝔹 a) : List Value := [.bytes x]
def many {k s : Nat} (x : Vector (𝔹 s) k) : List Value := [.bytes x.flatten]
def orFail {α : Type} (f : α → List Value) (x : Option α) : List Value := (x.map f).getD [.fail]
def verdict (b : Bool) : List Value := [.bits [b]]
def fin? (m x : Nat) : Option (Fin m) := if h : x < m then some ⟨x, h⟩ else none
def random? (n : Nat) : Value → Option (RBG n)
  | .fail => some none
  | .bytes x => some <$> vector? n x
  | _ => none
def bits? (m x : Nat) : Option (BitVec m) := .ofFin <$> fin? (2 ^ m) x

def winternitz {α : Type} (w : Nat) (f : [Winternitz w] → Option α) : Option α :=
  if h : _ then have : Winternitz w := ⟨h⟩; f else none

/-- Functions for which short messages fit. -/
abbrev Family := {P : Functions // ∀ ℓ < 2 ^ 32, P.fits ℓ}

def families : List Family := [
  ⟨SHA2_256, fun _ _ => by simp [fits]; omega⟩, ⟨SHA2_512, fun _ _ => by simp [fits]; omega⟩,
  ⟨SHAKE_256, fun _ _ => trivial⟩, ⟨SHAKE_512, fun _ _ => trivial⟩]

def family? (k w : Nat) : Option Family := do
  let P ← families[k - 1]?
  winternitz w (if h : _ then some ⟨{P.1 with w, winternitz := inferInstance, range := h}, P.2⟩ else none)

def fits? (P : Family) (M : Bytes) : Option (PLift (P.1.fits M.length)) :=
  if h : _ then some ⟨P.2 _ h⟩ else none

/-- An operation whose first arguments choose the functions. -/
def on (name : String) (f : (P : Family) → List Value → Option (List Value)) : Op :=
  (name, fun
    | .int (.ofNat k) :: .int (.ofNat w) :: args => do f (← family? k w) args
    | _ => none)

def height {α : Type} (h : Nat) (f : [Height h] → Option α) : Option α :=
  if hh : _ then have : Height h := ⟨hh⟩; f else none

section
variable [Functions]

def seed (S : 𝔹 n) (ADRS : Address) (i : Nat) : 𝔹 n := PRF S ((ADRS.setType 0).setOTSAddress (.ofNat 32 i))
def expand {h : Nat} (S : 𝔹 n) (ADRS : Address) (i : Fin (2 ^ h)) : WOTS.Array := WOTS.sk (seed S ADRS i)
def element {h : Nat} (S : 𝔹 n) (ADRS : Address) (i : Fin (2 ^ h)) (j : Fin len) : RBG n :=
  PRF (seed S ADRS i) (bytesBE (n := 32) (.ofNat _ j))

def key? (h : Nat) [Height h] (idx : Nat) (S SK_PRF root SEED : Bytes) (ADRS : Address) : Option (PrivateKey h) := do
  some ⟨idx, expand (← vector? n S) ADRS, ← vector? n SK_PRF, ← vector? n root, ← vector? n SEED⟩

/-- The WOTS+ keys of the vectors that come from the reference code: `PRFkeygen` of SP 800-208, with the hash function
of family `k`. -/
def derived (k : Nat) {h : Nat} (S SEED : 𝔹 n) (ADRS : Address) (i : Fin (2 ^ h)) : WOTS.Array := .ofFn fun j =>
  let ADRS := ((ADRS.setType 0).setOTSAddress (.ofNat 32 i)).setChainAddress (.ofNat 32 j)
  let x : Bytes := (bytesBE (n := n) 4).toList ++ S.toList ++ SEED.toList ++ ADRS.bytes.toList
  let y : Bytes := match k with
    | 1 => if h : _ then (SHA256 x h).toList else []
    | 2 => if h : _ then (SHA512 x h).toList else []
    | 3 => (SHAKE128 x 256 (ℓ := 32)).toList
    | _ => (SHAKE256 x 512 (ℓ := 64)).toList
  (vector? n y).getD 0

/-- `r` and the WOTS+ signature in the signature with index 0, for trees that are too tall to build. -/
def firstSignature (sk : WOTS.Array) (prf root seed : 𝔹 n) (M : Bytes) (hM : fits M.length) : List Value :=
  let r := PRF prf 0
  one r ++ many (WOTS_sign sk (H_msg ((r ++ root ++ (0 : 𝔹 n)).cast (by omega)) M hM) seed .zero)

def tree (x : BitVec 64) (y : Nat) : Address := (Address.zero.setLayerAddress (.ofNat 32 y)).setTreeAddress x
end

def notation' : List Op := [
  ("part", fun
    | [.bytes x, .int (.ofNat k), .int (.ofNat s)] => do
      if h : _ then one (part (← vector? x.length x) k s h) else none
    | _ => none),
  ("toInt", fun | [.bytes x] => do some [.int (toInt (← vector? x.length x)).toNat] | _ => none),
  ("toByte", fun | [.int (.ofNat x), .int (.ofNat y)] => if h : _ then one (toByte x y h) else none | _ => none),
  ("zero", fun | [] => one Address.zero.bytes | _ => none),
  ("setTreeAddress", fun
    | [.bytes a, .int (.ofNat x)] => do one ((← address? a).setTreeAddress (← bits? 64 x)).bytes
    | _ => none),
  ("getTreeHeight", fun | [.bytes a] => do some [.int (← address? a).getTreeHeight.toNat] | _ => none),
  ("getTreeIndex", fun | [.bytes a] => do some [.int (← address? a).getTreeIndex.toNat] | _ => none),
  ("base_w", fun
    | [.bytes x, .int (.ofNat w), .int (.ofNat l)] => winternitz w
      (if h : _ then some ((base_w x w l h).toList.map fun a : Fin w => .int a.val) else none)
    | _ => none),
  ("len", fun
    | [.int (.ofNat n), .int (.ofNat w)] => winternitz w (some [.int (len_1 n w), .int (len_2 n w)])
    | _ => none),
  ("significant", fun
    | [.int (.ofNat k), .int (.ofNat l), .int (.ofNat x)] => do
      some [.int (mostSignificant k l (← bits? 64 x)).toNat, .int (leastSignificant k (← bits? 64 x)).val]
    | _ => none)] ++
  [("setLayerAddress", Address.setLayerAddress), ("setType", Address.setType),
   ("setKeyAndMask", Address.setKeyAndMask), ("setOTSAddress", Address.setOTSAddress),
   ("setChainAddress", Address.setChainAddress), ("setHashAddress", Address.setHashAddress),
   ("setLTreeAddress", Address.setLTreeAddress), ("setTreeHeight", Address.setTreeHeight),
   ("setTreeIndex", Address.setTreeIndex)].map fun (name, f) => (name, fun
    | [.bytes a, .int (.ofNat x)] => do one (f (← address? a) (← bits? 32 x)).bytes
    | _ => none)

def parts : List Op := [
  on "F" fun ⟨_, _⟩ => fun | [.bytes k, .bytes m] => do one (F (← vector? _ k) (← vector? _ m)) | _ => none,
  on "H" fun ⟨_, _⟩ => fun | [.bytes k, .bytes m] => do one (H (← vector? _ k) (← vector? _ m)) | _ => none,
  on "PRF" fun ⟨_, _⟩ => fun | [.bytes k, .bytes m] => do one (PRF (← vector? _ k) (← vector? _ m)) | _ => none,
  on "H_msg" fun P => fun
    | [.bytes k, .bytes m] => do let h ← fits? P m; one (P.1.H_msg (← vector? _ k) m h.down)
    | _ => none,
  on "chain" fun ⟨_, _⟩ => fun
    | [.bytes x, .int (.ofNat i), .int (.ofNat s), .bytes seed, .bytes a] => do
      orFail one (chain (← vector? n x) i s (← vector? n seed) (← address? a))
    | _ => none,
  on "baseWithChecksum" fun ⟨_, _⟩ => fun
    | [.bytes m] => do some ((baseWithChecksum (← vector? n m)).toList.map fun a => .int a.val)
    | _ => none,
  -- The public key of the private key that S stands for, and a signature.
  on "WOTS" fun ⟨_, _⟩ => fun
    | [.bytes s, .bytes m, .bytes seed, .bytes a] => do
      let (sk, seed, a) := (WOTS.sk (← vector? n s), ← vector? n seed, ← address? a)
      many (WOTS_genPK sk seed a) ++ many (WOTS_sign sk (← vector? n m) seed a)
    | _ => none,
  -- The draws are the strings that S stands for, but draw j fails.
  on "WOTS_genSK" fun ⟨_, _⟩ => fun
    | [.bytes s, .int j] => do
      let sk := WOTS.sk (← vector? n s)
      orFail many (WOTS_genSK fun i => if i.val = j then none else some sk[i])
    | _ => none,
  on "WOTS.verify" fun ⟨_, _⟩ => fun
    | [.bytes m, .bytes sig, .bytes pk, .bytes a, .bytes seed] => do
      verdict (WOTS.verify (← vector? n m) (← strings? len n sig) (← strings? len n pk) (← address? a) (← vector? n seed))
    | _ => none,
  on "RAND_HASH" fun ⟨_, _⟩ => fun
    | [.bytes l, .bytes r, .bytes seed, .bytes a] => do
      one (RAND_HASH (← vector? n l) (← vector? n r) (← vector? n seed) (← address? a))
    | _ => none,
  on "ltree" fun ⟨_, _⟩ => fun
    | [.bytes pk, .bytes seed, .bytes a] => do one (ltree (← strings? len n pk) (← vector? n seed) (← address? a))
    | _ => none,
  on "treeHash" fun ⟨_, _⟩ => fun
    | [.int (.ofNat h), .bytes sk, .bytes seed, .int (.ofNat s), .int (.ofNat t), .bytes a] => height h do
      let a ← address? a
      if hs : _ then orFail one (treeHash (← key? h 0 sk sk sk seed a) s t a hs) else none
    | _ => none,
  on "seeds" fun ⟨P, _⟩ => fun
    | [.bytes s, .int (.ofNat i), .int (.ofNat x), .int (.ofNat y)] => do
      have : Height 32 := ⟨by omega⟩
      let _ : XMSSMT := {P with h := 64, d := 64, OID := 0}
      one (S_ots (h := 32) (← vector? _ s) (← fin? _ i)) ++ one (XMSSMT.S (← vector? _ s) (← bits? 64 x) (← fin? 64 y))
    | _ => none,
  on "keys" fun ⟨P, _⟩ => fun
    | [.bytes s, .int (.ofNat i), .int (.ofNat x), .int (.ofNat y)] => do
      let _ : XMSSMT := {P with h := 64, d := 2, OID := 0}
      let (s, i) := (← vector? _ s, ← fin? _ i)
      many (XMSS.wots_sk s i) ++ many (XMSSMT.xmss_sk s (← bits? 64 x) (← fin? 2 y) i)
    | _ => none]

section
variable [P : XMSS] (fits? : (M : Bytes) → Option (PLift (fits M.length)))

/-- The arguments after the seed, if any, name a draw that fails. -/
def XMSS.keyGen : List Value → Option (List Value)
  | .bytes s :: prf :: seed :: fails => do
    let S ← vector? n s
    orFail (fun (SK, PK) => [.int SK.idx, .bytes SK.SK_PRF, .bytes SK.root, .bytes SK.SEED, .bytes PK]) (XMSS_keyGen
      (fun i j => if fails == [.int i, .int j] then none else element S .zero i j) (← random? n prf) (← random? n seed))
  | _ => none

def XMSS.sign : List Value → Option (List Value)
  | [.int (.ofNat idx), .bytes s, .bytes prf, .bytes root, .bytes seed, .bytes m] => do
    let SK ← key? P.h idx s prf root seed .zero
    let hM ← fits? m
    if hi : _ then let (SK, Sig) := XMSS_sign m SK hM.down hi; some [.int SK.idx, .bytes Sig] else none
  | _ => none

/-- The family, the seeds, and either nothing or the index, the root and a message. -/
def XMSS.derived : List Value → Option (List Value)
  | .int (.ofNat k) :: .bytes s :: .bytes prf :: .bytes seed :: rest => do
    let (S, prf, seed) := (← vector? n s, ← vector? n prf, ← vector? n seed)
    let wots_sk := Rfc8391.derived k S seed .zero
    match rest with
    | [] => one (XMSS_keyGen.delayed wots_sk prf seed).2
    | [.int (.ofNat idx), .bytes root, .bytes m] =>
      let SK : PrivateKey P.h := ⟨idx, wots_sk, prf, ← vector? n root, seed⟩
      let hM ← fits? m
      if hi : _ then one (XMSS_sign m SK hM.down hi).2 else none
    | _ => none
  | _ => none

def XMSS.verify : List Value → Option (List Value)
  | [.bytes sig, .bytes m, .bytes pk] => do
    let hM ← fits? m
    orFail verdict do XMSS_verify (← vector? _ sig) m (← vector? _ pk) hM.down
  | _ => none
end

section
variable [P : XMSSMT] (fits? : (M : Bytes) → Option (PLift (fits M.length)))

def XMSSMT.keyGen : List Value → Option (List Value)
  | [.bytes s, .bytes prf, .bytes seed] => do
    let S ← vector? n s
    let (SK, PK) := XMSSMT_keyGen.delayed (← vector? n prf) (← vector? n seed) fun x y => expand S (tree x y)
    some [.int SK.idx, .bytes SK.SK_PRF, .bytes SK.root, .bytes SK.SEED, .bytes PK]
  | _ => none

/-- Algorithm 15 itself. The last result has the first string of each WOTS+ key at the tree addresses up to `2 ^ h`. -/
def XMSSMT.draws : List Value → Option (List Value)
  | .bytes s :: prf :: seed :: fails => do
    let S ← vector? n s
    orFail (fun (SK, PK) => [.int SK.idx, .bytes SK.SK_PRF, .bytes SK.root, .bytes SK.SEED, .bytes PK,
      .bytes <| (List.finRange _).flatMap fun y => (List.range (2 ^ P.h + 1)).flatMap fun x =>
        (List.finRange _).flatMap fun i => (SK.xmss_sk (.ofNat _ x) y i)[0]'len_range.1])
      (XMSSMT_keyGen (← random? n prf) (← random? n seed) fun y x i j =>
        if fails == [.int y, .int x.toNat, .int i, .int j] then none else element S (tree x y) i j)
  | _ => none

def XMSSMT.sign : List Value → Option (List Value)
  | [.int (.ofNat idx), .bytes s, .bytes prf, .bytes root, .bytes seed, .bytes m] => do
    let S ← vector? n s
    let SK : XMSSMT.PrivateKey :=
      ⟨idx, fun x y => expand S (tree x y), ← vector? n prf, ← vector? n root, ← vector? n seed⟩
    let hM ← fits? m
    if hi : _ then let (SK, Sig) := XMSSMT_sign m SK hM.down hi; some [.int SK.idx, .bytes Sig] else none
  | _ => none

def XMSSMT.derived : List Value → Option (List Value)
  | .int (.ofNat k) :: .bytes s :: .bytes prf :: .bytes seed :: rest => do
    let (S, prf, seed) := (← vector? n s, ← vector? n prf, ← vector? n seed)
    let xmss_sk x (y : Fin P.d) := Rfc8391.derived k S seed (tree x y)
    match rest with
    | [] => one (XMSSMT_keyGen.delayed prf seed xmss_sk).2
    | [.int (.ofNat idx), .bytes root, .bytes m] =>
      let SK : XMSSMT.PrivateKey := ⟨idx, xmss_sk, prf, ← vector? n root, seed⟩
      let hM ← fits? m
      if hi : _ then one (XMSSMT_sign m SK hM.down hi).2 else none
    | _ => none
  | _ => none

def XMSSMT.verify : List Value → Option (List Value)
  | [.bytes sig, .bytes m, .bytes pk] => do
    let hM ← fits? m
    orFail verdict do XMSSMT_verify (← vector? _ sig) m (← vector? _ pk) hM.down
  | _ => none
end

theorem XMSS.short : ∀ P ∈ XMSS.registry, ∀ ℓ < 2 ^ 32, P.fits ℓ := by
  simp only [XMSS.registry, fits, List.forall_mem_cons]
  and_intros <;> intros <;> first | omega | trivial | contradiction
theorem XMSSMT.short : ∀ P ∈ XMSSMT.registry, ∀ ℓ < 2 ^ 32, P.fits ℓ := by
  simp only [XMSSMT.registry, fits, List.forall_mem_cons]
  and_intros <;> intros <;> first | omega | trivial | contradiction

/-- `name OID …` runs with a registered parameter set, and `name* family w h …` with another, whose identifier
is taken to be `h`. -/
def single (name : String) (f : (P : XMSS) → ((M : Bytes) → Option (PLift (P.fits M.length))) → List Value →
    Option (List Value)) : List Op := [
  (name, fun
    | .int (.ofNat oid) :: args => match XMSS.registry.attach.find? (·.1.OID.toNat = oid) with
      | some ⟨P, hP⟩ => f P (fits? ⟨P.toFunctions, XMSS.short P hP⟩) args
      | none => some [.fail]
    | _ => none),
  on (name ++ "*") fun P => fun
    | .int (.ofNat h) :: args => if hh : _ then f {P.1 with h, OID := .ofNat 32 h, height := hh} (fits? P) args else none
    | _ => none]

def multi (name : String) (f : (P : XMSSMT) → ((M : Bytes) → Option (PLift (P.fits M.length))) → List Value →
    Option (List Value)) : List Op := [
  (name, fun
    | .int (.ofNat oid) :: args => match XMSSMT.registry.attach.find? (·.1.OID.toNat = oid) with
      | some ⟨P, hP⟩ => f P (fits? ⟨P.toFunctions, XMSSMT.short P hP⟩) args
      | none => some [.fail]
    | _ => none),
  on (name ++ "*") fun P => fun
    | .int (.ofNat h) :: .int (.ofNat d) :: args =>
      if hh : _ then f {P.1 with h, d, OID := .ofNat 32 h, layers := hh} (fits? P) args else none
    | _ => none]

theorem XMSS.selected {PK} : ∀ P ∈ XMSS.select XMSS.registry PK, P ∈ XMSS.registry := fun _ e => by
  unfold XMSS.select at e; split at e; cases e; exact List.mem_of_find?_eq_some e
theorem XMSSMT.selected {PK} : ∀ P ∈ XMSSMT.select XMSSMT.registry PK, P ∈ XMSSMT.registry := fun _ e => by
  unfold XMSSMT.select at e; split at e; cases e; exact List.mem_of_find?_eq_some e

instance (A : Address) : Decidable A.IsOTS := by unfold Address.IsOTS; infer_instance
instance (A : Address) : Decidable A.IsLTree := by unfold Address.IsLTree; infer_instance
instance (A : Address) : Decidable A.IsHashTree := by unfold Address.IsHashTree; infer_instance
instance (A : Address) : Decidable A.IsSingleTree := by unfold Address.IsSingleTree; infer_instance
instance [WOTS] (x) : Decidable (WOTS.PermittedMessages x) := by unfold WOTS.PermittedMessages; infer_instance
instance [WOTS] (S SEED) : Decidable (PermittedSeed S SEED) := by unfold PermittedSeed; infer_instance
instance (x) : Decidable (PermittedIndices x) := by unfold PermittedIndices; infer_instance
instance (x) : Decidable (PrivateUse x) := by unfold PrivateUse; infer_instance
instance (x) : Decidable (PermittedIdentifier x) := by unfold PermittedIdentifier; infer_instance
instance (x) : Decidable (XMSS.PermittedSupport x) := by unfold XMSS.PermittedSupport; infer_instance
instance (x) : Decidable (XMSSMT.PermittedSupport x) := by unfold XMSSMT.PermittedSupport; infer_instance
instance (w) : Decidable (RecommendedWinternitz w) := by unfold RecommendedWinternitz; infer_instance
instance (x y) : Decidable (RecommendedIdentifier x y) := by unfold RecommendedIdentifier; infer_instance
instance (x y) : Decidable (PermittedPostQuantum x y) := by unfold PermittedPostQuantum; infer_instance

def signed? : List Value → Option (List (Nat × Bytes))
  | [] => some []
  | .int (.ofNat idx) :: .bytes M :: rest => do (idx, M) :: (← signed? rest)
  | _ => none

/-- The verdict of two verifiers that agree. -/
def both (a b : Bool) : Option (List Value) := if a = b then verdict a else none

def ops : List Op :=
  notation' ++ parts ++
  single "XMSS_keyGen" (fun _ _ => XMSS.keyGen) ++ single "XMSS_sign" (fun _ => XMSS.sign) ++
  single "XMSS_verify" (fun _ => XMSS.verify) ++
  single "XMSS.derived" (fun _ => XMSS.derived) ++ multi "XMSSMT.derived" (fun _ => XMSSMT.derived) ++
  multi "XMSSMT_keyGen" (fun _ _ => XMSSMT.keyGen) ++ multi "XMSSMT_sign" (fun _ => XMSSMT.sign) ++
  multi "XMSSMT_verify" (fun _ => XMSSMT.verify) ++ multi "XMSSMT_draws" (fun _ _ => XMSSMT.draws) ++ [
  ("first", fun
    | [.int (.ofNat k), .bytes s, .bytes prf, .bytes seed, .bytes root, .bytes m] => do
      let P ← family? k 16
      let hM ← fits? P m
      let _ := P.1
      let seed ← vector? n seed
      firstSignature (derived k (h := 0) (← vector? n s) seed .zero 0) (← vector? n prf) (← vector? n root) seed m hM.down
    | _ => none),
  ("XMSS.verify", fun
    | [.bytes sig, .bytes m, .bytes pk] =>
      if h : _ then both (Standards.Rfc8391.XMSS.verify _ sig m pk (XMSS.short · · _ h))
        (XMSS.verifySelected _ sig m pk fun P e => XMSS.short P (XMSS.selected P e) _ h) else none
    | _ => none),
  ("XMSSMT.verify", fun
    | [.bytes sig, .bytes m, .bytes pk] =>
      if h : _ then both (Standards.Rfc8391.XMSSMT.verify _ sig m pk (XMSSMT.short · · _ h))
        (XMSSMT.verifySelected _ sig m pk fun P e => XMSSMT.short P (XMSSMT.selected P e) _ h) else none
    | _ => none),
  ("XMSS.select", fun | [.bytes pk] => orFail (fun P => [.int P.OID.toNat]) (XMSS.select XMSS.registry pk) | _ => none),
  ("XMSSMT.select", fun
    | [.bytes pk] => orFail (fun P => [.int P.OID.toNat]) (XMSSMT.select XMSSMT.registry pk)
    | _ => none),
  ("WOTS.required", fun | [] => WOTS.required.map fun P => Value.bytes (P.F 0 0) | _ => none),
  ("XMSS.required", fun | [] => XMSS.required.map (Value.int ·.OID.toNat) | _ => none),
  ("XMSSMT.required", fun | [] => XMSSMT.required.map (Value.int ·.OID.toNat) | _ => none),
  ("PermittedSupport", fun x => do
    let x ← x.mapM fun | .int (.ofNat y) => bits? 32 y | _ => none
    some [.bits [XMSS.PermittedSupport x, XMSSMT.PermittedSupport x]]),
  ("recommendedDefault", fun
    | [] => some [.int XMSS.recommendedDefault.OID.toNat, .int XMSSMT.recommendedDefault.OID.toNat]
    | _ => none),
  ("identifier", fun
    | [.int (.ofNat x)] => do let x ← bits? 32 x; verdict (PrivateUse x) ++ verdict (PermittedIdentifier x)
    | _ => none),
  ("RecommendedIdentifier", fun
    | .int (.ofNat x) :: assigned => do
      verdict (RecommendedIdentifier (← assigned.mapM fun | .int (.ofNat y) => bits? 32 y | _ => none) (← bits? 32 x))
    | _ => none),
  ("address", fun
    | [.bytes a] => do let a ← address? a; some [.bits [a.IsOTS, a.IsLTree, a.IsHashTree, a.IsSingleTree]]
    | _ => none),
  on "WOTS.PermittedMessages" fun ⟨_, _⟩ signed => do
    verdict (WOTS.PermittedMessages (← signed.mapM fun | .bytes M => vector? n M | _ => none)),
  ("RecommendedWinternitz", fun | [.int (.ofNat w)] => verdict (RecommendedWinternitz w) | _ => none),
  ("PermittedPostQuantum", fun
    | [.int (.ofNat n), .int (.ofNat classical)] => verdict (PermittedPostQuantum n classical)
    | _ => none),
  -- On the ℓ bytes 0, 1, … modulo 251: F(0, 0) of the parameter set, the number of strings, and the last one
  ("WOTS.parse", fun
    | [.int (.ofNat type), .int (.ofNat ℓ)] => do
      orFail (fun ⟨P, x⟩ => [.bytes (P.F 0 0), .int x.size] ++ x.back?.toList.map fun s : 𝔹 P.n => .bytes s)
        (WOTS.parse WOTS.registry (← bits? 32 type) ((List.range ℓ).map fun i => .ofNat 8 (i % 251)))
    | _ => none),
  on "PermittedSeed" fun ⟨_, _⟩ => fun
    | [.bytes S, .bytes seed] => do verdict (PermittedSeed (← vector? n S) (← vector? n seed))
    | _ => none,
  ("PermittedIndices", fun signed => do verdict (PermittedIndices (← signed? signed))),
  -- n, w, len and F(0, 0) of a registered parameter set, with h, d and the length of a signature
  ("WOTSP", fun
    | [.int (.ofNat oid)] => some <| orFail (fun P => [.int P.n, .int P.w, .int (@len P), .bytes (P.F 0 0)])
      (WOTS.registry.lookup (.ofNat 32 oid))
    | _ => none)] ++
  single "XMSS" (fun P _ _ => some [.int n, .int w, .int len, .bytes (F 0 0), .int P.h,
    .int (0 : XMSS.Signature).size]) ++
  multi "XMSSMT" (fun P _ _ => some [.int n, .int w, .int len, .bytes (F 0 0), .int P.h, .int P.d,
    .int (0 : XMSSMT.Signature).size])

end Run.Rfc8391
