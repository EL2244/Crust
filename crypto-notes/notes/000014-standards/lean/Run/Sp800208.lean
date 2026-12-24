import Run.Rfc8391
import Run.Rfc8554
import Standards.Sp800208

/-! The operations on LMS and HSS have the forms of those for RFC 8554, and refuse parameter sets that section 4 does
not allow together. A hash function or family is a number from 1 to 4, in the order of the text. `name OID …` runs
with a parameter set of the tables, and `name* family h …` or `name* family h d …` with another, whose identifier
is taken to be `h`. -/
namespace Run.Sp800208
open Standards Standards.Sp800208
open Standards.Rfc8391 hiding XMSS XMSSMT PrivateKey XMSS_keyGen getIdx
open Run.Rfc8391 (one many verdict orFail fin? address? height)
open Run.Rfc8554 (random? levels? randomizer state tree? edits)

def hashes : List HashFunction := [.SHA256, .SHA256_192, .SHAKE256_256, .SHAKE256_192]

def level? (H : HashFunction) : List Value → Option (Level H)
  | .int lms :: .int ots :: _ => do
    let ⟨Q, hQ⟩ ← H.tables.2.attach.find? (·.1.type.val = lms)
    let ⟨P, hP⟩ ← H.tables.1.attach.find? (·.1.type.val = ots)
    some ⟨⟨Q, P⟩, hP, hQ⟩
  | _ => none

def seeds (m : Nat) : List Value → Seeds m
  | [SEED, I] => ⟨(random? 16 I).join, (random? m SEED).join⟩
  | _ => ⟨none, none⟩

def lms : List Op := [
  ("T192", fun | [.bytes X] => if h : _ then one (T192 X h) else none | _ => none),
  ("hash", fun
    | [.int (.ofNat k), .bytes M] => do
      let H := (← hashes[k - 1]?).hash
      if h : _ then [Value.int H.B, .int H.max] ++ one (H M h) else none
    | _ => none),
  ("tables", fun
    | [.int (.ofNat k)] => do
      let (a, b) := (← hashes[k - 1]?).tables
      a.map (Value.int ·.type) ++ b.map (Value.int ·.type)
    | _ => none),
  ("LMS.keyPair", fun args => some <| orFail id <| hashes.findSome? fun H => do
    let (prv, pub) ← LMS.generate (← level? H args) (seeds _ (args.drop 2))
    some [.bytes pub, .int prv.q]),
  ("LMS.verify", edits @LMS.verify),
  ("HSS.verify", edits @HSS.verify),
  ("HSS.generateKeyPair", fun
    | .int (.ofNat L) :: args => do
      let (each, C) ← levels? L 4 args
      some <| orFail id <| hashes.findSome? fun H => do
        let P ← each.mapM (level? H)
        if h : _ then
          let (pub, sk) ← HSS.generateKeyPair P (fun i => seeds _ (each[i].drop 2)) (randomizer C) h
          some (.bytes pub :: state sk)
        else none
    | _ => none),
  ("HSS.sign", fun
    | .int (.ofNat L) :: args => do
      let (each, .bytes M :: C) ← levels? L 9 args | none
      let prv ← each.mapM fun
        | lms :: ots :: SEED :: I :: .int (.ofNat q) :: _ => do
          let P ← hashes.findSome? fun H => (level? H [lms, ots]).map (·.toLevel)
          some (⟨P, ← @tree? P.lms P.ots SEED I q⟩ : Standards.Rfc8554.HSS.Prv)
        | _ => none
      let column (k : Nat) := each.mapM fun args => match args[k]? with | some (.bytes x) => some x | _ => none
      if h : _ ∧ _ then
        orFail (fun (S, sk) => .bytes S :: state sk)
          (HSS.sign ⟨prv, ← column 5, (← column 6).pop, h.1⟩ M (fun i => seeds _ (each[i].drop 7)) (randomizer C) h.2)
      else none
    | _ => none),
  ("HSS.External.publicKey", fun | [.bytes a] => some [.bytes (HSS.External.publicKey a)] | _ => none),
  ("HSS.External.signature", fun
    | [.bytes a, .bytes b, .bytes c] => some [.bytes (HSS.External.signature a b c)]
    | _ => none)]

abbrev Short (P : Family) := ∀ ℓ < 2 ^ 32, P.fits ℓ
abbrev Fits (P : Family) := (M : Bytes) → Option (PLift (P.fits M.length))

def families : List {P // Short P} := [
  ⟨SHA2_256, fun _ _ => by simp [fits]; omega⟩, ⟨SHA2_192, fun _ _ => by simp [fits]; omega⟩,
  ⟨SHAKE256_256, fun _ _ => trivial⟩, ⟨SHAKE256_192, fun _ _ => trivial⟩]

def fits? {P : Family} (h : Short P) : Fits P := Run.Rfc8391.fits? ⟨P.toFunctions, h⟩

def on (name : String) (f : (P : Family) → Fits P → List Value → Option (List Value)) : Op :=
  (name, fun
    | .int (.ofNat k) :: args => do let ⟨P, h⟩ ← families[k - 1]?; f P (fits? h) args
    | _ => none)

def parts : List Op := [
  on "F" fun _ _ => fun | [.bytes k, .bytes m] => do one (F (← vector? _ k) (← vector? _ m)) | _ => none,
  on "H" fun _ _ => fun | [.bytes k, .bytes m] => do one (H (← vector? _ k) (← vector? _ m)) | _ => none,
  on "PRF" fun _ _ => fun | [.bytes k, .bytes m] => do one (PRF (← vector? _ k) (← vector? _ m)) | _ => none,
  on "PRFkeygen" fun _ _ => fun
    | [.bytes k, .bytes m] => do one (PRFkeygen (← vector? _ k) (← vector? _ m))
    | _ => none,
  on "H_msg" fun _ fits? => fun
    | [.bytes k, .bytes m] => do let h ← fits? m; one (H_msg (← vector? _ k) m h.down)
    | _ => none,
  on "wots_sk" fun _ _ => fun
    | [.int (.ofNat k), .bytes S, .bytes SEED, .bytes a, .int (.ofNat i)] => height k do
      many (wots_sk (k := k) (← vector? n S) (← vector? n SEED) (← address? a) (← fin? _ i))
    | _ => none,
  on "first" fun _ fits? => fun
    | [.bytes S, .bytes prf, .bytes SEED, .bytes root, .bytes M] => height 1 do
      let (SEED, hM) := (← vector? n SEED, ← fits? M)
      Run.Rfc8391.firstSignature (wots_sk (k := 1) (← vector? n S) SEED .zero 0) (← vector? n prf) (← vector? n root)
        SEED M hM.down
    | _ => none,
  ("WOTSP", fun
    | [.int (.ofNat oid)] => some <| orFail (fun P => [.int P.n, .int P.w, .int (@len P), .bytes (P.F 0 0)])
      (Table9.lookup (.ofNat 32 oid))
    | _ => none)]

theorem singles_short : ∀ P ∈ XMSS.approved, Short P.toFamily := by
  simp only [XMSS.approved, Table10, Table12, Table14, Table16, Short, fits, List.cons_append, List.nil_append,
    List.forall_mem_cons]
  and_intros <;> intros <;> first | omega | trivial | contradiction
theorem multis_short : ∀ P ∈ XMSSMT.approved, Short P.toFamily := by
  simp only [XMSSMT.approved, Table11, Table13, Table15, Table17, Short, fits, List.cons_append, List.nil_append,
    List.forall_mem_cons]
  and_intros <;> intros <;> first | omega | trivial | contradiction

def single (name : String) (f : (P : XMSS) → Fits P.toFamily → List Value → Option (List Value)) : List Op := [
  (name, fun
    | .int (.ofNat oid) :: args => match XMSS.approved.attach.find? (·.1.OID.toNat = oid) with
      | some ⟨P, hP⟩ => f P (fits? (singles_short P hP)) args
      | none => some [.fail]
    | _ => none),
  on (name ++ "*") fun P fits? => fun
    | .int (.ofNat h) :: args =>
      if hh : _ then f {P with h, OID := .ofNat 32 h, height := hh} fits? args else none
    | _ => none]

def multi (name : String) (f : (P : XMSSMT) → Fits P.toFamily → List Value → Option (List Value)) : List Op := [
  (name, fun
    | .int (.ofNat oid) :: args => match XMSSMT.approved.attach.find? (·.1.OID.toNat = oid) with
      | some ⟨P, hP⟩ => f P (fits? (multis_short P hP)) args
      | none => some [.fail]
    | _ => none),
  on (name ++ "*") fun P fits? => fun
    | .int (.ofNat h) :: .int (.ofNat d) :: args =>
      if hh : _ then f {P with h, d, OID := .ofNat 32 h, layers := hh} fits? args else none
    | _ => none]

section
variable [P : XMSSMT]

/-- A key from `t`, `idx`, `S_XMSS`, `SK_PRF`, `root` and `SEED`. -/
def key? (L : Fin P.d) : List Value → Option (PrivateKey L)
  | [.int (.ofNat t), .int (.ofNat idx), .bytes S, .bytes prf, .bytes root, .bytes SEED] => do
    let (t, SEED) := (← fin? _ t, ← vector? n SEED)
    some ⟨⟨idx, wots_sk (← vector? n S) SEED (address L t), ← vector? n prf, ← vector? n root, SEED⟩, t⟩
  | _ => none

def key {L : Fin P.d} (SK : PrivateKey L) : List Value :=
  [.int SK.t, .int SK.idx, .bytes (SK.wots_sk 0)[0]!, .bytes SK.SK_PRF, .bytes SK.root, .bytes SK.SEED]

def table? : List Value → Option (List (Nat × Signature))
  | [] => some []
  | .int (.ofNat t) :: .bytes Sig :: rest => do (t, ← vector? _ Sig) :: (← table? rest)
  | _ => none

def two (f : [TwoLayers] → Option (List Value)) : Option (List Value) :=
  if h : _ then have : TwoLayers := ⟨h⟩; f else none
end

instance (x) : Decidable (XMSS.Conforms x) := by unfold XMSS.Conforms; infer_instance
instance (x) : Decidable (XMSSMT.Conforms x) := by unfold XMSSMT.Conforms; infer_instance
instance (x) : Decidable (Sp800208.PermittedIndices x) := by unfold Sp800208.PermittedIndices; infer_instance
instance (x y) : Decidable (PermittedStrength x y) := by unfold PermittedStrength; infer_instance
instance (x) : Decidable (PermittedSeparate x) := by unfold PermittedSeparate; infer_instance
instance (x) : Decidable (RecommendedOrder x) := by unfold RecommendedOrder; infer_instance
instance (x) : Decidable (PermittedOrder x) := by unfold PermittedOrder; infer_instance
instance (x) : Decidable (PermittedRoots x) := by unfold PermittedRoots; infer_instance
instance [XMSSMT] (x) : Decidable (PermittedTop x) := by unfold PermittedTop; infer_instance
instance (p : HashFunction → Prop) [DecidablePred p] : Decidable (∃ H, p H) :=
  decidable_of_iff (∃ H ∈ hashes, p H) ⟨fun ⟨H, _, h⟩ => ⟨H, h⟩, fun ⟨H, h⟩ => ⟨H, by cases H <;> simp [hashes], h⟩⟩
instance (x y) : Decidable (HSS.External.PermittedKeys x y) := by unfold HSS.External.PermittedKeys; infer_instance

def bytes (x : List Value) : Option (List Bytes) := x.mapM fun | .bytes s => some s | _ => none
def numbers (x : List Value) : Option (List Nat) := x.mapM fun | .int (.ofNat i) => some i | _ => none

def strings : List Op := [
  ("strength", fun | [.int (.ofNat n)] => some [.int I.strength, .int (strength n)] | _ => none),
  ("PermittedStrength", fun | [.int (.ofNat a), .int (.ofNat b)] => verdict (PermittedStrength a b) | _ => none),
  ("PermittedSeparate", fun x => do verdict (PermittedSeparate (← bytes x))),
  ("Order", fun x => do let x ← numbers x; some [.bits [PermittedOrder x, RecommendedOrder x]]),
  ("xmss", fun
    | [.int (.ofNat k)] => do
      let (a, b, c) := (← hashes[k - 1]?).xmss
      .bytes (bytesBE (n := 4) a) :: b.map (Value.int ·.OID.toNat) ++ c.map (Value.int ·.OID.toNat)
    | _ => none),
  ("WOTS.extended", fun | [] => WOTS.extended.map (Value.int ·.1.toNat) | _ => none),
  ("XMSS.extended", fun | [] => XMSS.extended.map (Value.int ·.OID.toNat) | _ => none),
  ("XMSSMT.extended", fun | [] => XMSSMT.extended.map (Value.int ·.OID.toNat) | _ => none),
  ("PermittedRoots", fun x => do verdict (PermittedRoots (← bytes x))),
  ("HSS.External.PermittedKeys", fun | [.bytes a, .bytes b] => verdict (HSS.External.PermittedKeys a b) | _ => none),
  ("Conforms", fun x => do
    let x := (← numbers x).map (BitVec.ofNat 32)
    some [.bits [XMSS.Conforms x, XMSSMT.Conforms x]]),
  ("PermittedIndices", fun x => do verdict (Sp800208.PermittedIndices (← numbers x))),
  ("XMSS.verify", fun
    | [.bytes sig, .bytes m, .bytes pk] =>
      if h : _ then verdict (XMSS.verify sig m pk (List.forall_mem_map.2 (singles_short · · _ h))) else none
    | _ => none),
  ("XMSSMT.verify", fun
    | [.bytes sig, .bytes m, .bytes pk] =>
      if h : _ then verdict (XMSSMT.verify sig m pk (List.forall_mem_map.2 (multis_short · · _ h))) else none
    | _ => none)]

def ops : List Op :=
  lms ++ parts ++ strings ++
  -- n, w, len, F(0, 0) and PRFkeygen(0, 0), with h, d and the length of a signature
  single "XMSS" (fun P _ _ => some [.int n, .int w, .int len, .bytes (F 0 0), .bytes (PRFkeygen 0 0), .int P.h,
    .int (0 : XMSS.Signature).size]) ++
  multi "XMSSMT" (fun P _ _ => some [.int n, .int w, .int len, .bytes (F 0 0), .bytes (PRFkeygen 0 0), .int P.h,
    .int P.d, .int (0 : XMSSMT.Signature).size]) ++
  single "XMSS_verify" (fun _ => Run.Rfc8391.XMSS.verify) ++
  multi "XMSSMT_verify" (fun _ => Run.Rfc8391.XMSSMT.verify) ++
  -- The key pair, and the signature on a message with the given index, if there is one.
  single "XMSS_keyGen" (fun _ fits? => fun
    | [S, prf, SEED] => do
      orFail (fun (SK, PK) => [.int SK.idx, .bytes PK]) (XMSS_keyGen (← random? n S) (← random? n prf) (← random? n SEED))
    | [S, prf, SEED, .int (.ofNat idx), .bytes M] => do
      let hM ← fits? M
      let some (SK, PK) := XMSS_keyGen (← random? n S) (← random? n prf) (← random? n SEED) | some [.fail]
      if hi : _ then some [.int SK.idx, .bytes PK, .bytes (XMSS_sign M {SK with idx} hM.down hi).2] else none
    | _ => none) ++
  multi "address" (fun _ _ => fun
    | [.int (.ofNat L), .int (.ofNat t)] => do
      let L ← fin? _ L
      orFail (fun t => one (address L t).bytes) (fin? _ t)
    | _ => none) ++
  multi "PermittedTop" (fun _ _ => fun
    | [.bytes PK_MT] => do verdict (PermittedTop (← vector? _ PK_MT))
    | _ => none) ++
  multi "XMSS'_keyGen" (fun _ _ => fun
    | [.int (.ofNat L), .int (.ofNat t), .bytes PK_MT, S, SEED, prf] => do
      let (L, PK_MT, SEED) := (← fin? _ L, ← vector? _ PK_MT, ← random? n SEED)
      orFail (fun (SK, PK) => key SK ++ one PK)
        (XMSS'_keyGen L (← fin? _ t) (fun _ => PK_MT) (← random? n S) (fun _ => SEED) (← random? n prf))
    | _ => none) ++
  multi "XMSS'_sign" (fun _ fits? => fun
    | .bytes M :: .int (.ofNat L) :: args => do
      let L ← fin? _ L
      let SK ← key? L args
      let hM ← fits? M
      if h : _ ∧ _ then let (SK, Sig) := XMSS'_sign M SK ⟨h.1, fun _ => hM.down⟩ h.2; key SK ++ one Sig
      else some [.fail]
    | _ => none) ++
  multi "parts" (fun _ _ => fun
    | [.bytes Sig] => do let Sig ← vector? _ Sig; .int (getIdx Sig) :: one (getSig Sig)
    | _ => none) ++
  -- After the strings of the top level come `S_XMSS`, `SK_PRF` and `skip` for t = 0, 1, …
  multi "External.keygen" (fun _ _ => fun
    | .int (.ofNat count) :: S :: SEED :: prf :: args => two do
      let draw (k t : Nat) := (args[3 * t + k]?.bind (random? n)).join
      let skip (t : Nat) := match args[3 * t + 2]? with | some (.int k) => k.toNat | _ => 0
      orFail (fun (PK, SigPK, SK) => one PK ++ SigPK.flatMap (fun (t, Sig) => .int t :: one Sig) ++ SK.flatMap key)
        (External.keygen count (← random? n S) (← random? n SEED) (← random? n prf) ⟨draw 0, draw 1, skip⟩)
    | _ => none) ++
  multi "External.sign" (fun _ fits? => fun
    | .bytes M :: args => two do
      let SK ← key? bottom (args.take 6)
      let hM ← fits? M
      let SigPK ← table? (args.drop 6)
      if hi : _ then orFail (fun r : PrivateKey bottom × _ => key r.1 ++ one r.2) (External.sign M SK SigPK hM.down hi)
      else none
    | _ => none)

end Run.Sp800208
