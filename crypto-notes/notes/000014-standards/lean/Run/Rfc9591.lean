import Run.Rfc8017
import Standards.Rfc9591

/-! The name of an operation begins with the ciphersuite. Elements are written as their encodings, and the identity
as `fail`. Scalars are read as encodings or numbers. A list of commitments, shares or binding factors is written
member by member, and if it is not the last argument, its length comes first. -/
namespace Run.Rfc9591
open Standards Standards.Rfc9591 Run.Rfc8017

variable (G : Ciphersuite)

def element : Value → Option G.Element
  | .bytes x => do G.DeserializeElement (← vector? _ x)
  | .fail => some G.Identity
  | _ => none

def scalar : Value → Option G.Scalar
  | .bytes x => do G.DeserializeScalar (← vector? _ x)
  | .int (.ofNat x) => GF.ofNat? _ x
  | _ => none

def nonzero (x : Value) : Option G.NonZeroScalar := do
  let x ← scalar G x
  if h : x = 0 then none else some ⟨x, h⟩

def groups {α : Type} (n : Nat) (f : List Value → Option α) (x : List Value) : Option (List α) :=
  if x.length % n = 0 then (List.range (x.length / n)).mapM fun i => f ((x.drop (n * i)).take n) else none

def triples : List Value → Option (List (Commitment G)) :=
  groups 3 fun | [i, D, E] => do some (← nonzero G i, ← element G D, ← element G E) | _ => none

def commitments (x : List Value) : Option (CommitmentList G) := do
  let L ← triples G x
  if h : Ascending G L then some ⟨L, h⟩ else none

def pairs : List Value → Option (List (Share G)) :=
  groups 2 fun | [i, y] => do some (← nonzero G i, ← scalar G y) | _ => none

def outElement (A : G.Element) : Value := octets (G.SerializeElement A)
def outScalar (s : G.Scalar) : Value := .bytes (G.SerializeScalar s)
def outPairs (L : List (Share G)) : List Value := L.flatMap fun (i, y) => [.int i.val.val, outScalar G y]
def truth (b : Option Bool) : Value := b.elim .fail fun b => bool b

def suite (name : String) : List Op :=
  let (E, S) := (outElement G, outScalar G)
  List.map (fun ((s, f) : Op) => (name ++ "-" ++ s, f)) [
  ("sizes", fun | [] => some [.int G.Order, .int G.Ne, .int G.Ns, .int G.digestLength, .int (l G)] | _ => none),
  ("group", fun
    | [A, B, k] => do
      let (A, B, k) := (← element G A, ← element G B, ← scalar G k)
      some [E (A + B), E (A - B), E (-A), E (G.ScalarMult A k), E (G.ScalarBaseMult k), bool (A == B), bool (A + B - B == A)]
    | _ => none),
  ("element", fun | [.bytes x] => do some [octets ((G.DeserializeElement (← vector? _ x)).bind G.SerializeElement),
      bool (G.DeserializeElement (← vector? _ x)).isSome] | _ => none),
  ("scalar", fun
    | [.bytes x] => do some ((G.DeserializeScalar (← vector? _ x)).elim [.fail] fun s => [.int s.val, S s])
    | _ => none),
  ("H1", fun | [.bytes m] => some [(G.H1 m).elim .fail S] | _ => none),
  ("hashes", fun
    | [.bytes m] => some ([G.H1 m, G.H2 m, G.H3 m].map (·.elim .fail S) ++ [octets (G.H4 m), octets (G.H5 m)])
    | _ => none),
  ("nonce", fun | [s, r] => do some [(nonce_generate G (← scalar G s) (← rbg 32 r)).elim .fail S] | _ => none),
  ("interpolate", fun
    | x :: L => do some [(derive_interpolating_value G (← L.mapM (nonzero G)) (← nonzero G x)).elim .fail S]
    | _ => none),
  ("ascending", fun L => do some [bool (Ascending G (← triples G L))]),
  ("list", fun L => do
    let L ← commitments G L
    some ((encode_group_commitment_list G L).elim .fail .bytes ::
      (participants_from_commitment_list G L).map (.int ·.val.val))),
  ("factor", fun
    | i :: L => do some [(binding_factor_for_participant G (← pairs G L) (← nonzero G i)).elim .fail S]
    | _ => none),
  ("factors", fun
    | PK :: .bytes msg :: L => do
      some ((compute_binding_factors G (← element G PK) (← commitments G L) msg).elim [.fail] (outPairs G))
    | _ => none),
  -- The refusal is written 0 here, since `fail` is the identity.
  ("group-commitment", fun
    | .int (.ofNat n) :: x => do
      some [(compute_group_commitment G (← commitments G (x.take (3 * n))) (← pairs G (x.drop (3 * n)))).elim (.int 0) E]
    | _ => none),
  ("challenge", fun
    | [R, PK, .bytes msg] => do some [(compute_challenge G (← element G R) (← element G PK) msg).elim .fail S]
    | _ => none),
  ("participants", fun x => do
    let [min, num, max] ← nats x | none
    some [bool (Threshold G min max), bool (Selection min num max)]),
  ("commit", fun
    | [s, r, r'] => do
      some ((commit G (← scalar G s) (← rbg 32 r) (← rbg 32 r')).elim [.fail] fun ((d, e), (D, E')) => [S d, S e, E D, E E'])
    | _ => none),
  ("validate", fun
    | i :: D :: E' :: L => do
      let L ← groups 3 (fun
        | [.bytes a, .bytes b, .bytes c] => do some (← vector? _ a, ← vector? _ b, ← vector? _ c)
        | _ => none) L
      some ((validateCommitmentList G (← nonzero G i) (← element G D, ← element G E') L).elim [.fail] fun L =>
        L.val.flatMap fun (i, D, E') => [.int i.val.val, E D, E E'])
    | _ => none),
  ("sign", fun
    | i :: sk :: PK :: d :: e :: .bytes msg :: L => do
      some [(sign G (← nonzero G i) (← scalar G sk) (← element G PK) (← scalar G d, ← scalar G e) msg
        (← commitments G L)).elim .fail S]
    | _ => none),
  ("shares", fun x => do
    let x ← x.mapM fun | .bytes b => vector? G.Ns b | _ => none
    some ((validateShares G (first x.length x)).elim [.fail] (·.toList.map (.int ·.val)))),
  ("aggregate", fun
    | PK :: .bytes msg :: .int (.ofNat n) :: x => do
      let L ← commitments G (x.take (3 * n))
      let shares ← (x.drop (3 * n)).mapM (scalar G)
      let sig := aggregate G L msg (← element G PK) (first shares.length shares)
      some (sig.elim [.fail] fun (R, z) => [E R, S z, octets (encodeSignature G (R, z))])
    | _ => none),
  ("release", fun
    | PK :: .bytes msg :: .int (.ofNat n) :: x => do
      let L ← commitments G (x.take (3 * n))
      let shares ← (x.drop (3 * n)).mapM (scalar G)
      let sig := recommendedRelease G (prime_order_verify G) L msg (← element G PK) (first shares.length shares)
      some (sig.elim [.fail] fun (R, z) => [E R, S z])
    | _ => none),
  ("verify-share", fun
    | i :: PKi :: D :: E' :: z :: PK :: .bytes msg :: L => do
      some [truth (verify_signature_share G (← nonzero G i) (← element G PKi) (← element G D, ← element G E')
        (← scalar G z) (← commitments G L) (← element G PK) msg)]
    | _ => none),
  ("prime-order-sign", fun
    | [.bytes msg, sk, r] => do
      some [octets ((prime_order_sign G msg (← scalar G sk) (← scalar G r)).bind (encodeSignature G))]
    | _ => none),
  ("prime-order-verify", fun
    | [.bytes msg, .bytes sig, PK] => do
      let PK ← element G PK
      some [truth ((decodeSignature G (← vector? _ sig)).bind (prime_order_verify G msg · PK))]
    | [.bytes msg, R, z, PK] => do some [truth (prime_order_verify G msg (← element G R, ← scalar G z) (← element G PK))]
    | _ => none),
  ("keygen", fun
    | .int (.ofNat max) :: .int (.ofNat min) :: s :: coefficients => do
      if h : Threshold G min max then
        let (shares, PK, C) := trusted_dealer_keygen G max min (← scalar G s) (← vector? _ (← coefficients.mapM (scalar G)))
        some (outPairs G shares ++ E PK :: C.toList.map E)
      else none
    | _ => none),
  ("evaluate", fun | x :: L => do some [S (polynomial_evaluate G (← scalar G x) (← L.mapM (scalar G)))] | _ => none),
  ("combine", fun
    | .int (.ofNat min) :: L => do some [(secret_share_combine G min (← pairs G L)).elim .fail S]
    | _ => none),
  ("vss-verify", fun
    | i :: y :: C => do
      let C ← C.mapM (element G)
      some [bool (vss_verify G C.length (← nonzero G i, ← scalar G y) (first _ C))]
    | _ => none),
  ("PermittedIdentifiers", fun
    | .int (.ofNat max) :: L => do
      let L ← L.mapM (nonzero G)
      some [@bool (PermittedIdentifiers G max L) (by unfold PermittedIdentifiers; infer_instance)]
    | _ => none),
  ("PermittedNonces", fun x => do
    let L ← groups 2 (fun | [d, e] => do some (← scalar G d, ← scalar G e) | _ => none) x
    some [@bool (PermittedNonces G L) (by unfold PermittedNonces; infer_instance)]),
  -- The elements are given by their logarithms, and the group info comes last.
  ("PermittedKeys", fun
    | i :: PK_i :: PK :: info => do
      let PK_i :: PK :: PK' :: keys := (← (PK_i :: PK :: info).mapM (scalar G)).map G.ScalarBaseMult | none
      let i ← nonzero G i
      some [@bool (PermittedKeys G (PK', first keys.length keys) i PK_i PK) (by unfold PermittedKeys; infer_instance)]
    | _ => none),
  -- Likewise, and the commitment of the participant comes first.
  ("PermittedShare", fun
    | .int (.ofNat min) :: i :: y :: C => do
      let C :: views ← groups min (fun c => do vector? min ((← c.mapM (scalar G)).map G.ScalarBaseMult)) C | none
      let share := (← nonzero G i, ← scalar G y)
      some [@bool (PermittedShare G min share C views) (by unfold PermittedShare; infer_instance)]
    | _ => none),
  -- Likewise, after the coefficients.
  ("PermittedGroupInfo", fun
    | .int (.ofNat min) :: x => do
      let f ← vector? min (← (x.take min).mapM (scalar G))
      let PK :: keys := (← (x.drop min).mapM (scalar G)).map G.ScalarBaseMult | none
      some [@bool (PermittedGroupInfo G _ min f (PK, first keys.length keys)) (by unfold PermittedGroupInfo; infer_instance)]
    | _ => none),
  ("PermittedPoints", fun
    | .int (.ofNat min) :: x => do
      let (f, L) := (← vector? min (← (x.take min).mapM (scalar G)), ← pairs G (x.drop min))
      some [@bool (PermittedPoints G min f L) (by unfold PermittedPoints; infer_instance)]
    | _ => none),
  ("commitment", fun
    | [D, E'] => do
      some ((encodeCommitment G (← element G D, ← element G E')).elim [.fail] fun (D, E') => [.bytes D, .bytes E'])
    | _ => none),
  ("validate-commitment", fun
    | [.bytes D, .bytes E'] => do
      some ((validateCommitment G (← vector? _ D, ← vector? _ E')).elim [.fail] fun (D, E') => [E D, E E'])
    | _ => none),
  ("PermittedList", fun
    | .int (.ofNat min) :: .int (.ofNat max) :: L => do
      let L ← commitments G L
      some [@bool (PermittedList G min max L) (by unfold PermittedList PermittedIdentifiers; infer_instance)]
    | _ => none),
  ("PermittedCommitment", fun
    | i :: D :: E' :: L => do
      let (i, comm, L) := (← nonzero G i, (← element G D, ← element G E'), ← commitments G L)
      some [@bool (PermittedCommitment G i comm L) (by unfold PermittedCommitment; infer_instance)]
    | _ => none),
  ("PermittedNonce", fun
    | i :: d :: e :: L => do
      let (i, nonce, L) := (← nonzero G i, (← scalar G d, ← scalar G e), ← commitments G L)
      some [@bool (PermittedNonce G i nonce L) (by unfold PermittedNonce PermittedCommitment; infer_instance)]
    | _ => none),
  -- After the list come the key and the share of each member.
  ("misbehaving", fun
    | PK :: .bytes msg :: .int (.ofNat n) :: x => do
      let L ← commitments G (x.take (3 * n))
      let given ← groups 2 (fun | [PK_i, z] => do some (← element G PK_i, ← scalar G z) | _ => none) (x.drop (3 * n))
      let entry i := (((participants_from_commitment_list G L).zip given).find? (·.1 = i)).elim (G.Identity, 0) (·.2)
      some ((misbehaving G (entry · |>.1) (entry · |>.2) L (← element G PK) msg).elim [.fail] fun L =>
        .int L.length :: L.map (.int ·.val.val))
    | _ => none),
  ("group-info", fun
    | .int (.ofNat max) :: C => do
      let C ← C.mapM (element G)
      if h : Threshold G C.length max then
        let (PK, keys) := derive_group_info G max C.length (first _ C)
        some (E PK :: keys.toList.map E)
      else none
    | _ => none),
  ("rejection", fun x => do
    let x ← x.mapM (rbg G.Ns)
    some [(← rejectionSampling G (x[·]?.join)).elim .fail S]),
  ("without-rejection", fun
    | [.int (.ofNat b), .int (.ofNat x)] => some [if h : _ then S (withoutRejection G b (.ofNat b x) h) else .fail]
    | _ => none),
  ("wide", fun | [x] => do some [(wideReduction G (← rbg _ x)).elim .fail S] | _ => none)]

def ops : List Op :=
  suite Ed25519.suite "Ed25519" ++ suite ristretto255.suite "ristretto255" ++ suite Ed448.suite "Ed448" ++
  suite P256.suite "P-256" ++ suite secp256k1.suite "secp256k1" ++ [
  ("Ed25519-verify", fun
    | [.bytes msg, .bytes sig, .bytes PK] => do
      if h : _ then some [bool (Ed25519.verify msg (← vector? _ sig) (← vector? _ PK) h)] else none
    | _ => none),
  ("Ed448-verify", fun
    | [.bytes msg, .bytes sig, .bytes PK] => do some [bool (Ed448.verify msg (← vector? _ sig) (← vector? _ PK))]
    | _ => none),
  ("recommendedSuite", fun | [.bytes m] => some [octets (recommendedSuite.H4 m)] | _ => none),
  ("WithinBound", fun
    | [.int (.ofNat n)] => some [@bool (WithinBound n) (by unfold WithinBound; infer_instance)]
    | _ => none),
  ("PermittedContextString", fun
    | [.bytes s] => some [@bool (PermittedContextString s) (by unfold PermittedContextString; infer_instance)]
    | _ => none),
  ("recommendedPreHash", fun
    | [.bytes pre, .bytes m] => some [octets (recommendedPreHash ristretto255.H ristretto255.contextString pre m),
      @bool (RecommendedPrefix pre) (by unfold RecommendedPrefix; infer_instance)]
    | _ => none),
  ("close", fun | [.int (.ofNat p), .int (.ofNat b)] => some [bool (CloseToPower p b)] | _ => none)]

end Run.Rfc9591
