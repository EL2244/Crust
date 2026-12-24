import Run.Value
import Standards.Rfc8554.Requirements
import Standards.Rfc9858

/-! A parameter set is given by its typecode, an array of strings by their concatenation, and the result of a
verifier as 1 or 0. The one-time keys of a tree come from `SEED` and `I` by Appendix A. -/
namespace Run.Rfc8554
open Standards Standards.Rfc8554 LMOTS
open LMS (m h)

def random? (n : Nat) : Value → Option (RBG n)
  | .fail => some none
  | .bytes x => some <$> vector? n x
  | _ => none

def fin? (n x : Nat) : Option (Fin n) := if h : x < n then some ⟨x, h⟩ else none
def orFail {α : Type} (x : Option α) (f : α → List Value) : List Value := (x.map f).getD [.fail]
def one {a : Nat} (x : Vector Byte a) : List Value := [.bytes x]
def bit (b : Bool) : Value := .int b.toNat

def strings? (n k : Nat) (x : Bytes) : Option (Vector (Vector Byte n) k) := do
  let x ← vector? (k * n) x
  Vector.ofFnM fun i => vector? n (x.extract (n * i) (n * i + n))

/-- Runs a verifier on a key, a signature and a message, and again after each edit. An edit names one of the
three by 0, 1 or 2, and replaces `k` bytes from position `i` on by a string. -/
def edits (f : Bytes → Bytes → (M : Bytes) → M.length < limit → Bool) : List Value → Option (List Value)
  | .bytes pub :: .bytes S :: .bytes M :: rest =>
    let run (pub S M : Bytes) := if h : _ then some (bit (f pub S M h)) else none
    let rec go : List Value → Option (List Value)
      | [] => some []
      | .int (.ofNat which) :: .int (.ofNat i) :: .int (.ofNat k) :: .bytes new :: rest => do
        let edit (j : Nat) (x : Bytes) := if j = which then x.take i ++ new ++ x.drop (i + k) else x
        (← run (edit 0 pub) (edit 1 S) (edit 2 M)) :: (← go rest)
      | _ => none
    do (← run pub S M) :: (← go rest)
  | _ => none

instance (q) : Decidable (PermittedStandalone q) := by unfold PermittedStandalone; infer_instance
instance [LMS.ParameterSet] (x) : Decidable (LMS.PermittedSecret x) := by unfold LMS.PermittedSecret; infer_instance
instance (x) : Decidable (PrivateUse x) := by unfold PrivateUse; infer_instance
instance (x) : Decidable (PermittedIdentifier x) := by unfold PermittedIdentifier; infer_instance
instance (x) : Decidable (LMS.PermittedIdentifier x) := by unfold LMS.PermittedIdentifier; infer_instance
instance (x) : Decidable (PermittedUses x) := by unfold PermittedUses; infer_instance
instance (x) : Decidable (HSS.DistinctIdentifiers x) := by unfold HSS.DistinctIdentifiers; infer_instance
instance {L} (P Q : Vector _ L) : Decidable (HSS.PermittedLevels P Q) := by unfold HSS.PermittedLevels; infer_instance
instance (x) : Decidable (Unassigned x) := by unfold Unassigned; infer_instance
instance (x) : Decidable (LMS.Unassigned x) := by unfold LMS.Unassigned; infer_instance

def used? : List Value → Option (List (Vector Byte 16 × Fin (2 ^ 32)))
  | [] => some []
  | .bytes I :: .int (.ofNat q) :: rest => do (← vector? 16 I, ← fin? _ q) :: (← used? rest)
  | _ => none

def general : List Op := [
  ("LMOTS.PermittedUses", fun used => do some [bit (PermittedUses (← used? used))]),
  ("LMS.node_num", fun
    | [.int (.ofNat i), .int (.ofNat j)] => orFail (fin? _ j) fun j => [.int (LMS.node_num i j)]
    | _ => none),
  ("HSS.DistinctIdentifiers", fun I => do
    some [bit (HSS.DistinctIdentifiers (← I.mapM fun | .bytes I => vector? 16 I | _ => none))]),
  ("Unassigned", fun
    | [.int (.ofNat x)] => orFail (fin? _ x) fun x => [bit (Unassigned x), bit (LMS.Unassigned x)]
    | _ => none),
  ("identifier", fun
    | [.int (.ofNat x)] => orFail (fin? _ x) fun x =>
      [bit (PrivateUse x), bit (PermittedIdentifier x), bit (LMS.PermittedIdentifier x)]
    | _ => none),
  ("LMOTS.PermittedStandalone", fun
    | [.int (.ofNat q)] => orFail (fin? _ q) fun q => [bit (PermittedStandalone q)]
    | _ => none),
  ("u8str", fun | [.int (.ofNat X)] => some (if h : _ then one (u8str X h) else [.fail]) | _ => none),
  ("u16str", fun | [.int (.ofNat X)] => some (if h : _ then one (u16str X h) else [.fail]) | _ => none),
  ("u32str", fun | [.int (.ofNat X)] => some (if h : _ then one (u32str X h) else [.fail]) | _ => none),
  ("strTou32", fun | [.bytes S] => do some [.int (strTou32 (← vector? 4 S))] | _ => none),
  ("byte", fun | [.bytes S, .int (.ofNat i)] => some [if h : _ then .bytes [byte S i h] else .fail] | _ => none),
  ("bytes", fun
    | [.bytes S, .int (.ofNat i), .int (.ofNat j), .int (.ofNat s)] =>
      some (if h : _ then one (bytes S i j (s := s) h) else [.fail])
    | _ => none),
  ("coef", fun
    | [.bytes S, .int (.ofNat i), .int (.ofNat w)] => some [if h : _ then .int (coef S i w h) else .fail]
    | _ => none),
  ("constants", fun
    | [] => some [.int D_PBLC, .int D_MESG, .int D_LEAF, .int D_INTR, .int limit, bit VALID, bit INVALID]
    | _ => none),
  ("B", fun
    | [.int (.ofNat n), .int (.ofNat (w + 1))] =>
      some [.int (B.u n (w + 1)), .int (B.v n (w + 1)), .int (B.ls n (w + 1)), .int (B.p n (w + 1))]
    | _ => none)]

def key? [ParameterSet] : Value → Value → Value → Option PrivateKey
  | .bytes I, .int (.ofNat q), .bytes x => do some ⟨← vector? 16 I, ← fin? _ q, ← strings? n p x⟩
  | _, _, _ => none

/-- The operations whose first argument is an LM-OTS typecode. -/
def lmots [P : ParameterSet] : List Op := [
  ("Table1", fun | [] => some [.int n, .int w, .int p, .int ls, .int P.hash.B, .int P.hash.max] | _ => none),
  ("LMOTS.H", fun | [.bytes M] => if h : _ then one (H M h) else none | _ => none),
  -- Draw number k fails.
  ("LMOTS.generatePrivateKey", fun
    | [I, q, x, .int k] => do
      let sk ← key? I q x
      orFail (generatePrivateKey sk.I sk.q fun i => if i.val = k then none else some sk.x[i]) (one ·.encode)
    | _ => none),
  ("LMOTS.publicKey", fun | [I, q, x] => do one (publicKey (← key? I q x)) | _ => none),
  ("LMOTS.Cksm", fun | [.bytes S] => do some [.int (Cksm (← vector? n S)).toNat] | _ => none),
  ("LMOTS.sign", fun
    | [I, q, x, .bytes M, C] => do if h : _ then orFail (sign (← key? I q x) M (← random? n C) h) one else none
    | _ => none),
  ("LMOTS.candidate", fun
    | [.bytes S, .bytes M, .bytes I, .int (.ofNat q)] => do
      if h : _ then orFail (candidate S M (← vector? 16 I) (← fin? _ q) h) one else none
    | _ => none)]

section
variable [LMS.ParameterSet] [ParameterSet]

def seeded? (SEED I : Value) : Option LMS.Random := do LMS.pseudorandom (← random? m SEED) (← random? 16 I)

def tree? (SEED I : Value) (q : Nat) : Option LMS.PrivateKey := do
  some {← LMS.generatePrivateKey (← seeded? SEED I) with q := ← fin? _ q}

/-- One leaf of a tree that is too tall to build. -/
def leaf (SEED : Vector Byte m) (I : Vector Byte 16) (q : Fin (2 ^ h)) : PrivateKey :=
  ⟨I, ⟨q, by have := LMS.bounds; omega⟩, .ofFn (LMS.x SEED I q)⟩

/-- The operations whose first arguments are an LMS and an LM-OTS typecode. -/
def lms : List Op := [
  ("LMS.x", fun
    | [.bytes SEED, .bytes I, .int (.ofNat q), .int (.ofNat i)] => do
      one (LMS.x (← vector? m SEED) (← vector? 16 I) (← fin? _ q) (← fin? _ i))
    | _ => none),
  ("LMS.keyPair", fun
    | [SEED, I] => do
      orFail (LMS.generatePrivateKey (← seeded? SEED I)) fun sk => [.bytes (LMS.publicKey sk), .int sk.q]
    | _ => none),
  ("LMOTS.pseudorandom", fun
    | [.bytes SEED, .bytes I, .int (.ofNat q)] => do one (K (leaf (← vector? m SEED) (← vector? 16 I) (← fin? _ q)))
    | _ => none),
  ("LMS.T", fun
    | [.bytes SEED, .bytes I, .int (.ofNat r)] => do
      let (SEED, I) := (← vector? m SEED, ← vector? 16 I)
      if hr : _ then one (LMS.T I (fun q => K (leaf SEED I q)) r hr) else some [.fail]
    | _ => none),
  ("LMS.iterative", fun
    | [.bytes SEED, .bytes I] => do
      let (SEED, I) := (← vector? m SEED, ← vector? 16 I)
      orFail (LMS.iterative I fun q => K (leaf SEED I q)) one
    | _ => none),
  -- The tree over given leaves, by 5.3 and by Appendix C.
  ("LMS.root", fun
    | [.bytes I, .bytes leaves] => do
      let (I, leaves) := (← vector? 16 I, ← strings? n (2 ^ h) leaves)
      one (LMS.T I (leaves[·]) 1 (by have := LMS.bounds; omega)) ++ orFail (LMS.iterative I (leaves[·])) one
    | _ => none),
  ("LMS.sign", fun
    | [SEED, I, .int (.ofNat q), .bytes M, C] => do
      if h : _ then orFail (LMS.sign (← tree? SEED I q) M (← random? n C) h) fun (S, sk) => [.bytes S, .int sk.q]
      else none
    | _ => none),
  ("LMS.leaf.sign", fun
    | [.bytes SEED, .bytes I, .int (.ofNat q), .bytes M, C] => do
      let sk := leaf (← vector? m SEED) (← vector? 16 I) (← fin? _ q)
      if h : _ then orFail (sign sk M (← random? n C) h) one else none
    | _ => none)]

end
variable (table1 : List ParameterSet) (table2 : List LMS.ParameterSet)

def level? (lms ots : Int) : Option HSS.Level := do
  some ⟨← table2.find? (·.type.val = lms), ← table1.find? (·.type.val = ots)⟩

def randomizer (C : List Value) (i n : Nat) : RBG n := ((C[i]?).bind (random? n)).join

/-- `k` values for each of `L` levels, and the rest. -/
def levels? (L k : Nat) (args : List Value) : Option (Vector (List Value) L × List Value) :=
  if args.length < L * k then none else
  some (.ofFn fun i => (args.drop (k * i)).take k, args.drop (L * k))

def random (P : HSS.Level) : List Value → P.Random
  | [SEED, I] => (@seeded? P.lms P.ots SEED I).getD (@LMS.Random.mk P.lms P.ots none fun _ _ => none)
  | _ => @LMS.Random.mk P.lms P.ots none fun _ _ => none

def state {L : Nat} (sk : HSS.PrivateKey L) : List Value :=
  sk.prv.toList.map (.int ·.q) ++ sk.pub.toList.map .bytes ++ [.bytes sk.sig.toList.flatten]

/-- For each level the typecodes, SEED, I, q, pub, sig (empty at the last level), and SEED and I of a new key
pair, then the message and the strings C. -/
def signing (f : {L : Nat} → (sk : HSS.PrivateKey L) → (M : Bytes) → ((i : Fin L) → sk.prv[i].Random) →
    (Nat → HSS.Randomizer) → M.length < limit → List Value) : List Value → Option (List Value)
  | .int (.ofNat L) :: args => do
    let (each, .bytes M :: C) ← levels? L 9 args | none
    let prv ← each.mapM fun
      | .int lms :: .int ots :: SEED :: I :: .int (.ofNat q) :: _ => do
        let P ← level? table1 table2 lms ots
        some (⟨P, ← @tree? P.lms P.ots SEED I q⟩ : HSS.Prv)
      | _ => none
    let column (k : Nat) := each.mapM fun args => match args[k]? with | some (.bytes x) => some x | _ => none
    if h : _ ∧ _ then
      f ⟨prv, ← column 5, (← column 6).pop, h.1⟩ M (fun i => random _ (each[i].drop 7)) (randomizer C) h.2
    else none
  | _ => none

def hss : List Op := [
  -- For each level the typecodes, SEED and I, then the strings C.
  ("HSS.generateKeyPair", fun
    | .int (.ofNat L) :: args => do
      let (each, C) ← levels? L 4 args
      let P ← each.mapM fun | .int lms :: .int ots :: _ => level? table1 table2 lms ots | _ => none
      if h : _ then
        orFail (HSS.generateKeyPair P (fun i => random _ (each[i].drop 2)) (randomizer C) h)
          fun (pub, sk) => .bytes pub :: state sk
      else some [.fail]
    | _ => none),
  ("HSS.sign", signing table1 table2 fun sk M random C h =>
    orFail (HSS.sign sk M random C h) fun (S, sk) => .bytes S :: state sk),
  -- The length of the signature, and the leaf numbers of the next key.
  ("HSS.interface", signing table1 table2 fun sk M random C h =>
    orFail (HSS.interface sk M random C h) fun (S, next) =>
      .int S.length :: orFail next (·.prv.toList.map (.int ·.q))),
  -- For each level the LMS typecode and q. The one-time keys play no part.
  ("HSS.sign.while", fun
    | .int (.ofNat L) :: args => do
      let prv ← (← levels? L 2 args).1.mapM fun
        | [.int lms, .int (.ofNat q)] => do
          let ⟨_, _⟩ ← level? table1 table2 lms 4
          some (⟨⟨‹_›, ‹_›⟩, 0, .replicate _ ⟨0, 0, 0⟩, ← fin? _ q⟩ : HSS.Prv)
        | _ => none
      if h : _ then orFail (HSS.sign.while prv L h) fun d => [.int d] else none
    | _ => none),
  -- The verdict under the public key that the typecodes, SEED and I of the top level and L give.
  ("HSS.top", fun
    | [.int lms, .int ots, SEED, I, .int (.ofNat L), .bytes S, .bytes M] => do
      let ⟨_, _⟩ ← level? table1 table2 lms ots
      let pub := (LMS.publicKey (← tree? SEED I 0)).toList
      if h : _ ∧ _ then some [bit (HSS.verify table1 table2 ((u32str L h.1).toList ++ pub) S M h.2)] else none
    | _ => none),
  -- For each level the typecodes before and after.
  ("HSS.PermittedLevels", fun
    | .int (.ofNat L) :: args => do
      let (each, []) ← levels? L 4 args | none
      let column (k : Nat) := each.mapM fun args => match args.drop k with
        | .int lms :: .int ots :: _ => level? table1 table2 lms ots
        | _ => none
      some [bit (HSS.PermittedLevels (← column 0) (← column 2))]
    | _ => none),
  ("HSS.parseSignature", fun
    | [.bytes S] => orFail (HSS.parseSignature table1 table2 S) fun (a, b) => [.int a.length, .int b.length]
    | _ => none),
  ("HSS.parsePublicKey", fun
    | [.bytes S] => orFail (HSS.parsePublicKey table2 S) fun (a, b) => [.bytes a, .bytes b]
    | _ => none)]

def family : List Op :=
  let family (ops : List Op) (f : String → List Value → Option (List Value)) : List Op :=
    ops.map fun (name, _) => (name, f name)
  general ++ hss table1 table2 ++ [
    ("LMOTS.verify", edits fun pub S M h => verify table1 pub S M h),
    ("LMS.verify", edits fun pub S M h => LMS.verify table1 table2 pub S M h),
    ("HSS.verify", edits fun pub S M h => HSS.verify table1 table2 pub S M h),
    ("tables", fun | [] => some (table1.map (.int ·.type) ++ table2.map (.int ·.type)) | _ => none),
    ("Table2", fun
      | [.int t] => do
        let P ← table2.find? (·.type.val = t)
        some [.int P.m, .int P.h, .int P.hash.B, .int P.hash.max]
      | _ => none),
    ("LMS.H", fun
      | [.int t, .bytes M] => do
        let _P ← table2.find? (·.type.val = t)
        if h : _ then one (LMS.H M h) else none
      | _ => none),
    ("LMS.PermittedSecret", fun
      | [.int t, .bytes x] => do
        let _P ← table2.find? (·.type.val = t)
        some [bit (LMS.PermittedSecret x)]
      | _ => none),
    ("LMS.sibling", fun
      | [.int t, .int (.ofNat q), .int (.ofNat i)] => do
        let _P ← table2.find? (·.type.val = t)
        some [.int (LMS.sibling (← fin? _ q) (← fin? _ i))]
      | _ => none)] ++
  family (@lmots LMOTS_SHA256_N32_W1) (fun name => fun
    | .int t :: args => do
      let f ← (@lmots (← table1.find? (·.type.val = t))).lookup name
      f args
    | _ => none) ++
  family (@lms LMS.LMS_SHA256_M32_H5 LMOTS_SHA256_N32_W1) (fun name => fun
    | .int a :: .int b :: args => do
      let P ← level? table1 table2 a b
      let f ← (@lms P.lms P.ots).lookup name
      f args
    | _ => none)

/-- The rows of RFC 9858 give pairs of parameter sets with `m ≠ n`. -/
def ops : List Op :=
  family Table1 LMS.Table2 ++ (family Rfc9858.table1 Rfc9858.table2).map fun (name, f) => ("mixed." ++ name, f)

end Run.Rfc8554
