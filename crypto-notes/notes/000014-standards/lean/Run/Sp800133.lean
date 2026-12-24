import Run.Fips198
import Standards.Sp800133

/-!
Strings are given as bits or as bytes, in the bit order of the hash function if there is one. A list of keys and
data follows the numbers `n` and `m`. The failure of the RBG is `fail`.
-/
namespace Run.Sp800133
open Standards Standards.Fips180 Standards.Fips202 Standards.Fips198 Standards.Sp800133

def string (bits : BitOrder) : Value → Option Bits
  | .bits x => some x
  | .bytes x => some (x.flatMap fun b => bits b)
  | _ => none

def family {b L : Nat} (name : String) (bits : BitOrder) (H : HashFunction b L) : List Op :=
  let output (S : Bits) : Value := match Fips180.output S with
    | .bytes x => .bytes (x.map fun b => .ofNat 8 (natOfBitsMsb (bits b)))
    | v => v
  [("hashed-" ++ name, fun
    | [V', .int (.ofNat n)] => do
      let V' ← string bits V'
      some [if h : _ then output (hashed (@H) V' n h) else .fail]
    | _ => none),
  ("HMAC-hash-" ++ name, fun
    | [.bytes salt, x] => do
      let x ← string bits x
      some [if h : _ then output (HMAC_hash bits (@H) salt x h) else .fail]
    | _ => none),
  ("extraction-" ++ name, fun
    | .bytes salt :: .int (.ofNat k) :: .int (.ofNat n) :: X => do
      let X ← X.mapM (string bits)
      some [if h : _ ∧ _ then output (extraction bits (@H) salt (X.take n) (X.drop n) k h.1 h.2) else .fail]
    | _ => none),
  ("extraction-in-order-" ++ name, fun
    | .bytes salt :: .int (.ofNat k) :: .int (.ofNat n) :: .int (.ofNat m) :: X => do
      let X ← X.mapM (string bits)
      let (K, D, X) := (X.take n, (X.drop n).take m, X.drop (n + m))
      some [if h : _ ∧ _ then output (extractionInOrder bits (@H) salt K D X k h.1 h.2) else .fail]
    | _ => none)]

def strings (k : Nat) (X : List Value) : Option (List (Vector Bool k)) := X.mapM fun x => do vector? k (← string bitsMsb x)

instance (n) : Decidable (PermittedAESLength n) := inferInstanceAs (Decidable (_ ∈ _))
instance (n s) : Decidable (PermittedSeedLength n s) := inferInstanceAs (Decidable (_ = _))
instance (x) : Decidable (PermittedUses x) := by unfold PermittedUses; infer_instance
instance (x y) : Decidable (PermittedReplacement x y) := by unfold PermittedReplacement; infer_instance
instance : DecidableRel ComputedApart := fun _ _ => by unfold ComputedApart; infer_instance
instance (x y) : Decidable (PermittedComponents x y) := by unfold PermittedComponents; infer_instance

/-- The first byte is the value, and the others are its inputs. -/
def computed : Value → Option Computed
  | .bytes (x :: inputs) => some (bitsMsb x, inputs.map fun b => bitsMsb b)
  | _ => none

def plain : List Op := [
  ("RBG-supports", fun
    | [.int (.ofNat e), .int (.ofNat i), .int o, .int (.ofNat r)] =>
      some [.bits [RBGSupports e i (if o < 0 then none else some o.toNat) r]]
    | _ => none),
  ("key-strength", fun | [.int (.ofNat a), .int (.ofNat r)] => some [.int (keyStrength a r)] | _ => none),
  ("apart", fun | [U, V] => do some [.bits [ComputedApart (← computed U) (← computed V)]] | _ => none),
  ("components", fun
    | .int (.ofNat n) :: X => do
      let X ← X.mapM computed
      some [.bits [PermittedComponents (X.take n) (X.drop n)]]
    | _ => none),
  ("RBG", fun
    | [.int (.ofNat s), .int (.ofNat e), .int (.ofNat r), .int (.ofNat n)] => some [.bits [PermittedRBG s e r n]]
    | _ => none),
  ("bLen", fun
    | [.int (.ofNat n)] => some [.bits [PermittedAESLength n]]
    | [.int (.ofNat n), .int (.ofNat s)] => some [.bits [PermittedSeedLength n s]]
    | _ => none),
  -- Each byte is a component key.
  ("uses", fun uses => do
    some [.bits [PermittedUses (← uses.mapM fun | .bytes K => some (K.map fun b => bitsMsb b) | _ => none)]]),
  ("replacement", fun
    | .int (.ofNat n) :: X => do
      let X ← X.mapM (string bitsMsb)
      some [.bits [PermittedReplacement (X.take n) (X.drop n)]]
    | _ => none),
  ("T", fun | [.bits x, .int (.ofNat l)] => some [if h : _ then .bits (T x l h) else .fail] | _ => none),
  ("supports", fun | [.int (.ofNat p), .int (.ofNat r)] => some [.bits [supports p r]] | _ => none),
  ("requirements", fun
    | .int (.ofNat r) :: p => do
      let p ← p.mapM fun | .int (.ofNat x) => some x | _ => none
      some [.bits [supportedByAll p r, SumSuffices p r, OneSuffices p r, SumIsTwice p r]]
    | _ => none),
  ("B", fun
    | [.bits U, .bits V] => do some [(B (some (← vector? V.length U)) (← vector? V.length V)).elim .fail fun x => .bits x]
    | [.fail, .bits V] => do some [(B none (← vector? V.length V)).elim .fail fun x => .bits x]
    | _ => none),
  ("password", fun
    | [.int (.ofNat s), .int (.ofNat n)] => some [.int (Password.fromRBG s n).maxStrength]
    | [] => some [.int Password.otherwise.maxStrength]
    | _ => none),
  ("concatenation", fun
    | .int (.ofNat k) :: K => do
      let K ← K.mapM (string bitsMsb)
      some [if h : _ then .bits (concatenation K k h) else .fail]
    | _ => none),
  ("xor-all", fun | .int (.ofNat k) :: X => do some [.bits (xorAll (← strings k X))] | _ => none),
  ("exclusive-or", fun
    | .int (.ofNat k) :: .int (.ofNat n) :: X => do
      let X ← strings k X
      some [if h : _ then .bits (exclusiveOr (X.take n) (X.drop n) h) else .fail]
    | _ => none)]

def ops : List Op := plain ++
  family (b := 64) (L := 20) "SHA-1" bitsMsb @SHA1 ++ family (b := 64) (L := 28) "SHA-224" bitsMsb @SHA224 ++
  family (b := 64) (L := 32) "SHA-256" bitsMsb @SHA256 ++ family (b := 128) (L := 48) "SHA-384" bitsMsb @SHA384 ++
  family (b := 128) (L := 64) "SHA-512" bitsMsb @SHA512 ++
  family (b := 128) (L := 28) "SHA-512/224" bitsMsb @SHA512_224 ++
  family (b := 128) (L := 32) "SHA-512/256" bitsMsb @SHA512_256 ++
  family (b := SHA3_224.B) (L := 28) "SHA3-224" bitsLsb (fun M _ => SHA3_224 M) ++
  family (b := SHA3_256.B) (L := 32) "SHA3-256" bitsLsb (fun M _ => SHA3_256 M) ++
  family (b := SHA3_384.B) (L := 48) "SHA3-384" bitsLsb (fun M _ => SHA3_384 M) ++
  family (b := SHA3_512.B) (L := 64) "SHA3-512" bitsLsb (fun M _ => SHA3_512 M) ++
  ([(8, 3), (8, 8), (8, 9), (6, 1), (6, 2)].flatMap fun (b, L) =>
    family s!"small-{b}-{L}" bitsMsb (@Fips198.small b L))

end Run.Sp800133
