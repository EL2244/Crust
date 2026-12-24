import Run.Value
import Standards.Rfc9591Second

/-! The first argument is the section of the ciphersuite, 1 to 5. A scalar is a number, and an element is its
serialization, or 0 for the identity. A session is given by the group public key, the message, the number of
commitments and the commitments. An error is given by its number, counted from 0 in the order of `Error`, and an
argument `fail` is a failure of the generator. -/
namespace Run.Rfc9591Second
open Standards Standards.Rfc9591Second Group

def suite : Value → Option Suite
  | .int 1 => some Ed25519
  | .int 2 => some ristretto255
  | .int 3 => some Ed448
  | .int 4 => some P256
  | .int 5 => some secp256k1
  | _ => none

def nat : Value → Option Nat
  | .int (.ofNat x) => some x
  | _ => none

def bytes : Value → Option Bytes
  | .bytes x => some x
  | _ => none

def drawn {α : Type} (f : Value → Option α) : Value → Option (Option α)
  | .fail => some none
  | x => some <$> f x

def vector (n : Nat) (x : Value) : Option (Vector Byte n) := do vector? n (← bytes x)

def pairs {α β : Type} (f : Value → Option α) (g : Value → Option β) : List Value → Option (List (α × β))
  | [] => some []
  | x :: y :: l => do some ((← f x, ← g y) :: (← pairs f g l))
  | _ => none

def triples {α β γ : Type} (f : Value → Option α) (g : Value → Option β) (h : Value → Option γ) :
    List Value → Option (List (α × β × γ))
  | [] => some []
  | x :: y :: z :: l => do some ((← f x, ← g y, ← h z) :: (← triples f g h l))
  | _ => none

def result {α : Type} (f : α → List Value) : Except Error α → List Value
  | .ok x => f x
  | .error e => [.fail, .int e.ctorIdx]

section
variable {G : Group}

def scalar (x : Value) : Option G.Scalar := do GF.ofNat? _ (← nat x)

def nonZero (x : Value) : Option G.NonZeroScalar := do
  let x ← scalar x
  if h : x ≠ 0 then some ⟨x, h⟩ else none

def element : Value → Option G.Element
  | .int 0 => some G.I
  | .bytes x => (deserializeElement x).toOption
  | _ => none

def commitments (l : List Value) : Option (List (Commitment G)) := do
  some ((← triples nonZero element element l).map fun (i, D, E) => ⟨i, D, E⟩)

def number {p : Nat} (x : GF p) : Value := .int x.val
def point (A : G.Element) : Value := (G.name A).elim (.int 0) (.bytes ·)
def bit (b : Bool) : List Value := [.bits [b]]

def threshold (min max : Value) : Option (Threshold G.p) := do
  let (min, max) := (← nat min, ← nat max)
  if h : _ then some ⟨min, max, h⟩ else none

instance (T : Threshold G.p) (l) : Decidable (T.Admits l) := by unfold Threshold.Admits; infer_instance
instance (r k x) : Decidable (G.Sampled r k x) := by unfold Sampled; infer_instance
instance (b) : Decidable (G.Close b) := by unfold Close; infer_instance

end

def showSession {S : Suite} (σ : Session S) : List Value :=
  σ.commitments.flatMap fun c => [number c.id.val, point c.D, point c.E]

/-- An operation on a ciphersuite. -/
def on (name : String) (f : (S : Suite) → List Value → Option (List Value)) : Op :=
  (name, fun | S :: l => (suite S).bind (f · l) | _ => none)

/-- An operation on a session. -/
def within (name : String) (f : {S : Suite} → Session S → List Value → Option (List Value)) : Op :=
  on name fun S => fun
    | PK :: .bytes msg :: n :: l => do
      let n ← nat n
      let c ← commitments (l.take (3 * n))
      if h : Ascending c then f (S := S) ⟨← element PK, msg, c, h⟩ (l.drop (3 * n)) else none
    | _ => none

def ops : List Op := [
  on "parameters" fun S _ =>
    some ([S.p, S.Ne, S.Ns, S.Nh, S.cofactor, S.wideLen].map (fun n : Nat => .int n) ++ [.bytes S.contextString]),
  on "base" fun S => fun | [k] => do some [point (base (G := S.toGroup) (← scalar k))] | _ => none,
  on "sum" fun S l => do
    let s : S.Sum ← pairs scalar element l
    some (point s.value :: bit s.Vanishes),
  on "same" fun S => fun | [A, B] => do some (bit (Same (G := S.toGroup) (← element A) (← element B))) | _ => none,
  on "serializeElement" fun S => fun
    | [A] => do some (result ([.bytes ·]) (serializeElement (G := S.toGroup) (← element A)))
    | _ => none,
  on "deserializeElement" fun S => fun
    | [.bytes x] => some (result ([point ·]) (deserializeElement (G := S.toGroup) x))
    | _ => none,
  on "serializeScalar" fun S => fun | [k] => do some [.bytes (serializeScalar (G := S.toGroup) (← scalar k))] | _ => none,
  on "deserializeScalar" fun S => fun
    | [.bytes x] => some (result ([number ·]) (deserializeScalar (G := S.toGroup) x))
    | _ => none,
  on "hash" fun S => fun
    | [.bytes m] => some ([.rho, .chal, .nonce].flatMap (fun u => result ([number ·]) (S.scalar u m)) ++
        ["msg", "com", "Quux-pre-hash"].flatMap fun label => result ([.bytes ·]) (S.digest label m))
    | _ => none,
  on "nonce" fun S => fun
    | [sk, r] => do some (result ([number ·]) (S.nonce (← scalar sk) (← drawn (vector _) r)))
    | _ => none,
  on "evaluate" fun S => fun
    | x :: a => do some [number (evaluate (← a.mapM scalar) (← scalar (G := S.toGroup) x))]
    | _ => none,
  on "lagrange" fun S => fun
    | x :: L => do some (result ([number ·]) (lagrange (← L.mapM scalar) (← scalar (G := S.toGroup) x)))
    | _ => none,
  on "factorIn" fun S => fun
    | i :: l => do some (result ([number ·]) (factorIn (G := S.toGroup) (← pairs nonZero scalar l) (← nonZero i)))
    | _ => none,
  on "groupCommitment" fun S => fun
    | n :: l => do
      let (n, ρ) := (← nat n, ← pairs nonZero scalar (l.drop (3 * (← nat n))))
      some (result ([point ·.value]) (groupCommitment (G := S.toGroup) (← commitments (l.take (3 * n))) (factorIn ρ)))
    | _ => none,
  on "challenge" fun S => fun
    | [R, PK, .bytes m] => do some (result ([number ·]) (S.challenge (← element R) (← element PK) m))
    | _ => none,
  within "encode" fun σ _ =>
    some (result ([.bytes ·]) (encodeAll σ.commitments) ++ (identifiers σ.commitments).map (number ·.val)),
  within "transcript" fun σ _ => some (result ([.bytes ·]) σ.transcript),
  within "factors" fun σ _ => some (result (·.flatMap fun (i, ρ) => [number i.val, number ρ]) σ.factors),
  within "factor" fun σ => fun | [i] => do some (result ([number ·]) (σ.factor (← nonZero i))) | _ => none,
  within "weight" fun σ => fun | [i] => do some (result ([number ·]) (σ.weight (← nonZero i))) | _ => none,
  on "admits" fun S => fun
    | min :: max :: l => do some (bit ((← threshold (G := S.toGroup) min max).Admits (← l.mapM nonZero)))
    | _ => none,
  on "commit" fun S => fun
    | [i, sk, r₁, r₂] => do
      let i ← nonZero i
      some (result (fun n => [number n.d, number n.e, point (n.commitment i).D, point (n.commitment i).E])
        (S.nonces (← scalar sk) (← drawn (vector _) r₁) (← drawn (vector _) r₂)))
    | _ => none,
  within "sign" fun σ => fun
    | [i, sk, d, e] => do some (result ([number ·]) (σ.sign ⟨← nonZero i, ← scalar sk⟩ ⟨← scalar d, ← scalar e⟩))
    | _ => none,
  on "receive" fun S l => do some (result showSession (Session.receive (S := S) S.B [] (← triples bytes bytes bytes l))),
  within "respond" fun σ => fun
    | i :: sk :: held => do
      let held ← match held with
        | [] => some none
        | [d, e] => do some (some ⟨← scalar d, ← scalar e⟩)
        | _ => none
      some (result (fun (z, held) => .bytes z :: bit held.isSome) (σ.respond ⟨← nonZero i, ← scalar sk⟩ held))
    | _ => none,
  within "aggregate" fun σ z => do some (result (fun (R, z) => [point R, number z]) (σ.aggregate (← z.mapM scalar))),
  within "verifyShare" fun σ => fun
    | [i, D, E, PK, z] => do
      some (result bit (σ.verifyShare ⟨← nonZero i, ← element D, ← element E⟩ (← element PK) (← scalar z)))
    | _ => none,
  -- The keys and shares are in the order of the commitments.
  within "culprits" fun σ l => do
    some (result (·.map (number ·.val)) (σ.culprits (σ.commitments.zip (← pairs element scalar l)))),
  within "publish" fun σ z => do some (result ([.bytes ·]) (σ.publish (← z.mapM bytes))),
  on "encodeSignature" fun S => fun
    | [R, z] => do some (result ([.bytes ·]) (encodeSignature (G := S.toGroup) (← element R, ← scalar z)))
    | _ => none,
  -- Strings of other lengths are no keys or signatures.
  on "verify" fun S => fun
    | [PK, .bytes m, sig] => some (((vector _ PK).bind fun PK => (vector _ sig).map fun sig =>
        result bit (S.verify PK m sig)).getD (bit false))
    | _ => none,
  on "schnorrSign" fun S => fun
    | [.bytes m, sk, r] => do
      some (result (fun (R, z) => [point R, number z]) (S.schnorrSign m (← scalar sk) (← drawn scalar r)))
    | _ => none,
  on "schnorrVerify" fun S => fun
    | [.bytes m, R, z, PK] => do some (result bit (S.schnorrVerify m (← element R, ← scalar z) (← element PK)))
    | _ => none,
  on "interpolate" fun S l => do
    some (result ([number ·]) (interpolate (← pairs (scalar (G := S.toGroup)) (scalar (G := S.toGroup)) l))),
  on "combine" fun S => fun
    | min :: max :: l => do
      some (result ([number ·]) ((← threshold (G := S.toGroup) min max).combine (← pairs scalar scalar l)))
    | _ => none,
  on "deal" fun S => fun
    | min :: max :: s :: r => do
      let T ← threshold (G := S.toGroup) min max
      some (result (fun D => D.shares.toList.flatMap (fun s => [number s.id.val, number s.sk]) ++
        (D.PK :: D.commitment.toList).map point) (T.deal (← scalar s) (← vector? _ (← r.mapM (drawn scalar)))))
    | _ => none,
  on "vssVerify" fun S => fun
    | min :: max :: i :: sk :: A => do
      let T ← threshold (G := S.toGroup) min max
      some (bit (vssVerify T ⟨← nonZero i, ← scalar sk⟩ (← vector? _ (← A.mapM element))))
    | _ => none,
  on "groupInfo" fun S => fun
    | min :: max :: A => do
      let info := (← threshold (G := S.toGroup) min max).groupInfo (← vector? _ (← A.mapM element))
      some ((info.PK :: info.keys.toList).map point)
    | _ => none,
  -- The generator fails after the draws that are given.
  on "sampled" fun S => fun
    | k :: x :: r => do
      let r ← r.mapM (vector S.Ns)
      some (bit (S.Sampled (r[·]?) (← nat k) (← drawn scalar x)))
    | _ => none,
  on "close" fun S => fun
    | [b, x] => do some (bit (S.Close (← nat b)) ++ [number (S.withoutRejection (.ofNat (← nat b) (← nat x)))])
    | _ => none,
  on "wide" fun S => fun
    | [r] => do
      let r ← drawn (vector _) r
      some ([.little, .big].map fun e => (S.wide e r).elim .fail number)
    | _ => none]

end Run.Rfc9591Second
