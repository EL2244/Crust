import Run.Sp80056c
import Standards.Fips186
import Standards.Sp80056bSecond

/-! A private key is 0, 1 or 2 for its format and then its parts. An indication is `fail` and its number, and -1 stands
for what is absent. A list of draws is followed by failures of the generator. -/
namespace Run.Sp80056bSecond
open Standards Standards.Sp80056bSecond Run.Modes

def nat : Value → Option Nat
  | .int (.ofNat n) => some n
  | _ => none

def bytes? : Value → Option (Option Bytes)
  | .bytes x => some (some x)
  | .int (-1) => some none
  | _ => none

def privateKey : List Value → Option (PrivateKey × List Value)
  | .int 0 :: n :: d :: r => do some (.basic (← nat n) (← nat d), r)
  | .int 1 :: p :: q :: d :: r => do some (.primeFactor (← nat p) (← nat q) (← nat d), r)
  | .int 2 :: n :: e :: d :: p :: q :: dP :: dQ :: qInv :: r => do
    some (.crt (← nat n) (← nat e) (← nat d) (← nat p) (← nat q) (← nat dP) (← nat dQ) (← nat qInv), r)
  | _ => none

def numbers (x : List Nat) : List Value := x.map fun n : Nat => .int n

def ofKey : PrivateKey → List Value
  | .basic n d => numbers [0, n, d]
  | .primeFactor p q d => numbers [1, p, q, d]
  | .crt n e d p q dP dQ qInv => numbers [2, n, e, d, p, q, dP, dQ, qInv]

def shown {α : Type} (f : α → List Value) : Except Indication α → List Value
  | .ok a => f a
  | .error e => [.fail, .int e.ctorIdx]

def outcome {α : Type} (f : α → List Value) (x : Outcome α) : Option (List Value) := shown f <$> x.run

def pair (x : Option (Nat × Nat)) : List Value := x.elim [.fail] fun (p, q) => numbers [p, q]

def draws (n : Nat) (x : List Value) : Option (Nat → RBG n) := do
  let x ← x.mapM fun | .bytes x => vector? n x | _ => none
  some (x[·]?)

/-- The Miller-Rabin test with the bases 2, 3 and 4. -/
def prime (w : Nat) : IfEnds Bool :=
  if h : w % 2 = 1 then Fips186.MillerRabin w 3 (fun j => bitsMsb (.ofNat _ (j + 2))) h else some false

/-- No value for the deterministic method, and otherwise `g` goes round the values given. -/
def recovery (n : Nat) (g : List Value) : Option (Recovery n) := do
  if g.isEmpty then return .deterministic
  let g ← g.mapM fun v => do let x ← nat v; if h : x < n then some (⟨x, h⟩ : Fin n) else none
  if h : 0 < g.length then some (.probabilistic fun i => g[i.val % g.length]'(Nat.mod_lt _ h)) else none

def intended : Value → Value → Option Intended
  | .int 0, e => .value <$> nat e
  | .int 1, b => .length <$> nat b
  | .int 2, _ => some .unknown
  | _, _ => none

/-- `e p q` for each attempt. -/
def attempts : List Value → Option (List (Value × Option (Nat × Nat)))
  | [] => some []
  | e :: p :: q :: r => do some ((e, (nat p).bind fun p => (p, ·) <$> nat q) :: (← attempts r))
  | _ => none

def hashes : List (String × Hash) := open Fips180 Fips202 in [
  ("SHA-1", SHA1.bytes), ("SHA-224", SHA224.bytes), ("SHA-256", SHA256.bytes), ("SHA-384", SHA384.bytes),
  ("SHA-512", SHA512.bytes), ("SHA-512/224", SHA512_224.bytes), ("SHA-512/256", SHA512_256.bytes),
  ("SHA3-224", SHA3_224.bytes (2 ^ 61)), ("SHA3-256", SHA3_256.bytes (2 ^ 61)), ("SHA3-384", SHA3_384.bytes (2 ^ 61)),
  ("SHA3-512", SHA3_512.bytes (2 ^ 61))]

def masking (H : Hash) (max : Nat) : Option Masking := if h : _ then some ⟨H, max, h⟩ else none

def established (E : Established) : List Value :=
  [Fips180.output E.KeyingMaterial, .bytes (E.EphemData .U), .bytes (E.EphemData .V)]

/-- `name-H-hash max_hash_inputLen …`. -/
def oaep : List Op := hashes.flatMap fun (s, H) => hashes.flatMap fun (t, G) => [
  (s!"encrypt-{s}-{t}", fun
    | [max, n, e, .bytes K, .bytes A, seed] => do
      let (G, P, seed) := (← masking G (← nat max), PublicKey.mk (← nat n) (← nat e), (← bytes? seed).bind (vector? _))
      if h : _ then some (shown (fun C => [.bytes C]) (OAEP.ENCRYPT H G P K A seed h) ++
        shown established (KTS_OAEP.U H G P K A seed h)) else none
    | _ => none),
  (s!"decrypt-{s}-{t}", fun
    | max :: .bytes C :: .bytes A :: r => do
      let (G, key) := (← masking G (← nat max), (← privateKey r).1)
      if h : _ then some (shown (fun K => [.bytes K]) (OAEP.DECRYPT H G key C A h) ++
        shown established (KTS_OAEP.V H G key C A h)) else none
    | _ => none)]

/-- The fixed information is `before || ID_U || message of U || ID_V || message of V || after`. -/
abbrev Method := List Value → (Assembly → Option (List Value)) → Option (List Value)

def info (before U V after : Bytes) (m : Party → Bytes) : Bits :=
  bitsOfBytesMsb (before ++ U ++ m .U ++ V ++ m .V ++ after)

def methods : List (String × Method) :=
  Sp80056c.choices.map (fun (s, choice) => ("OneStep-" ++ s, fun
    | .bytes a :: .bytes U :: .bytes V :: .bytes b :: L :: max :: r, k => do
      let L ← nat L
      let A ← (← choice L (← nat max) r)
      k fun m => .oneStep A (info a U V b m)
    | _, _ => none)) ++
  Sp80056c.modes.flatMap fun (m, mode) => Sp80056c.extractions.map fun (s, X) => (s!"TwoStep-{m}-{s}", fun
    | [.bytes a, .bytes U, .bytes V, .bytes b, L, .int r, o, .bytes salt, IV], k => do
      let (mode, o, L, IV) := (← mode (← Sp800108.counter r), ← Sp800108.order o, ← nat L, ← bits IV)
      match X.salt salt with
      | none => none
      | some salt =>
        if h : 0 < L then k fun m => .twoStep X.E o ⟨L, Sp80056c.iv mode IV, ⟨info a U V b m, [], []⟩, h⟩ salt else none
    | _, _ => none)

def agreements : List Op := methods.flatMap fun (s, method) => [
  ("KAS1-U-" ++ s, fun
    | n :: e :: Z :: N :: r => do
      let (P, N) := (PublicKey.mk (← nat n) (← nat e), ← bytes? N)
      let Z ← draws _ ([Z].filter (· != .int (-1)))
      method r fun a => outcome established (KAS1.U a P Z N)
    | _ => none),
  ("KAS1-V-" ++ s, fun
    | .bytes C :: .bytes N :: r => do
      let (K, r) ← privateKey r
      method r fun a => some (shown established (KAS1.V a K C N))
    | _ => none),
  ("KAS2-U-" ++ s, fun
    | n :: e :: Z :: C :: r => do
      let (P, C, K, r) := (PublicKey.mk (← nat n) (← nat e), ← bytes? C, ← privateKey r)
      let Z ← draws _ ([Z].filter (· != .int (-1)))
      method r fun a => outcome established (KAS2.U a K P Z C)
    | _ => none),
  ("KAS2-V-" ++ s, fun
    | n :: e :: Z :: .bytes C :: r => do
      let (P, K, r) := (PublicKey.mk (← nat n) (← nat e), ← privateKey r)
      let Z ← draws _ ([Z].filter (· != .int (-1)))
      method r fun a => outcome established (KAS2.V a K P Z C)
    | _ => none)]

/-- Each takes `MacOutputBits` and `S`, which only KMAC uses. -/
def algorithms : List (String × (Nat → Bits → Algorithm)) :=
  Sp800108.hashes.map (fun (s, H) => ("HMAC-" ++ s, fun _ _ => .HMAC H)) ++
  Sp800108.variants.map (fun (s, v) => (s, .KMAC v)) ++
  [("CMAC-128", fun _ _ => .AES_128_CMAC), ("CMAC-192", fun _ _ => .AES_192_CMAC), ("CMAC-256", fun _ _ => .AES_256_CMAC)]

def party : Value → Option Party
  | .int 0 => some .U
  | .int 1 => some .V
  | _ => none

def direction (v : Value) : Option Direction := if v == .int 2 then some .bilateral else .unilateral <$> party v

instance (p : Party → Prop) [DecidablePred p] : Decidable (∀ P, p P) :=
  decidable_of_iff (p .U ∧ p .V) ⟨fun h P => by cases P; exact h.1; exact h.2, fun h => ⟨h _, h _⟩⟩

def confirmations : List Op := algorithms.flatMap fun (s, A) => [
  ("approved-" ++ s, fun
    | [L, t, k, n] => do some [.bits [(A (← nat L) []).Approved (← nat t) (← nat k) (← nat n)]]
    | _ => none),
  ("tag-" ++ s, fun
    | [L, S, n, .bytes K, X] => do
      let (A, n, X) := (A (← nat L) (← bits S), ← nat n, ← bits X)
      if h : _ then some [(macTag A n K X h).elim .fail .bits] else some [.fail]
    | _ => none),
  -- What a party sends, and what it keeps.
  ("confirm-" ++ s, fun
    | [L, S, D, P, k, n, IU, IV, TU, TV, K, .bytes EU, .bytes EV, tag] => do
      let (A, D, P, k, n) := (A (← nat L) (← bits S), ← direction D, ← party P, ← nat k, ← nat n)
      let (ID, Text) := (Party.U.assign (← bits IU) (← bits IV), Party.U.assign (← bits TU) (← bits TV))
      let (E, tag) := (Established.mk (← bits K) (Party.U.assign EU EV), (← bytes? tag).map bitsOfBytesMsb)
      if h : _ ∧ _ then
        let C := Confirmation.mk D A k n ID Text h.1 h.2
        some (shown (fun t => [t.elim (.int (-1)) Fips180.output]) (C.sent E P) ++
          shown (fun x => [Fips180.output x]) (C.KeyData E P tag))
      else some [.fail]
    | _ => none)]

/-- Bits are an item of fixed length, a number and bytes a counted one, and `fail` ends a subfield. -/
def items : List Value → Option (List (List Item))
  | [] => some []
  | .fail :: r => ([] :: ·) <$> items r
  | .bits x :: r => do
    let y :: ys ← items r | none
    some ((.inl x :: y) :: ys)
  | .int (.ofNat w) :: .bytes x :: r => do
    let y :: ys ← items r | none
    if h : _ then some ((.inr ⟨w, x, h⟩ :: y) :: ys) else none
  | _ => none

def required (x : List Item) : Option Required := if h : _ then some ⟨x, h⟩ else none

/-- `name-differs n`: whether the operation, on the first `n` arguments, gives something else than the others. -/
def differs : Op → Op
  | (name, f) => (name ++ "-differs", fun
    | .int (.ofNat n) :: args => do some [.bits [(← f (args.take n)) != args.drop n]]
    | _ => none)

def masks : List Op :=
  hashes.map (fun (s, H) => ("MGF-" ++ s, fun
    | [max, .bytes seed, n] => do some (shown (fun x => [.bytes x]) (MGF (← masking H (← nat max)) seed (← nat n)))
    | _ => none))

def others : List Op := [
  ("len", fun | [x] => do some (numbers [len (← nat x), nLen (← nat x)]) | _ => none),
  ("T", fun | [n, .bits X] => do some [.bits (T (← nat n) X)] | _ => none),
  ("power", fun | [x, k, n] => do some (numbers [power (← nat x) (← nat k) (← nat n)]) | _ => none),
  ("inverse", fun | [x, n] => do some [(inverse (← nat x) (← nat n)).elim .fail (.int ·)] | _ => none),
  ("I2BS", fun
    | [n, x] => do
      let (n, x) := (← nat n, ← nat x)
      if h : _ then some [.bytes (I2BS n ⟨x, h⟩)] else some [.fail]
    | _ => none),
  ("BS2I", fun | [.bytes S] => some [.int (BS2I S)] | _ => none),
  ("strength", fun
    | [n] => do some [.int (strength (← nat n)), .bits [decide (ApprovedLength (← nat n))]]
    | _ => none),
  ("recover", fun
    | n :: e :: d :: g => do some (pair ((← recovery (← nat n) g).factors (← nat e) (← nat d)))
    | _ => none),
  ("generate", fun
    | s :: nBits :: kind :: x :: format :: m :: r => do
      let (x, m, r) := (← nat x, ← nat m, ← attempts r)
      let draw (i : Nat) : Option (OddOfLength x) := do
        let e ← nat (← r[i]?).1
        if h : _ then some ⟨e, h⟩ else none
      let source := if kind == .int 0 then Source.fixed x else .random x draw
      outcome (fun (P, K) => numbers [P.n, P.e] ++ ofKey K) (generate (← nat s) (← nat nBits) source
        (← [Format.basic, .primeFactor, .crt][← nat format]?) (fun i _ => some (r[i]?.bind (·.2))) fun _ => m)
    | _ => none),
  ("validate", fun
    | m :: s :: nBits :: kind :: x :: n :: e :: r => do
      let (P, K, g) := (PublicKey.mk (← nat n) (← nat e), ← privateKey r)
      let (s, nBits, I, R) := (← nat s, ← nat nBits, ← intended kind x, ← recovery P.n g)
      outcome (fun _ => [.int 1]) ((nat m).elim (validate s nBits I P K prime R) (revalidate s nBits I P K prime · R))
    | _ => none),
  ("RSAEP", fun | [n, e, m] => do some (shown (fun c => [.int c]) (RSAEP ⟨← nat n, ← nat e⟩ (← nat m))) | _ => none),
  ("RSADP", fun
    | c :: r => do some (shown (fun m => [.int m]) (RSADP (← privateKey r).1 (← nat c)))
    | _ => none),
  ("GENERATE", fun
    | n :: e :: Z => do
      let P := PublicKey.mk (← nat n) (← nat e)
      outcome (fun (Z, C) => [.bytes Z, .bytes C]) (RSASVE.GENERATE P (← draws _ Z))
    | _ => none),
  ("RECOVER", fun
    | .bytes C :: r => do some (shown (fun Z => [.bytes Z]) (RSASVE.RECOVER (← privateKey r).1 C))
    | _ => none),
  ("concatenation", fun r => do
    let [a, u, v, pub, priv] ← items r | none
    let (pub, priv) := (← pub.mapM (·.getRight?), ← priv.mapM (·.getRight?))
    some [Option.elim (do some (concatenation (← required a) (← required u) (← required v) pub priv)) .fail .bits]),
  ("asn1", fun r => do
    let [some a, some u, some v, pub, priv] ← r.mapM fun x => do
      (← bytes? x).elim (some none) fun x => some <$> X690.Value.decode x | none
    some [(asn1 a u v pub priv).elim .fail Fips180.output]),
  ("allows", fun
    | [F, D] => do some [.bits [(← [Family.KAS1, .KAS2, .KTS_OAEP][← nat F]?).Allows (← direction D)]]
    | _ => none)]

def ops : List Op := oaep ++ agreements ++ confirmations ++ masks ++ others ++ (agreements ++ others).map differs

end Run.Sp80056bSecond
