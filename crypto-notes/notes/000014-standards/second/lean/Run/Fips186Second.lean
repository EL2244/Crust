import Run.Rfc8017
import Run.Sp800186
import Standards.Fips186Second

/-! Hash functions and curves are given by their places in `Run.Rfc8017.hashes` and `Run.Sp800186.curves`. An optional
residue modulo 8 is 0 if absent. A process that needs more draws than the line gives goes on with the last. -/
namespace Run.Fips186Second
open Standards Standards.Fips186Second Run.Domain

def int : Reader Int := do
    let .int n ← value | failure
    pure n
def rest {α : Type} (f : Value → Option α) : Reader (List α) := fun args => do some (← args.mapM f, [])
def nats : Reader (List Nat) := rest fun | .int (.ofNat n) => some n | _ => none
def check (P : Prop) [Decidable P] : Reader (PLift P) := if h : P then pure ⟨h⟩ else failure
def vector (n : Nat) : Reader (Vector Bool n) := do vector? n (← bits)
def octets' (n : Nat) : Reader (Vector Byte n) := do vector? n (← bytes)
def orFail {α : Type} (f : Reader α) : Reader (Option α) := fun
  | .fail :: rest => some (none, rest)
  | args => (some <$> f) args
def hash : Reader Hash := do (·.2) <$> Rfc8017.hashes[← nat]?
def named : Reader (Σ K, Domain K) := do (·.2) <$> Sp800186.curves[← nat]?
def mod8 : Reader (Option Mod8) := do
  let c ← nat
  if c = 0 then pure none else if h : c % 2 = 1 ∧ c < 8 then pure (some ⟨c, h⟩) else failure
def candidate : Reader Candidate := do
  let w ← nat
  pure ⟨w, (← check _).down⟩
def scalar (n : Nat) : Reader (Scalar n) := do scalar? n (← int)
def sequence {α : Type} (l : List α) : Reader (Nat → α) := do
  let a := l.toArray
  let last ← a.back?
  pure fun i => a[i]?.getD last
def padded (n : Nat) (x : Bits) : Vector Bool n := let a := x.toArray; .ofFn fun i => a[i.val]?.getD false
def low (n x : Nat) : Vector Bool n := bitString n (x % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n))
def refusal {α : Type} (f : α → List Value) (x : Option α) : List Value := x.elim [.fail] f
def pairOf (x : Option (Nat × Nat)) : List Value := showPair x
def status {n : Nat} : Status (Scalar n) → List Value
  | .success k => [.int k.val] | .failure => [.fail] | .error => [.fail, .fail]

/-- A hash function on seeds and the number of its bits that are kept. Number 100 is SHA-256 of the string with each bit
as an octet, 101 gives zeros and 102 ones. -/
structure SeedHash (n : Nat) where
  hashlen : Nat
  [nonzero : NeZero hashlen]
  f : Vector Bool n → Vector Bool hashlen
attribute [instance] SeedHash.nonzero

def seeded : Reader (Σ n, SeedHash n × Vector Bool n) := do
  let (i, hashlen + 1) := (← nat, ← nat) | failure
  let seed : Bits ← match ← value with | .bits x => pure x | .bytes x => pure (bitsOfBytesMsb x) | _ => failure
  let apply (H : Hash) (x : Bytes) : Bits := if h : _ then bitsOfBytesMsb (H x h) else []
  let n := seed.length
  let f : Bits → Bits ← match i with
    | 100 => pure fun x => apply Fips180.SHA256.bytes (x.map (.ofNat 8 ·.toNat))
    | 101 => pure fun _ => []
    | 102 => pure fun _ => .replicate (hashlen + 1) true
    | i => do
      let (_, H) ← Rfc8017.hashes[i]?
      pure fun x => apply H (bytesOfBitsMsb (padded (8 * (n / 8)) x))
  pure ⟨n, { hashlen := hashlen + 1, f x := padded _ (f x) }, ← vector? n seed⟩

/-- The bases are powers of 3. -/
def powers (w : Candidate) : w.Draws := fun i => low _ (power 3 (len w.val + i) (2 ^ len w.val))
def method : Reader Method := do
  let (limit, enhanced, iterations, thenLucas) := (← nat, ← flag, ← nat, ← flag)
  pure ⟨if h : _ then some ⟨limit, h⟩ else none, enhanced, iterations, thenLucas⟩

/-- A test is 0 for three rounds after trial division. Any other `m` accepts `w` at the use `i` if it divides `w / 8 + i`. -/
def test : Reader (Nat → Test) := do
  let m ← nat
  pure fun i w =>
    if m ≠ 0 then some ((w / 8 + i) % m = 0)
    else if h : _ then Method.test ⟨some ⟨1000, by omega⟩, false, 3, false⟩ ⟨w, h⟩ (powers _) else some false
def window (L : Nat) (x : Nat) : Option (Window L) := if h : _ then some ⟨x, h⟩ else none
/-- The number of values of X, then the values. -/
def chance (L : Nat) (t : Nat → Test) : Reader (Chance L) := do
  let X ← sequence (← (List.range (← nat)).mapM fun _ => do (window L (← nat) : Option _))
  pure ⟨X, fun j i => t (j + i)⟩
def lengths : Reader (Fin 4 → Nat) := do
  let v := #v[← nat, ← nat, ← nat, ← nat]
  pure (v[·])
def start (N : Nat) (t : Nat → Test) : Reader (Start N) := do
  let x ← nat
  pure ⟨⟨x, (← check _).down⟩, t⟩
def several {α : Type} (f : Reader α) : Reader (Nat → α) := do sequence (← (List.range (← nat)).mapM fun _ => f)
def draw (L : Nat) : Reader (Draw L) := do
  let (x, top) := (← nat, ← nat)
  pure (low L x, if h : top < 4 then some ⟨top, h⟩ else none)

/-- 0 is MGF1 with the same hash function. -/
def mask (H : Hash) : Reader Rfc8017.MGF := do
  match ← nat with | 0 => pure (Rfc8017.MGF1 H) | 128 => pure mask128 | 256 => pure mask256 | _ => failure
def signatureHash : Reader Hash := do
  match ← nat with
  | 128 => pure (shake128 (2 ^ 64)) | 256 => pure (shake256 (2 ^ 64))
  | i => (·.2) <$> Rfc8017.hashes[i]?
def oid : Reader X690.OID := do pure [2, 16, 840, 1, 101, 3, 4, 2, ← nat]
def publicKey' : Reader Rfc8017.PublicKey := do Rfc8017.publicKey (← rest some)
def total (H : Hash) (M : Bytes) : Bits := if h : _ then bitsOfBytesMsb (H M h) else []
def signature {n : Nat} (x : Option (Signature n)) : List Value := refusal (fun (r, s) => [.int r.val, .int s.val]) x

def eddsa {p size : Nat} [NeZero p] (name : String) (X : Context → Scheme p size) : List Op :=
  let scheme : Reader (Scheme p size) := do
    let c ← bytes
    pure (X ⟨c, (← check _).down⟩)
  let message (X : Scheme p size) : Reader Bits := do
    match ← value with | .bits x => pure x | .bytes x => pure (X.order x) | _ => failure
  [op (name ++ "-key") do
    pure (refusal (fun (d, Q) => [.bytes d, .bytes Q]) ((← scheme).keyPair (← orFail (octets' size)))),
  op (name ++ "-decode") do
    let X ← scheme
    pure (refusal (fun P => [.int P.1.val, .int P.2.val, .bytes (X.encode P)]) (X.decode (← octets' size))),
  op (name ++ "-sign") do
    let X ← scheme
    pure (refusal (fun S => [.bytes S]) (X.sign (← octets' size) (← octets' size) (← message X))),
  op (name ++ "-verify") do
    let X ← scheme
    let (Q, M, S) := (← bytes, ← message X, ← bytes)
    match vector? size Q, vector? size (S.take size), vector? size (S.drop size) with
    | some Q, some R, some S => pure [.bits [← X.verify true Q M R S, ← X.verify false Q M R S]]
    | _, _, _ => pure [.bits [false, false]]]

def ops : List Op := [
  op "len" do let a ← nat; pure [.int (len a), .int (ceilLog a), .int (octets a)],
  op "power" do pure [.int (power (← nat) (← nat) (← nat))],
  op "inverse" do pure [Rfc8017.int (inverse (← int) (← int))],
  op "integer" do pure [.int (integer (← bits))],
  op "bitString" do let (n, C) := (← nat, ← nat); pure [.bits (bitString n C (← check _).down)],
  op "octetString" do
    let (n, C) := (← nat, ← nat); let ⟨h⟩ ← check _
    pure [.bytes (octetString n C h), .bytes (littleEndian n C h)],
  op "reducedOctets" do let (b, N) := (← bits, ← nat); pure [.bytes (reducedOctets b N (← check _).down)],
  op "millerRabin" do
    let (w, iterations) := (← candidate, ← nat)
    let draws ← sequence ((← nats).map (low _))
    pure (truth (← w.millerRabin iterations draws) :: match ← w.enhancedMillerRabin iterations draws with
      | none => [] | some (.withFactor g) => [.int g] | some .notPowerOfPrime => [.fail]),
  op "perfectSquare" do pure [truth (perfectSquare (← nat))],
  op "jacobi" do let (a, n) := (← int, ← nat); pure [.int (jacobi a n (← check _).down)],
  op "discriminant" do pure [.int (← candidate).D],
  op "lucas" do let C ← nat; pure [truth (lucas C (← check _).down)],
  op "trialDivision" do pure [truth (trialDivision (← nat))],
  op "factorBase" do pure ((factorBase (← nat)).map fun p : Nat => .int p),
  op "sieve" do pure [.bits (sieve (← nat) (← nat) (← nat) (← nat))],
  op "method" do let (M, w) := (← method, ← candidate); pure [truth (← M.test w (powers w))],
  op "tableB1" (pure ((tableB1.flatMap fun (k, l, c) => k :: l :: c.flatMap fun (s, a, b) => [s, a, b]).map (.int ·))),
  op "advance" do let x ← bits; pure [.bits (advance (← vector? x.length x) (← nat))],
  op "randomPrime" do
    let ⟨_, H, seed⟩ ← seeded
    pure (refusal (fun (p, s, c) => [.int p, .bits s, .int c]) (randomPrime H.f (← nat) seed)),
  op "construction" do
    let ⟨_, H, seed⟩ ← seeded
    let (L, N₁, N₂, e) := (← nat, ← nat, ← nat, ← nat)
    pure (refusal (fun f => [.int f.p, .int f.p₁, .int f.p₂, .bits (advance seed f.position)])
      ((Stream.of H.f seed).construction L N₁ N₂ 0 e)),
  op "acceptable" do pure [truth (acceptable (← nat) (← nat) (← nat))],
  op "probablePrimeFactor" do
    let (r₁, r₂, L, e, c) := (← nat, ← nat, ← nat, ← nat, ← mod8)
    let C ← chance L (← test)
    pure (pairOf (← probablePrimeFactor r₁ r₂ L e c C.X C.test)),
  op "tableA1" do
    let (L, c) := (← nat, ← mod8)
    pure [.int (minimum L), .int (maximumProbable L c), .int (maximumProvable L)],
  op "sizes" do
    let (L, s) := (← nat, ← nat)
    pure [.bits [sizeB9 L s none, sizeB9 L s (some ⟨1, by omega⟩), requiredB10 L s, recommendedB10 L s,
      footnoteProbable L s, footnoteProvable L s]],
  op "criteria" do pure [truth (decide (Criteria (← nat) (← nat) (← nat) (← nat) (← nat)))],
  op "privateExponent" do pure [Rfc8017.int (privateExponent (← nat) (← nat) (← nat) (← nat))],
  op "crt-exponents" do
    let (L, e, p, q) := (← nat, ← nat, ← nat, ← nat)
    let d ← privateExponent L e p q
    pure [truth (decide (Criteria L e p q d)), .int (d % (p - 1) :), .int (d % (q - 1) :), Rfc8017.int (inverse (q % p :) p)],
  op "getSeed" do
    let (nlen, s, x) := (← nat, ← nat, ← bits)
    pure (refusal (fun x => [.bits x]) (getSeed nlen s (← vector? x.length x) (← check _).down)),
  op "provable" do
    let ⟨_, H, seed⟩ ← seeded
    pure (pairOf (← provable H.f (← nat) (← nat) (← nat) seed)),
  op "provableWithConditions" do
    let ⟨_, H, seed⟩ ← seeded
    pure (pairOf (← provableWithConditions H.f (← nat) (← nat) (← nat) seed (← lengths))),
  op "firstPrime" do
    let (e, limit, bound, t) := (← nat, ← nat, ← nat, ← test)
    pure [Rfc8017.int (← firstPrime e limit (← sequence (← nats)) (bound ≤ ·) t)],
  op "candidate" do let (L, a) := (← nat, ← mod8); pure [.int ((← draw L).candidate a)],
  op "probable" do
    let (L, e, a, b, t) := (← nat, ← nat, ← mod8, ← mod8, ← test)
    pure (pairOf (← probable L e a b (← several (draw L)) (← several (draw L)) t t)),
  op "probableWithProvable" do
    let ⟨_, H, seed⟩ ← seeded
    let (L, e, s, a, b, bitlen, t) := (← nat, ← nat, ← nat, ← mod8, ← mod8, ← lengths, ← test)
    pure (pairOf (← probableWithProvable H.f L e s seed a b bitlen (← chance L t) (← several (chance L t))
      (← check _).down)),
  op "probableWithProbable" do
    let (L, e, a, b, bitlen, t) := (← nat, ← nat, ← mod8, ← mod8, ← lengths, ← test)
    pure (pairOf (← probableWithProbable L e a b bitlen (← start _ t, ← start _ t)
      (← several do pure (← start _ t, ← start _ t)) (← chance L t) (← several (chance L t)) (← check _).down)),
  op "pss-sign" do
    let H ← signatureHash
    let (mgf, M, salt) := (← mask H, ← bytes, ← bytes)
    let K ← Rfc8017.privateKey (← rest some)
    pure [Rfc8017.octets (pssSign H mgf ⟨salt.length, (← check _).down⟩ K M (some (← vector? _ salt)) (← check _).down)],
  op "pss-verify" do
    let H ← signatureHash
    let (mgf, sLen, M, S, P) := (← mask H, ← nat, ← bytes, ← bytes, ← publicKey')
    pure [truth (pssVerify H mgf ⟨sLen, (← check _).down⟩ P M S (← check _).down)],
  op "pss-verify-any" do
    let H ← signatureHash
    let (mgf, M, S, P) := (← mask H, ← bytes, ← bytes, ← publicKey')
    pure [truth (pssVerifyAny H mgf P M S (← check _).down)],
  op "extract" do
    pure (refusal (fun (d, r) => [.bytes d, .bytes r, truth (padding r)]) (extract (← hash) (← oid) (← bytes))),
  op "pkcs-verify" do
    let (H, id, M, S, P) := (← hash, ← oid, ← bytes, ← bytes, ← publicKey')
    pure [truth (pkcsVerify H id P M S (← check _).down)],
  op "byReduction" do
    let (X, n, a, b) := (← bits, ← nat, ← int, ← nat)
    pure (refusal (fun x => [.int x.val]) (byReduction X n (a / b) (← check _).down)),
  op "byDiscarding" do pure (refusal (fun x => [.int x.val]) (byDiscarding (← bits) (← nat))),
  op "strength" do pure [Rfc8017.int (strength (← nat))],
  op "tableA2" (pure (tableA2.flatMap fun (p, a, b) => [.int (len p), .int a, .int b])),
  op "keyByReduction" do
    let ⟨_, D⟩ ← named
    let t ← nat
    pure (refusal (fun (d, Q) => .int d.val :: showPoint Q) (keyByReduction D t (← orFail bits) (← check _).down)),
  op "keyByRejection" do
    let ⟨_, D⟩ ← named
    pure (refusal (fun (d, Q) => .int d.val :: showPoint Q) (keyByRejection D (← orFail (vector _)))),
  op "secretByReduction" do let (n, t) := (← nat, ← nat); pure (status (secretByReduction n t (← orFail (vector _)))),
  op "secretByRejection" do let n ← nat; pure (status (secretByRejection n (← orFail (vector _)))),
  op "secret" do
    let (H, n) := (← hash, ← nat)
    pure [.int (← Deterministic.secret H (← scalar n) (← bits) (← check _).down).val],
  op "ecdsa-sign" do
    let ⟨_, D⟩ ← named
    let (H, M, d) := (← signatureHash, ← bytes, ← scalar D.n)
    pure (signature (← sign D (total H) M d (← several (orFail (scalar D.n))))),
  op "ecdsa-sign-digest" do
    let ⟨_, D⟩ ← domain
    let (M, d) := (← bits, ← scalar D.n)
    pure (signature (← sign D id M d (← several (orFail (scalar D.n))))),
  op "ecdsa-deterministic" do
    let ⟨_, D⟩ ← named
    let (H, M, d) := (← hash, ← bytes, ← scalar D.n)
    pure (signature (← signDeterministic D H M d (← check _).down (← check _).down)),
  op "ecdsa-deterministic-small" do
    let ⟨_, D⟩ ← domain
    let (H, M, d) := (← hash, ← bytes, ← scalar D.n)
    pure (signature (← signDeterministic D H M d (← check _).down (← check _).down)),
  op "ecdsa-verify" do
    let ⟨K, D⟩ ← named
    pure [truth (verify D (total (← signatureHash)) (← bytes) (← int) (← int) (← point K))],
  op "ecdsa-verify-digest" do
    let ⟨K, D⟩ ← domain
    pure [truth (verify D id (← bits) (← int) (← int) (← point K))]] ++
  eddsa "Ed25519" (fun _ => Ed25519) ++ eddsa "Ed25519ph" Ed25519ph ++ eddsa "Ed448" Ed448 ++ eddsa "Ed448ph" Ed448ph

end Run.Fips186Second
