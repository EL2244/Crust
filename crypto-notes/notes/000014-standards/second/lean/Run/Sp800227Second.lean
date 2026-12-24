import Run.Domain
import Standards.Sp800227Second

/-! Each name begins with `second.`. A string is given as bits or as bytes, and shown as bytes if it has whole bytes.
The protocols run on small schemes made from SHA-256, and each part of a message arrives changed by a given mask. -/
namespace Run.Sp800227Second
open Standards Standards.Sp800227Second Run.Domain
open Prob (random)

def str : Reader Bits := do
  match ← value with
  | .bits x => pure x
  | .bytes x => pure (bitsOfBytesMsb x)
  | _ => failure
def several {α : Type} (r : Reader α) : Reader (List α) := do (List.range (← nat)).mapM fun _ => r
def fin (m : Nat) : Reader (Fin m) := do let x ← nat; if h : x < m then pure ⟨x, h⟩ else failure
def shown (x : Bits) : Value :=
  if h : x.length = 8 * (x.length / 8) then .bytes (bytesOfBitsMsb (first _ x (Nat.le_of_eq h.symm))) else .bits x

/-- A stop is `fail` and its number. -/
def det {α : Type} (f : α → List Value) : Det α → List Value
  | .ok a => f a
  | .error why => [.fail, .int (List.idxOf why [.generator, .refused, .endless])]
def key (x : Det Bits) : List Value := det (fun K => [shown K]) x
/-- The result on the coins that the next argument gives, and the number of coins left. -/
def run {α : Type} (A : Prob α) (f : α → List Value) : Reader (List Value) := do
  pure (det (fun (a, rest) => f a ++ [.int rest.length]) (A.run (← str)))
def fraction (x : Rat) : List Value := [.int x.num, .int x.den]

def sha (x : Bits) : Bits := if h : _ then (Fips180.SHA256 x h).toList else []
def xor (x y : Bits) : Bits := x.zipIdx.map fun (b, i) => b ^^ y.getD i 0
def mask : Reader (Bits → Bits) := do let m ← str; pure (xor · m)

def sym : Sym where
  Encrypt K m := do let r ← random 8; return r ++ xor m (sha (K ++ r))
  Decrypt K c := if c.length < 8 then .error .refused else .ok (xor (c.drop 8) (sha (K ++ c.take 8)))
/-- The first bit of a ciphertext must be the constant `a`. -/
def pke (a : Bool) : PKE where
  ParamSets := Unit
  EK _ := Bits
  DK _ := Bits
  C _ := Bits
  KeyGen _ := (fun r => (r.toList, r.toList.map not)) <$> random 16
  Encrypt _ ek m := (a :: ·) <$> sym.Encrypt ek m
  Decrypt _ dk c := if c.head? = some a then sym.Decrypt (dk.map not) c.tail else .error .refused
abbrev kem (a : Bool := 0) : KEM := KEMFROMPKE (pke a) fun _ => 40
def wire (a : Bool := 0) (p : (kem a).ParamSets) : Wire (kem a) p := ⟨id, id⟩
def mac : MAC := (Algorithm.HMAC .SHA_256).MacTag 64 (by decide)
def hash (x : Bits) : Det Bits := .ok (sha x)
def opening : Opening Bits := fun cert =>
  if cert.take 8 = (sha (cert.drop 8)).take 8 then .ok (cert.drop 8) else .error .refused
def signatures : Signatures :=
  ⟨Bits, Bits, fun sk m => do let r ← random 8; return r ++ sha (sk ++ r ++ m),
    fun vk σ m => σ.drop 8 = sha (vk.map not ++ σ.take 8 ++ m)⟩
/-- Each string after its length in one byte. -/
def counted (x : List Bits) : Bits := x.flatMap fun s => bitsMsb (BitVec.ofNat 8 s.length) ++ s
def both : Choice (kem 0) (kem 1) := ⟨fun _ => True, fun _ => List.map not, fun _ => List.map not⟩

def role : Reader Role := do pure (if ← flag then .D else .E)
def parameters : Reader ML_KEM.ParamSets := do
  [(512, .ML_KEM_512), (768, .ML_KEM_768), (1024, .ML_KEM_1024)].lookup (← nat)

/-- A row of Table 1, with the open inputs. -/
def algorithm : Reader Algorithm := do
  let row ← nat
  if let some h := [Hmac.SHA_256, .SHA_512_256, .SHA_384, .SHA_512, .SHA3_256, .SHA3_384, .SHA3_512][row]? then
    pure (.HMAC h)
  else if row < 9 then pure (.KMAC (if row = 7 then .KMAC128 else .KMAC256) (← fin _) (← str))
  else if row < 12 then pure (.CMAC (.ofNat 3 row))
  else pure (.GMAC (.ofNat 3 row) (← str))

def P256 : Curve := ⟨_, Sp800186.P256, 128, .fully⟩
def oneStep (FixedInfo : Bits) : Sp80056a.KeyDerivation 256 :=
  Sp80056a.oneStep (Sp80056c.Option1 Sp80056c.SHA_256 (2 ^ 32) (by simp [Sp80056c.SHA_256])) FixedInfo

/-- A run of a KEM on the small schemes: the keys, the ciphertext, and what arrives. -/
def exchange (name : String) (Γ : KEM) (p : Γ.ParamSets) (W : Wire Γ p) : Op := op name do
  run (do let (ek, dk) ← Γ.KeyGen p; let (K, c) ← Γ.Encaps p ek; pure (W.ek ek, W.c c, K, Γ.Decaps p dk c))
    fun (ek, c, K, K') => [shown ek, shown c, shown K] ++ key K'

def ops : List Op := [
  op "second.random" do let n ← nat; run (Prob.randomBytes n) fun x => [.bytes x],
  op "second.DONOTUSE" do
    let (r, s) := (← nat, ← nat)
    run ((DONOTUSE r s).experiment ()) fun (K, K') => [shown K, shown K'],
  -- The probabilities of agreement, and of winning by comparing the key with the ciphertext or with an answer.
  op "second.Pr" do
    let (r, s) := (← nat, ← nat)
    let Γ := DONOTUSE r (s + 1)
    let other (c : Vector Bool (s + 1)) : {c' // c' ≠ c} := ⟨c.set 0 (!c[0]), fun e => by simpa using congrArg (·[0]) e⟩
    pure (fraction ((Γ.experiment ()).Pr fun (K, K') => K = K') ++
      fraction ((Γ.challenge () (allowed := fun _ _ => False) fun _ c K => .guess (K ≠ Vector.toList c)).Pr id) ++
      fraction ((Γ.challenge () (allowed := fun c c' => c' ≠ c) fun _ c K => .ask (other c) fun
        | .ok K' => if K.tail = K'.tail then .flip .guess else .guess 1
        | _ => .guess 0).Pr id)),
  exchange "second.KEMFROMPKE" kem () (wire 0 ()),
  exchange "second.retaining" (kem 1).retaining () ⟨id, id⟩,
  exchange "second.derived" (kem.derived hash) () ⟨id, id⟩,
  exchange "second.composite" (composite both (KeyCombine hash counted wire (wire 1) fun _ => [1, 0, 1]))
    ⟨((), ()), trivial⟩ (.composite (wire 0 ()) (wire 1 ())),
  exchange "second.keysOnly" (composite both (keysOnly hash List.flatten)) ⟨((), ()), trivial⟩
    (.composite (wire 0 ()) (wire 1 ())),
  op "second.retained" do run ((kem 1).retaining.KeyGen ()) fun (ek, dk, ek') => [shown ek, shown dk, shown ek'],
  op "second.establish" do
    let (a, b) := (← mask, ← mask)
    run (kem.establish () a b) fun (KA, KB) => key KA ++ [shown KB],
  op "second.segments" do
    let K ← str
    let s ← several do let (a, b) := (← nat, ← nat); if h : _ then pure (⟨a, b, h⟩ : Segment K.length) else failure
    pure (truth (@decide (Segment.Apart s) (List.instDecidablePairwise ..)) :: s.map fun s => shown (s.of K)),
  op "second.strength" do
    let (a, b, c) := (← nat, ← nat, ← several nat)
    pure [.int (derivedStrength a b c.head?)],
  op "second.label" do pure [.bytes (label (← flag) (← role))],
  op "second.MAC_Data" do
    let (second, P, s) := (← flag, ← role, ← nat)
    let (IDE, IDD, c, fresh, ExtraE, ExtraD) := (← str, ← str, ← str, ← str, ← str, ← str)
    let pick (e d : Bits) : Role → Bits | .E => e | .D => d
    let data (x : Fresh s) := shown (MAC_Data second P ⟨pick IDE IDD, x.Eph c, pick ExtraE ExtraD⟩)
    pure [data (.ephemeral fresh), if h : _ then data (.nonce fresh h) else .fail],
  op "second.parse" do pure (det (fun (a, b) => [shown a, shown b]) (parse (← nat) (← str))),
  op "second.confirmation" do
    let (derive, μ, IDA, ExtraA, IDB, ExtraB) := (← flag, ← nat, ← str, ← str, ← str, ← str)
    let (a, b, c, d, e, f, g) := (← mask, ← mask, ← mask, ← mask, ← mask, ← mask, ← mask)
    run (confirmation (wire 0 ()) (if derive then hash else pure) μ mac IDA ExtraA IDB ExtraB
      (Prod.map a (Prod.map b c)) (Prod.map d (Prod.map e (Prod.map f g)))) fun (A, B) => key A ++ [shown B],
  op "second.possession" do
    let (ek, dk, ID, a, b) := (← str, ← str, ← str, ← mask, ← mask)
    run (possession (Γ := kem) (p := ()) sym hash (fun (ek : Bits) ID => do return ek ++ ID ++ (← random 8)) ek dk ID
      (Prod.map a b)) fun cert => [shown cert],
  op "second.combine" do
    let (FixedInfo, S) := (← str, ← several bytes)
    pure (key (combine (oneStep FixedInfo) List.flatten S)),
  op "second.approved" do
    let a ← several flag
    pure [truth (Approved.SP800_56C a), truth (Approved.SP800_133 a)],
  op "second.ECDH" do
    let Γ := ECDH_KEM (oneStep (← str))
    run (do let (ek, dk) ← Γ.KeyGen P256; let (K, c) ← Γ.Encaps P256 ek; pure (ek, c, K, Γ.Decaps P256 dk c))
      fun (ek, c, K, K') => showPair ek ++ showPair c ++ [shown K] ++ key K',
  op "second.ECDH.foreign" do
    let Q ← pair
    let Γ := ECDH_KEM (oneStep [])
    run (do let (_, dk) ← Γ.KeyGen P256; pure (Γ.Decaps P256 dk Q)) key,
  op "second.ECDH.Encaps" do let Q ← pair; run ((ECDH_KEM (oneStep [])).Encaps P256 Q) fun (K, _) => [shown K],
  -- The key pair `n`, `e`, `d`, from a generator that serves three strings.
  op "second.RSASVE" do
    let (n + 1, e + 1, d + 1, change) := (← nat, ← nat, ← nat, ← mask) | failure
    let n : Rfc8017.Positive := ⟨n + 1, by omega⟩
    let Γ := RSASVE_KEM (fun _ _ => pure (⟨n, ⟨e + 1, by omega⟩⟩, .basic ⟨n, ⟨d + 1, by omega⟩⟩))
      (fun ℓ => (·[·]?) <$> (List.range 3).mapM fun _ => Prob.randomBytes ℓ) hash
    let p : Γ.ParamSets := ⟨(2048, 65537), by decide⟩
    let arrives (C : Bytes) := bytesOfBitsMsb (first (8 * C.length) (change (bitsOfBytesMsb C) ++ bitsOfBytesMsb C))
    run (Γ.establish p id (arrives ·)) fun (KA, KB) => key KA ++ [shown KB],
  op "second.ML-KEM.KeyGen" do run (ML_KEM.checked.KeyGen (← parameters)) fun (ek, dk) => [.bytes ek, .bytes dk],
  op "second.ML-KEM.Encaps" do
    run (ML_KEM.checked.Encaps (← parameters) (← bytes)) fun (K, c) => [shown K, .bytes c],
  op "second.ML-KEM.Decaps" do pure (key (ML_KEM.checked.Decaps (← parameters) (← bytes) (← bytes))),
  op "second.send" do
    let (m, a, b, c) := (← str, ← mask, ← mask, ← mask)
    run ((KD_PKE kem sym).send () m a (Prod.map b c)) fun m => [shown m],
  op "second.unilateral" do
    let (dk, cert, a, b) := (← str, ← str, ← mask, ← mask)
    run (unilateral (wire 0 ()) mac dk cert opening a b) fun (A, B) => shown A :: key B,
  op "second.ephemeral" do
    let (vk, sk, cert, a, b, c, d) := (← str, ← str, ← str, ← mask, ← mask, ← mask, ← mask)
    run (ephemeral (Γ := kem) (p := ()) signatures (fun ek vk c cert => counted [ek, vk, c, cert])
      (hash · >>= parse 128) vk sk cert opening a (Prod.map b (Prod.map c d))) fun (A, B) =>
        det (fun (x, y) => [shown x, shown y]) A ++ [shown B.1, shown B.2],
  op "second.staticEphemeral" do
    let (dk, cert, a, b, c) := (← str, ← str, ← mask, ← mask, ← mask)
    run (staticEphemeral (Γ := kem) (p := ()) (hash ∘ counted) dk cert opening (Prod.map a b) c) fun (A, B) =>
      key A ++ key B,
  op "second.bilateral" do
    let (dkA, dkB, certA, certB, a, b, c, d) := (← str, ← str, ← str, ← str, ← mask, ← mask, ← mask, ← mask)
    run (bilateral (Γ := kem) (ΓA := kem 1) (ΓB := kem.derived hash) (p := ()) (pA := ()) (pB := ()) (hash ∘ counted)
      dkA dkB certA certB opening opening (Prod.map a b) (Prod.map c d)) fun (A, B) => key A ++ key B,
  op "second.Permits" do let a ← algorithm; pure [.int a.MacOutputBits, truth (a.Permits (← nat) (← nat))],
  op "second.MacTag" do
    let (a, n, K, data, t) := (← algorithm, ← nat, ← str, ← str, ← str)
    if h : _ then pure (key (a.MacTag n h K data) ++ det (fun _ => []) ((a.MacTag n h).Ver K data t)) else pure [.fail],
  op "second.nonce" do
    let (s, a, b) := (← nat, ← nat, ← nat)
    pure [truth (RandomNonce.Adequate s a b), truth (RandomNonce.Preferred s a b)],
  op "second.Stamped" do pure [truth (Stamped (← several do pure (← nat, ← nat)))]]

end Run.Sp800227Second
