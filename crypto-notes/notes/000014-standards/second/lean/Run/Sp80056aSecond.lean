import Run.Sp800186
import Run.Sp80056c
import Standards.Sp80056aSecond

/-! Names of groups and algorithms are given as bytes in ASCII. Domain parameters are the name of a group, or `ffc`
with `p q g`, or `ecc` with a domain as in Run/Domain.lean. A coordinate over a binary field is a bit string, or a
number that stands for its binary digits, at least `m` of them. A party is 0 for U and 1 for V. An error is `fail`
and the position of its cause in `Error`. Each name begins with `second.`. -/
namespace Run.Sp80056aSecond
open Standards Standards.Sp80056aSecond Standards.Sp80056c Run.Domain

def name : Reader String := do pure (.ofList ((← bytes).map fun b => .ofNat b.toNat))
def string : Reader Bits := do Modes.bits (← value)
def optional {α : Type} (x : Reader α) : Reader (Option α) := fun
  | .fail :: rest => some (none, rest)
  | args => (some <$> x) args
def integer : Reader Int := do
    let .int i ← value | failure
    pure i
def party : Reader Party := do pure (if ← flag then .V else .U)
def when {α : Type} (p : Bool) (x : Reader α) : Reader (p → α) :=
  if h : p then (fun a _ => a) <$> x else pure fun h' => absurd h' h
def many {α : Type} (x : Reader α) : Reader (List α) := do (List.range (← nat)).mapM fun _ => x

def shown {α : Type} (f : α → List Value) : Except Error α → List Value
  | .ok a => f a
  | .error e => [.fail, .int e.ctorIdx]

def group (p q g : Nat) : Option FFC :=
  if h : p ≠ 0 ∧ q ≠ 0 then some (@FFC.mk p q g ⟨h.1⟩ ⟨h.2⟩) else none

def primes : List (String × Nat) :=
  Rfc3526Second.groups.map (fun G => (s!"MODP-{G.b}", G.prime)) ++
  Rfc7919Second.groups.map fun G => (s!"ffdhe{G.b}", G.p)

def domains : Reader (FFC ⊕ Σ K, Domain K) := do
  match ← name with
  | "ffc" => pure (.inl (← group (← nat) (← nat) (← nat)))
  | "ecc" => pure (.inr (← domain))
  | s =>
    if let some D := Sp800186.curves.lookup s then pure (.inr D) else
      let p ← primes.lookup s
      pure (.inl (← group p (p / 2) 2))

def coordinate : (K : Fq) → Reader (ECC.Coordinate K)
  | Fq.prime _ => integer
  | .binary m .. => do
    match ← value with
    | .bits x => pure x
    | .int (.ofNat x) => pure (bitsMsb (.ofNat (max m (len x)) x))
    | _ => failure

structure Readable where
  S : Setting
  candidate : Reader S.Candidate
  strength : Option Strength
  listed : Decidable S.Listed

def setting (f : Readable → Reader (List Value)) : Reader (List Value) := do
  match ← domains with
  | .inl D => f ⟨ffc D, integer, D.strength, inferInstance⟩
  | .inr ⟨K, D⟩ => f ⟨ecc D, optional do pure (← coordinate K, ← coordinate K), ECC.strength D, inferInstance⟩

/-- A key that is taken as it comes, and one that has been validated in full. -/
def key (R : Readable) : Reader R.S.Key := do R.S.read (← R.candidate)
def static (R : Readable) : Reader (Except Error R.S.Key) := R.S.validate .full <$> R.candidate
def pair (R : Readable) : Reader (Pair R.S) := do pure ⟨← nat, ← key R⟩

def draw (n : Nat) : Reader (Draw n) := optional do vector? n (← bits)

/-- The draws after those given fail. -/
def draws (n : Nat) : Reader (Nat → Draw n) := do
    let l ← many (draw n)
    pure fun i => l[i]?.join

def scheme : Reader Scheme := do
  let (i, j, mqv) := (← nat, ← nat, ← flag)
  let sub ← [Subcategory.C2e2s, .C2e0s, .C1e2s, .C1e1s, .C0e2s].find? fun c => c.i = i ∧ c.j = j
  let primitive := if mqv then .MQV else .DH
  if h : _ then pure ⟨sub, primitive, h⟩ else failure

/-- 0 for none, 1 from U, 2 from V and 3 for both. -/
def direction : Reader Direction := do [.none, .from .U, .from .V, .both][← nat]?

def item : Reader Item := do
  match ← value with
  | .int (.ofNat w) => let x ← bytes; if h : _ then pure (.counted w x h) else failure
  | x => .fixed <$> Modes.bits x

def subfields {α : Type} (x : Reader α) : Reader (Subfields α) := do pure ⟨← x, ← x, ← x, ← optional x, ← optional x⟩

/-- A string, or `1 before ID_U ID_V after` with the ephemeral data after each identifier. -/
def info : Reader ((Party → Bits) → Bits) := do
  let .int 1 ← value | let x ← string; pure fun _ => x
  let (before, u, v, after) := (← string, ← string, ← string, ← string)
  pure fun E => concatenation {
    AlgorithmID := [.fixed before], PartyUInfo := [.fixed u, .fixed (E .U)], PartyVInfo := [.fixed v, .fixed (E .V)]
  } ++ after

/-- `Z` itself, a one-step method, or extraction and expansion by HMAC in feedback mode with the counter last. -/
def kdm (L : Nat) : Reader (KDM L) := do
  match ← name with
  | "Z" => pure fun Z _ => vector? L (Sp80056c.bits Z)
  | "one" =>
    let choice ← Run.Sp80056c.choices.lookup (← name)
    let some A ← choice L (2 ^ 20) (← many value) | failure
    oneStep A <$> info
  | _ =>
    let (s, salt, IV, info) := (← name, ← bytes, ← string, ← info)
    let H ← Sp800108.hashes.lookup s
    if h : _ ∧ _ then
      pure (twoStep (.HMAC H) {fields := [.value, .Context, .counter]} (mode := .feedback (some {r := 32})) ⟨salt, h.1⟩ IV
        (fun E => ⟨[], info E, []⟩) h.2)
    else failure

def mac : Reader MAC := do
  let s ← name
  if let some v := Sp800108.variants.lookup s then
    let n ← nat
    if h : _ then pure (KMAC v n (ascii ['K', 'C']) h) else failure
  else
    ((Sp800108.hashes.map fun (s, H) => ("HMAC-" ++ s, HMAC H)) ++
      [("CMAC-AES128", Sp80056aSecond.AES_128_CMAC), ("CMAC-AES192", Sp80056aSecond.AES_192_CMAC),
       ("CMAC-AES256", Sp80056aSecond.AES_256_CMAC)]).lookup s

def both {α : Type} (x : Reader α) : Reader (Party → α) := do
    let (u, v) := (← x, ← x)
    pure fun | .U => u | .V => v

def confirmation : Reader Confirmation := do pure ⟨← mac, ← nat, ← nat, ← both string, ← both bytes⟩

def out (x : Bits) : Value := Fips180.output x

/-- The domain, scheme, direction, party and validation, `L` and the method, and then the view. -/
def transaction {α : Type} (n : Reader (α × Nat))
    (f : (a : α × Nat) → Direction → Party → Vector Bool a.2 → (Party → Bits) → Reader (List Value)) :
    Reader (List Value) := setting fun R => do
  let (σ, d, A, full, a) := (← scheme, ← direction, ← party, ← flag, ← n)
  let v := if full then Validation.full else .part
  have := R.listed
  if h : (∀ P, d.provides P → σ.sub.static P) ∧ (v = .part → R.S.Listed) then
    let t : Terms R.S σ a.2 := ⟨d, h.1, v, h.2, ← kdm a.2⟩
    let own : Keys .. := ⟨← when _ (pair R), ← when _ (pair R)⟩
    let (nonce, peer) := (← when _ string, ← when _ (static R))
    let (ephemeral, peerNonce) := (← when _ (optional R.candidate), ← when _ (optional string))
    match provided _ peer >>= fun peer => actions R.S σ t A ⟨own, nonce, ⟨peer, ephemeral⟩, peerNonce⟩ with
    | .ok (DKM, E) => f a d A DKM E
    | .error e => do set ([] : List Value); pure (shown (fun _ : Unit => []) (.error e))
  else do set ([] : List Value); pure [.fail]

/-- The parameters of key confirmation and the length of `KeyData` stand in the place of `L`. -/
def confirmed (name : String) (f : (C : Confirmation) → Direction → Party → (n : Nat) → Vector Bool (C.μ + n) →
    (Party → Bits) → Reader (List Value)) : Op :=
  op name <| transaction (do let (C, n) := (← confirmation, ← nat); pure ((C, n), C.μ + n)) fun ((C, n), _) d A DKM E => do
    f C d A n (← vector? (C.μ + n) DKM) E

def schemes : List Op := [
  op "second.actions" (transaction (do pure ((), ← nat)) fun _ _ _ DKM E => pure [out DKM, out (E .U), out (E .V)]),
  confirmed "second.MacData" fun C d _ _ _ E => do pure [out (MacData d C.ID E C.Text (← party))],
  confirmed "second.provide" fun C d A _ DKM E => pure [(C.MacTag d DKM E A).elim .fail out],
  confirmed "second.accept" fun C d A _ DKM E => do pure (shown (fun x => [out x]) (C.accept d DKM E A (← when _ string)))]

/-- 5.6 and 5.7 under the names of the text. -/
def named : List Op := [
  op "second.pair" <| setting fun R => do
    let (N, P) := (← nat, ← nat)
    let consistent := (R.S.read (← R.candidate)).any fun Q => @decide (Pair.Consistent ⟨P, Q⟩) (R.S.equal ..)
    pure [truth (@decide (R.S.ValidPrivate N P) instDecidableAnd), truth consistent],
  op "second.validate" do
    match ← domains, ← flag with
    | .inl D, true => pure (shown (fun y => [.int y.val]) (D.fullValidation (← integer)))
    | .inl D, false =>
      let y ← integer
      pure (if h : D.safeStrength.isSome then shown (fun y => [.int y.val]) (D.partialValidation h y) else [.fail])
    | .inr ⟨K, D⟩, full =>
      let Q ← optional do pure (← coordinate K, ← coordinate K)
      pure (shown (showPoint ∘ some) (if full then ECC.fullValidation D Q else ECC.partialValidation D Q)),
  op "second.DH" do
    match ← domains with
    | .inl D => pure (shown (fun z => [.bytes z.toList]) (D.DH (← nat) (← elem (.prime D.p))))
    | .inr ⟨K, D⟩ => pure (shown (fun z => [.bytes z.toList]) (ECC.CDH D (← nat) (← elem K, ← elem K))),
  op "second.MQV" do
    match ← domains with
    | .inl D =>
      let y := elem (.prime D.p)
      pure (shown (fun z => [.bytes z.toList]) (D.MQV (← nat) (← y) ⟨← nat, ← y⟩ (← y)))
    | .inr ⟨K, D⟩ =>
      let Q := do pure (← elem K, ← elem K)
      pure (shown (fun z => [.bytes z.toList]) (ECC.MQV D (← nat) (← Q) ⟨← nat, ← Q⟩ (← Q))),
  op "second.avf" do
    let .inr ⟨K, D⟩ ← domains | failure
    pure [.int (ECC.avf D (← elem K, ← elem K))],
  op "second.extraBits" do
    match ← domains with
    | .inl D =>
      let (N, s) := (← nat, ← nat)
      pure (shown (fun (x, y) => [.int x, .int y.val]) (D.extraBits N s (← draw _)))
    | .inr ⟨_, D⟩ => pure (shown (fun (d, Q) => .int d :: showPoint Q) (ECC.extraBits D (← nat) (← draw _))),
  op "second.candidates" do
    match ← domains with
    | .inl D =>
      let (N, s) := (← nat, ← nat)
      shown (fun (x, y) => [.int x, .int y.val]) <$> D.candidates N s (← draws _)
    | .inr ⟨_, D⟩ => shown (fun (d, Q) => .int d :: showPoint Q) <$> ECC.candidates D (← nat) (← draws _),
  op "second.choices" do
    let .inl D ← domains | failure
    let (N, s) := (← nat, ← nat)
    pure [truth (@decide (D.SafeChoice N s) instDecidableAnd), truth (@decide (D.SizedChoice N s) instDecidableAnd)]]

def ops : List Op := schemes ++ named ++ (schemes ++ named).map Run.Sp80056c.verify ++ [
  op "second.strength" (setting fun R => pure [R.strength.elim .fail (.int ·.val)]),
  op "second.lengths" do
    let x ← nat
    pure ([len x, ceilLog 2 x, ceilLog 4 x, byteLength x].map fun n : Nat => .int n),
  op "second.T" do pure [.bits (T (← nat) (← bits))],
  op "second.integerToBytes" do
    let (C, n) := (← nat, ← nat)
    pure [if h : _ then .bytes (integerToBytes C n h) else .fail],
  op "second.element" do
    let α ← elem (← field)
    pure [.int (elementToInteger α).val, .bytes (elementToBytes (elementToInteger α))],
  op "second.bitsToInteger" do
    let b ← bits
    pure [.int (bitsToInteger (first b.length b))],
  op "second.concatenation" do
    let (F, required) := (← subfields (many item), ← both (many item))
    pure [.bits (concatenation F), truth (@decide (Conforms F required) instDecidableAnd)],
  op "second.asn1" do pure [(asn1 (← subfields (.octetString <$> bytes))).elim .fail out],
  op "second.tag" do
    let (C, d, P) := (← confirmation, ← direction, ← party)
    let (K, E) := (← string, ← both string)
    let X := MacData d C.ID E C.Text P
    pure [out X, (C.mac.tag C.MacTagBits K X).elim .fail out],
  op "second.mac" do
    let (C, target) := (← confirmation, ← nat)
    have : Decidable (C.Approved target) := by unfold Confirmation.Approved Supports; infer_instance
    pure [.int C.mac.MacOutputBits, .int C.mac.max.val, truth (C.Approved target)],
  op "second.valid" do
    let .inl D ← domains | failure
    have : Decidable D.Valid := by unfold FFC.Valid IsPrime; infer_instance
    pure [truth D.Valid],
  op "second.nonces" do
    let (σ, d) := (← scheme, ← direction)
    pure ([decide (∀ P, d.provides P → σ.sub.static P), givesNonce σ.sub d .U, givesNonce σ.sub d .V].map truth ++
      [Party.U, .V].flatMap fun A => [truth (@decide (AssuresStatic σ d A) instDecidableAnd),
        truth (@decide (AssuresEphemeral σ d A) instDecidableAnd)])]

end Run.Sp80056aSecond
