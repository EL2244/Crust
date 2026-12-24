import Run.Domain
import Standards.Sp800208Second

/-! Each name begins with `second.`. A hash function is its rank, and an LMS or LM-OTS set its identifier. A shape is
`0 id` for XMSS, `1 id` for XMSS^MT, or `2 f k d OID`. A draw is bytes or `fail`. -/
namespace Run.Sp800208Second
open Standards Standards.Sp800208Second Run.Domain
open Rfc8391 (𝔹)

def fin (m : Nat) : Reader (Fin m) := do let x ← nat; if h : x < m then pure ⟨x, h⟩ else failure
def fn : Reader Fn := do Fn.all[← nat]?
def string (n : Nat) : Reader (𝔹 n) := do vector? n (← bytes)
def strings (k n : Nat) : Reader (Vector (𝔹 n) k) := Rfc8391.array <$> string (k * n)
def draw (ℓ s : Nat) : Reader (Draw ℓ s) := do
  match ← value with
  | .fail => pure ⟨s, Nat.le_refl s, none⟩
  | .bytes x => pure ⟨s, Nat.le_refl s, ← vector? ℓ x⟩
  | _ => failure
def times {α : Type} (k : Nat) (r : Reader α) : Reader (List α) := (List.range k).mapM fun _ => r
def several {α : Type} (r : Reader α) : Reader (List α) := do times (← nat) r
def text (s : String) : Value := .bytes (s.toList.map fun c => .ofNat 8 c.toNat)
def optional (x : Option Nat) : Value := x.elim .fail (.int ·)

/-- A refusal is `fail` and its number. -/
def result {α : Type} (x : Except Refusal α) (f : α → List Value) : List Value :=
  match x with
  | .ok a => f a
  | .error why => [.fail, .int (List.idxOf why [.generator, .exhausted, .length, .unsigned])]

/-- A function on short inputs. -/
def short (f : Fn) (t : Fin 5) (M : Bytes) : 𝔹 f.n :=
  if h : f.Takes _ then f.keyed t [] M h else .replicate _ 0
def plain (f : Fn) (M : Bytes) : 𝔹 f.n := if h : _ then f.hash M h else .replicate _ 0

def ots : Reader OtsSet := do let i ← nat; OtsSet.all.find? (·.id = i)
def lms : Reader LmsSet := do let i ← nat; LmsSet.all.find? (·.id = i)
def instance' : Reader Lms := do
  let (l, o) := (← lms, ← ots)
  if h : _ then pure ⟨o, l, h⟩ else failure

def shape : Reader Shape := do
  match ← nat with
  | 0 => let i ← nat; (·.shape) <$> XmssSet.all.find? (·.id = i)
  | 1 => let i ← nat; (·.shape) <$> MtSet.all.find? (·.id = i)
  | _ =>
    let (f, k, d, OID) := (← fn, ← nat, ← nat, ← nat)
    if h : _ then pure ⟨f, k, d, .ofNat 32 OID, h⟩ else failure

def place (S : Shape) : Reader (Place S) := do let L ← fin S.d; pure ⟨L, ← fin _⟩
def key (S : Shape) : Reader (Public S) := do
  let x ← string (4 + S.f.n + S.f.n)
  pure ⟨Rfc8391.part x 4 _, Rfc8391.part x (4 + S.f.n) _⟩

/-- `idx`, `S_XMSS`, `SK_PRF`, the root and `SEED`. -/
def module {S : Shape} (P : Place S) : Reader (Module S) := do
  let (idx, S_XMSS, SK_PRF, root, SEED) := (← nat, ← string _, ← string _, ← string _, ← string _)
  if h : idx - P.t * 2 ^ S.k < _ then pure ⟨⟨P, S_XMSS, SEED⟩, SK_PRF, root, ⟨_, h⟩⟩ else failure
def state {S : Shape} (K : Module S) : List Value :=
  [.int (K.place.t.val * 2 ^ S.k + K.spent.val), .bytes K.SK_PRF, .bytes K.root, .bytes K.SEED]

def signature (S : Shape) : Reader (Signature S) := do
  let x ← bytes
  let width := ceilDiv S.h 8
  let idx := natOfBytesBE (x.take width)
  let rest := x.drop (width + S.f.n)
  let len := @Rfc8391.len S.f.rfc.toWOTS
  if h : _ then pure ⟨⟨idx, h⟩, ← vector? _ (x.extract width (width + S.f.n)),
    Rfc8391.array (← vector? _ (rest.take (len * S.f.n))), Rfc8391.array (← vector? _ (rest.drop (len * S.f.n)))⟩
  else failure
def whole {S : Shape} (Sig : Signature S) : Value := .bytes (Sig.bytes (ceilDiv S.h 8) (by unfold ceilDiv; omega))

def verifier (name : String) (f : Bytes → Bytes → (M : Bytes) → M.length < Rfc8554.limit → Bool) : Op := op name do
  let (pub, S, M) := (← bytes, ← bytes, ← bytes)
  if h : _ then pure [truth (f pub S M h)] else failure

def event : Reader Event := do
  match ← value with
  | .int (.ofNat leaf) => pure (.accept leaf)
  | .bits [] => pure .store
  | .bytes [] => pure .export
  | _ => pure .powerLoss

def ops : List Op := [
  op "second.T192" do let X ← bits; if h : _ then pure [.bits (T192 X h)] else failure,
  op "second.hash" do let f ← fn; pure [.int f.rank.val, .int f.n, .bytes (plain f (← bytes))],
  op "second.chain" do
    let (f, b + 1) := (← fn, ← nat) | failure
    let (N, x, s) := (← fin (b + 1), ← string f.n, ← string f.n)
    let H (x : 𝔹 f.n) := plain f x
    let pub := Winternitz.pub H (b + 1) x
    pure [.bytes pub, .bytes (Winternitz.sign H x N).toList, truth (Winternitz.Valid H pub N s)],
  op "second.digits" do
    let (b + 1, c) := (← nat, ← nat) | failure
    let N ← several (fin (b + 1))
    pure (.int (Winternitz.checksum N) :: (Winternitz.digits c N).map (.int ·.val)),
  op "second.prefixed" do
    let f ← fn
    pure [.bytes (Winternitz.prefixed (plain f) (← several bytes) (← string f.n))],
  -- The tree of Figure 4 over the given keys: the root, the path, and the root from another key.
  op "second.merkle" do
    let (f, h, i, keys, other) := (← fn, ← nat, ← nat, ← several bytes, ← bytes)
    let T : Merkle (𝔹 f.n) := ⟨fun i => plain f (keys.getD i []), fun _ _ l r => plain f (l ++ r : 𝔹 _)⟩
    pure [.bytes (T.node h 0), .bytes (T.path h i).flatten,
      .bytes (Merkle.climb T.join (T.path h i) i (plain f other) h (Nat.le_refl h)).toList],
  op "second.masked" do
    let f ← fn
    pure [.bytes (masked (short f) (← bytes) (← bytes) (← bytes) (← string f.n))],
  op "second.ots" do
    let s : OtsSet := ⟨← fn, ← fin 4⟩
    pure [text s.name, optional s.printed, .int s.id, .int s.f.n, .int s.w, .int s.p, .int s.rfc.ls,
      .int s.signatureBytes],
  op "second.lms" do
    let s : LmsSet := ⟨← fn, ← fin 5⟩
    pure [text s.name, optional s.printed, .int s.id, .int s.f.n, .int s.h, .int s.pathBytes, .int s.publicKeyBytes],
  op "second.wots" do let f ← fn; pure [text f.wotsName, .int f.wotsId, .int f.n, .int f.rfc.w, .int f.len],
  op "second.xmss" do let s : XmssSet := ⟨← fn, ← fin 3⟩; pure [text s.name, .int s.id, .int s.h],
  op "second.mt" do
    let s : MtSet := ⟨← fn, ← fin 8⟩
    pure [text s.name, .int s.id, .int s.h, .int s.d, .int s.indexBytes, .int s.reducedStrings],
  op "second.Hss.Approved" do pure [truth (Hss.Approved (← several do pure (← nat, ← instance')))],
  op "second.keyed" do
    let (f, t, KEY, M) := (← fn, ← fin 5, ← bytes, ← bytes)
    if h : f.Takes _ then pure [.bytes (f.keyed t KEY M h)] else failure,
  op "second.Lms.keyGen" do
    let P ← instance'
    let (SEED, I) := (← draw _ _, ← draw _ _)
    pure (result (P.keyGen I SEED) fun K => [.bytes K.publicKey, .int K.q.val]),
  op "second.Lms.sign" do
    let P ← instance'
    let (SEED, I) := (← string _, ← string _)
    let K : P.Key := ⟨I, SEED, ← fin _⟩
    pure (result (K.sign (← bytes) (← draw _ _)) fun (S, K) => [.bytes S, .int K.q.val]),
  op "second.Hss.keyGen" do
    let levels ← several do
      let P ← instance'
      pure (⟨P, ← draw _ _, ← draw _ _⟩ : (P : Lms) × P.lms.f.Draw × Draw 16 128)
    pure (result (Hss.keyGen (fun i => levels[i].1) (fun i : Fin levels.length => levels[i].2.2) fun i => levels[i].2.1)
      fun keys => keys.toList.map fun K => .bytes K.2.publicKey),
  op "second.Hss.device" do
    pure [.bytes (Hss.publicKey (← bytes)), .bytes (Hss.signature (← bytes) (← bytes) (← bytes))],
  verifier "second.Lms.verify" @Lms.verify,
  verifier "second.Hss.verify" @Hss.verify,
  op "second.sk" do
    let S ← shape
    let T : Tree S := ⟨← place S, ← string _, ← string _⟩
    pure [.bytes (T.sk (← nat) (← nat))],
  op "second.keyGen" do
    let S ← shape
    let (P, PK_MT, S_XMSS, SEED, SK_PRF) := (← place S, ← key S, ← draw _ _, ← draw _ _, ← draw _ _)
    pure (result (keyGen S_XMSS SK_PRF (if h : _ then .below P h PK_MT else .top SEED)) fun K =>
      state K ++ [Value.bytes K.public.bytes]),
  op "second.sign" do
    let (S, M) := (← shape, ← bytes)
    pure (result ((← module (← place S)).sign M) fun (Sig, K) => state K ++ [whole Sig]),
  -- A key of XMSS, and its signature with a given index.
  op "second.XMSS" do
    let S ← shape
    let (S_XMSS, SK_PRF, SEED, spent, M) := (← draw _ _, ← draw _ _, ← draw _ _, ← fin _, ← bytes)
    if h : S.h ≤ 8 * 4 then
      pure (result (do let K ← keyGen S_XMSS SK_PRF (.top SEED); pure (K, ← {K with spent}.sign M)) fun (K, Sig, _) =>
        [.bytes K.public.bytes, .bytes (Sig.bytes 4 h)])
    else failure,
  op "second.XMSS.verify" do
    let S ← shape
    let (Sig, M, PK) := (← string _, ← bytes, ← string _)
    if h : S.f.Takes (S.f.pad + 3 * S.f.n + M.length) then
      pure [.bits [@Rfc8391.XMSS_verify S.xmss Sig M PK h]]
    else failure,
  op "second.XMSSMT.verify" do
    let S ← shape
    let (Sig, M, PK) := (← string _, ← bytes, ← string _)
    if h : S.f.Takes (S.f.pad + 3 * S.f.n + M.length) then
      pure [.bits [@Rfc8391.XMSSMT_verify S.xmssmt Sig M PK h]]
    else failure,
  -- The draws for the top key, and for each request its draws and the number of indices passed over.
  op "second.Device.keyGen" do
    let (S, count) := (← shape, ← nat)
    let (S_XMSS, SEED, SK_PRF) := (← draw _ _, ← draw _ _, ← draw _ _)
    let requests ← several do pure (← draw S.f.n (8 * S.f.n), ← draw S.f.n (8 * S.f.n), ← nat)
    let none' : S.f.Draw := ⟨_, Nat.le_refl _, none⟩
    let at' (j : Nat) := requests.getD j (none', none', 0)
    if two : _ then
      pure (result (do
        let top ← keyGen S_XMSS SK_PRF (.top SEED)
        pure (top, ← Device.keyGen (at' · |>.2.2) two top count (at' · |>.1) (at' · |>.2.1))) fun (top, bottoms, _) =>
          Value.bytes top.public.bytes :: bottoms.map (whole ∘ Device.Bottom.SigPK) ++
            bottoms.flatMap (state ∘ Device.Bottom.module))
    else failure,
  op "second.Device.target" do
    let (skip, k, j) := (← several nat, ← nat, ← nat)
    pure (.int (Device.target (skip.getD · 0) j) :: (Device.answered (skip.getD · 0) k).map (.int ·.val)),
  op "second.Device.sign" do
    let (S, M) := (← shape, ← bytes)
    let K ← module ⟨⟨0, S.range.2.2.1⟩, ← fin _⟩
    let SigPK ← several (signature S)
    pure (result (do Device.sign SigPK (← K.sign M).1) fun Sig => [.bytes Sig]),
  op "second.exports" do
    let c : Counter := ⟨← nat, none⟩
    pure ((c.exports (← several event)).elim [.fail] (·.map fun q : Nat => .int q)),
  op "second.supports" do
    let (o, l, o') := (← several ots, ← several lms, ← several ots)
    pure [truth (SupportsLms o l), truth (SupportsOne l), truth (Generates o o')]]

end Run.Sp800208Second
