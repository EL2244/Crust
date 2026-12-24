import VrfRefine.Rotatable.Statement.Calls
import Vrf.Transparency.Statement.Bytes.Scheme
/-! # The crate rotatable-vrf computes the scheme of Vrf.Transparency.Bytes

Each claim says that the calls return, so that they neither panic nor overflow, and that their result is the value of the
model on the table g, for all outside calls that compute g. Answers of the table have at least 2^25 bits. The translation is that of
the portable backend, and failures to allocate memory are outside it. -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes)
open Common (Bytes)
variable {cap : ℕ} (g : Table cap)

def size (long : Bool) : ascon.KeySize := if long then .Bits136 else .Bits128
def parity (odd : Bool) : keys.Parity := if odd then .Odd else .Even
def lab (y : keys.Label) : F320 := el (number (bytes y.val))
def opt {α : Type} : core.result.Result α error.Error → Option α | .Ok a => some a | .Err _ => none
/-- The public key p, with the hashes that g gives it. -/
structure IsPub (long : Bool) (pk : keys.PublicKey) (p : Pub) : Prop where
  (size : pk.size = size long) (model : p = val g (pub pk.seed.val (el (num pk.image.val))))
  (factor : el (num pk.mask.factor.val) = p.α) (offset : el (num pk.mask.offset.val) = p.β)
structure IsSecret (long : Bool) (sk : keys.SecretKey) (k : Key long × Pub) : Prop where
  (size : sk.key.size = size long) (key : num sk.key.words.val = numb Fin.val k.1)
  (pub : IsPub g long sk.public k.2) (opens : (keys long).opens k.2 k.1)
/-- Both are missing, or both are there and related. -/
def Matches {α β : Type} (P : α → β → Prop) (r : core.result.Result α error.Error) (m : Option β) : Prop :=
  (opt r).elim (m = none) fun a => ∃ b, m = some b ∧ P a b
/-- Parsing and then a check, which accepts or not. -/
def checked {α β : Type} (parse : Result (core.result.Result α error.Error))
    (check : α → Result (core.result.Result β error.Error)) : Result (Option β) := do
  let r ← parse
  (opt r).elim (ok none) fun π => opt <$> check π
/-- The inputs are read as the strings f x. -/
def Reads {T : Type} (I : core.convert.AsRef T (Slice U8)) (f : T → Bytes) : Prop := ∀ x, I.as_ref x ⦃ s => bytes s.val = f x ⦄
/-- The generator in the state s fills a buffer with b, and goes to s'. -/
def Draws {G : Type} (I : rng.CryptoRng G) (s : G) (b : Bytes) (s' : G) : Prop := ∀ buf : Slice U8, buf.val.length = b.length →
  I.fill s buf ⦃ r t o => r = .Ok () ∧ t = s' ∧ bytes o.val = b ⦄
/-- Words of 16 bytes. -/
def coins (b : Bytes) (i : ℕ) : Word 128 := word 128 (field (number b) (128 * i) 128)
/-- The bytes of a proof, if there is one. -/
def written {α : Type} (write : α → Result (alloc.vec.Vec U8)) (r : core.result.Result α error.Error) : Result (Option Bytes) :=
  (opt r).elim (ok none) fun π => (fun v => some (bytes v.val)) <$> write π

variable [X : Ext] (long : Bool)
/-! ## Verifiers, on all byte strings -/
structure Verifies : Prop where
  readPub : ∀ b, keys.PublicKey.from_bytes (size long) b ⦃ r => Matches (IsPub g long) r (val g (readPub (bytes b.val))) ⦄
  writePub : ∀ pk p, IsPub g long pk p → keys.PublicKey.to_bytes pk ⦃ b => bytes b.val = writePub p ⦄
  key : ∀ pk p π, IsPub g long pk p →
    checked (direct.KeyProof.from_bytes (size long) π) (direct.PublicKey.verify_knowledge pk)
      ⦃ r => r.isSome = val g (verifyKey long p (bytes π.val)) ⦄
  labels : ∀ (T : Type) I f (xs : Slice T) pk p π, Reads I f → IsPub g long pk p →
    checked (direct.DirectProof.from_bytes (size long) π) (direct.PublicKey.verify I pk xs) ⦃ r => r.map (·.val.map lab) =
      (val g (verifyLabels long p (fun i : Fin xs.val.length => f xs.val[i]) (bytes π.val))).map List.ofFn ⦄
/-- A proof that was parsed for the other size of key is refused. -/
structure Refuses : Prop where
  key : ∀ pk p π, IsPub g long pk p →
    checked (direct.KeyProof.from_bytes (size !long) π) (direct.PublicKey.verify_knowledge pk) ⦃ r => r = none ⦄
  labels : ∀ (T : Type) I f (xs : Slice T) pk p π, Reads I f → IsPub g long pk p →
    checked (direct.DirectProof.from_bytes (size !long) π) (direct.PublicKey.verify I pk xs) ⦃ r => r = none ⦄
/-- The auditor builds the rotation, parses the proof and checks the shard. -/
def audit (old new : keys.PublicKey) (y y' : Slice keys.Label) (π : Slice U8) : Result (Option Unit) :=
  checked (rotation.Rotation.new old new) fun r => do
    let π ← rotation.RotationProof.from_bytes old.size π
    match π with
    | .Ok π => rotation.Rotation.verify r y y' π
    | .Err e => ok (.Err e)
structure Audits : Prop where
  same : ∀ (h : Builds long) old new p p' y y' π, IsPub g long old p → IsPub g long new p' → audit old new y y' π
    ⦃ r => r.isSome = val g (verifyRotation h p p' (y.val.map lab) (y'.val.map lab) (bytes π.val)) ⦄
  mixed : ∀ old new p p' y y' π, IsPub g long old p → IsPub g (!long) new p' → audit old new y y' π ⦃ r => r = none ⦄

/-! ## Keys and labels -/
structure Evaluates : Prop where
  readSecret : ∀ b, keys.SecretKey.from_bytes (size long) b
    ⦃ r => Matches (IsSecret g long) r (val g (readSecret long (bytes b.val))) ⦄
  writeSecret : ∀ sk k, IsSecret g long sk k → keys.SecretKey.to_bytes sk
    ⦃ b => bytes b.val = le (keyBits long / 8) (numb Fin.val k.1) ++ le 16 (Pub.pair k.2).1 ⦄
  keygen : ∀ (G : Type) I (s s' s'' : G) odd k seed, k.length = keyBits long / 8 → seed.length = 16 → Draws I s k s' →
    Draws I s' seed s'' → keys.SecretKey.generate I (size long) (parity odd) s
      ⦃ r t => t = s'' ∧ Matches (IsSecret g long) r (some (val g (keygen long odd k seed))) ⦄
  next : ∀ (G : Type) I (s : G) sk k, IsSecret g long sk k →
    keys.SecretKey.generate_next I sk s = keys.SecretKey.generate I (size long) (parity !k.2.odd) s
  label : ∀ (T : Type) I f (x : T) sk k, Reads I f → IsSecret g long sk k →
    keys.SecretKey.label I sk x ⦃ y => lab y = val g (eval k (f x)) ⦄
  relabel : ∀ old new k k' y, IsSecret g long old k → IsSecret g long new k' →
    checked (rotation.Rotator.impl.new old new) (fun r => .Ok <$> rotation.Rotator.relabel r y)
      ⦃ r => r.map lab = if k.2.odd = k'.2.odd then none else some (relabel k k' (lab y)) ⦄

/-! ## Provers -/
structure Proves : Prop where
  key : ∀ (G : Type) I (s s' : G) b sk k, IsSecret g long sk k → b.length = 16 * 14 → Draws I s b s' →
    (do let (r, t) ← direct.SecretKey.prove_knowledge I sk s; let π ← written direct.KeyProof.to_bytes r; ok (π, t))
      ⦃ r t => r = val g (proveKey k (coins b)) ∧ t = s' ⦄
  labels : ∀ (T G : Type) J f (xs : Slice T) I (s s' : G) b sk k, Reads J f → IsSecret g long sk k → b.length = 16 * 14 →
    Draws I s b s' → (do let (r, t) ← direct.SecretKey.prove J I sk xs s; let π ← written direct.DirectProof.to_bytes r; ok (π, t))
      ⦃ r t => r = val g (proveLabels k (fun i : Fin xs.val.length => f xs.val[i]) (coins b)) ∧ (r ≠ none → t = s') ⦄
/-- What a rotator keeps from shard to shard. -/
def Keeps (r r' : rotation.Rotator) : Prop := r' = { r with trace := { r.trace with values := r'.trace.values } }
/-- The prover takes c₁ from the running claim. This gives the model's message if the rows are true. -/
def Rotates : Prop := ∀ (h : Builds long) (G : Type) I (s s' : G) b old new k k' r₀ r y y',
  IsSecret g long old k → IsSecret g long new k' → rotation.Rotator.impl.new old new = ok (.Ok r₀) → Keeps r₀ r →
  y'.val.map lab = (y.val.map lab).map (relabel k k') →
  b.length = 16 * (14 + 24 * (2 * y.val.length.log2 + 21)) → Draws I s b s' →
  (do let (π, r', t) ← rotation.Rotator.prove I r y y' s; let π ← written rotation.RotationProof.to_bytes π; ok (π, r', t))
    ⦃ π r' t => π = val g (proveRotation h k k' (y.val.map lab) (y'.val.map lab) (coins b)) ∧ Keeps r₀ r' ∧ (π ≠ none → t = s') ⦄

omit X long g
def ForAll (P : ∀ {cap : ℕ}, Table cap → [Ext] → Bool → Prop) : Prop :=
  ∀ cap (g : Table cap) (X : Ext) long, 2 ^ 25 ≤ cap → Computes X g → @P cap g X long
end VrfRefine.Rotatable
