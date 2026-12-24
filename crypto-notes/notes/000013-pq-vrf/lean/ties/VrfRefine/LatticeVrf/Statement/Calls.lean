import VrfRefine.LatticeVrf.Statement.Hash
/-! # The crate lattice-vrf computes the model Vrf.Lattice at category 1

Each claim says that the calls return, with no panic and no overflow, and that the result is the model's. They hold for all byte
strings and for every table of the hash. The file traits.rs (printing of keys and errors), the derived Debug and Hash, and Clone
and Drop of keys are not translated. No claim speaks of timing. -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)

section
variable [X : Ext] [D : Cache]
/-- Parses the proof, and verifies it under a parsed key. -/
def checks (k : keys.PublicKey) (x π : Slice U8) : Result (Option Output) := do
  let p ← verify.Proof.from_bytes π
  match p with
  | .Err _ => ok none
  | .Ok p => do
    let r ← verify.PublicKey.verify k x p
    match r with
    | .Ok y => do let b ← y.as_bytes; ok (some (fixed 32 b.val))
    | .Err _ => ok none
def verifies (pk x π : Slice U8) : Result (Option Output) := do
  let k ← keys.PublicKey.from_bytes pk
  match k with
  | .Ok k => checks k x π
  | .Err _ => ok none
/-- The same under the public key that a secret key holds. -/
def verifiesOwn (seed : Word) (x π : Slice U8) : Result (Option Output) := do
  let k ← keys.SecretKey.from_seed seed
  let p ← k.public_key
  checks p x π
/-- The public key of a seed. -/
def publicKey (seed : Word) : Result Bytes := do
  let k ← keys.SecretKey.from_seed seed
  let p ← k.public_key
  let b ← p.as_bytes
  ok (bytes b.val)
def evaluates (seed : Word) (x : Slice U8) : Result Output := do
  let k ← keys.SecretKey.from_seed seed
  let y ← function.SecretKey.evaluate k x
  let b ← y.as_bytes
  ok (fixed 32 b.val)
def proves (seed : Word) (x : Slice U8) (rnd : Word) : Result (Option Bytes) := do
  let k ← keys.SecretKey.from_seed seed
  let r ← prove.SecretKey.prove k x rnd
  match r with
  | .Ok p => do let b ← p.to_bytes; ok (some (bytes b.val))
  | .Err _ => ok none
/-- The steps at which the attempts of this run were dropped. -/
def drops (seed : Word) (x : Slice U8) (rnd : Word) : Result (List prove.Dropped) := do
  let k ← keys.SecretKey.from_seed seed
  let r ← prove.SecretKey.prove_observed k x rnd (alloc.vec.Vec.new _)
  ok r.2.val
end
/-- The step that a verdict names, if the attempt was dropped. -/
def dropped : Verdict cat1 → Option prove.Dropped
  | .walk => some .Walk | .bound => some .Bound | .guard => some .Guard | .passed _ none => some .Code | .passed _ (some _) => none
/-- A claim for every table, and all outside calls that compute it. -/
def Always (claim : [Ext] → [Cache] → Oracle → Prop) : Prop := ∀ X D g, Computes X g → Cached X D → @claim X D g

/-- **Step 1 of Verify.** A parsed key returns its bytes. -/
def ParsesKeys : Prop := Always fun _ => ∀ pk, keys.PublicKey.from_bytes pk ⦃ r => match r with
  | .Ok k => KeyOk cat1 (bytes pk.val) ∧ k.as_bytes ⦃ b => b.val = pk.val ⦄
  | .Err e => ¬ KeyOk cat1 (bytes pk.val) ∧ e = if pk.val.length = 323328 then .KeyRange else .KeyLength ⦄
/-- **Step 2 of Verify.** A parsed proof returns its bytes. -/
def ParsesProofs : Prop := ∀ π, verify.Proof.from_bytes π ⦃ r => match r with
  | .Ok p => ClaimOk cat1 ((bytes π.val).drop 852) ∧ p.to_bytes ⦃ b => b.val = π.val ⦄
  | .Err e => ¬ ClaimOk cat1 ((bytes π.val).drop 852) ∧
      e = if 852 < π.val.length ∧ π.val.length ≤ 951 then .UnclearClaim else .ProofLength ⦄
/-- **Verify.** -/
def Verifies : Prop := Always fun g => ∀ pk x π,
  verifies pk x π ⦃ o => Common.fixed g (verify cat1 (bytes pk.val) (input x) (bytes π.val)) = .pure o ⦄
/-- **KeyGen.** The public key that a secret key holds verifies as its bytes do. -/
def Generates : Prop := Always fun g => ∀ seed,
  publicKey seed ⦃ pk => Common.fixed g ((·.pk) <$> expandSeed cat1 (fixed 32 seed.val)) = .pure pk ⦄ ∧ ∀ x π, verifiesOwn seed x π ⦃ o =>
    Common.fixed g (expandSeed cat1 (fixed 32 seed.val) >>= fun k => verify cat1 k.pk (input x) (bytes π.val)) = .pure o ⦄
/-- **Evaluate.** -/
def Evaluates : Prop := Always fun g => ∀ seed x,
  evaluates seed x ⦃ y => Common.fixed g (expandSeed cat1 (fixed 32 seed.val) >>= (evaluate cat1 · (input x))) = .pure y ⦄
/-- **Prove,** under a rule for the walk: the proof, and the step that dropped each earlier attempt. -/
def ProvesBy (rule : Rule) : Prop := Always fun g => ∀ seed x rnd, proves seed x rnd ⦃ π => drops seed x rnd ⦃ l =>
  Common.fixed g ((fun r => (r.1, r.2.2.2.filterMap dropped)) <$>
    (expandSeed cat1 (fixed 32 seed.val) >>= (prove rule · (input x) (fixed 32 rnd.val)))) = .pure (π, l) ⦄ ⦄
/-- The prover decides each step of its walk as some rule does that meets the precision of SPEC.md. -/
def Proves : Prop := ∃ rule, Precise cat1 rule ∧ ProvesBy rule
/-- **No false proof,** at any table: what the prover returns verifies under the key's bytes, with the output of Evaluate. -/
def CodeCorrect : Prop := Always fun _ => ∀ seed x rnd (pk π : Slice U8), publicKey seed = ok (bytes pk.val) →
  proves seed x rnd = ok (some (bytes π.val)) → evaluates seed x ⦃ y => verifies pk x π = ok (some y) ⦄
/-- The proof that prove returns is the value that its bytes parse to, so it may go to verify as it is. The only error is ProvingFailed. -/
def HandsOver : Prop := Always fun _ => ∀ seed x rnd, keys.SecretKey.from_seed seed ⦃ k => prove.SecretKey.prove k x rnd ⦃ r => match r with
  | .Ok p => p.to_bytes ⦃ b => verify.Proof.from_bytes b.deref = ok (.Ok p) ⦄
  | .Err e => e = .ProvingFailed ⦄ ⦄
/-- verify names the step that refused: step 4 or step 5. -/
def Refuses : Prop := Always fun g => ∀ pk x π k p A, keys.PublicKey.from_bytes pk = ok (.Ok k) → verify.Proof.from_bytes π = ok (.Ok p) →
  Common.fixed g (shared cat1) = .pure A → verify.PublicKey.verify k x p ⦃ r => ∀ e, r = .Err e →
    e = if (decode cat1.tables (.read cat1 A (bytes pk.val)) ((bytes π.val).take 852)).2 = 0 then .ChallengeMismatch else .BodyEncoding ⦄
/-- The public constants, comparison of public keys, and comparison and copying of errors, proofs and outputs. -/
def Plain : Prop := keys.PublicKey.BYTES.val = 323328 ∧ verify.Proof.MAX_BYTES = ok 951#usize ∧ ring.field.BACKEND = Rust.toStr "integer" ∧
  (∀ (_ : Ext) k k', keys.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq k k' ⦃ b => keys.PublicKey.Insts.CoreCmpPartialEqPublicKey.ne k k' = ok (!b) ∧
    k.as_bytes ⦃ s => k'.as_bytes ⦃ s' => b = true ↔ s = s' ⦄ ⦄ ⦄) ∧
  (∀ e e', error.Error.Insts.CoreCmpPartialEqError.eq e e' ⦃ b => b = true ↔ e = e' ⦄) ∧ (∀ e, error.Error.Insts.CoreCloneClone.clone e = ok e) ∧
  (∀ p p', verify.Proof.Insts.CoreCmpPartialEqProof.eq p p' ⦃ b => b = true ↔ p = p' ⦄) ∧ (∀ p, verify.Proof.Insts.CoreCloneClone.clone p = ok p) ∧
  (∀ y y', function.Output.Insts.CoreCmpPartialEqOutput.eq y y' ⦃ b => b = true ↔ y = y' ⦄) ∧ ∀ y, function.Output.Insts.CoreCloneClone.clone y = ok y
end VrfRefine.LatticeVrf
