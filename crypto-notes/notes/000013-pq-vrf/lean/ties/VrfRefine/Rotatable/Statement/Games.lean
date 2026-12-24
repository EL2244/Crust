import VrfRefine.Rotatable.Statement.Joined
import Vrf.Transparency.Statement.Bytes.Claims
import Vrf.Transparency.Statement.Finder
import Vrf.Vole.Statement.Complete
import Vrf.Core.Statement.Scheme
/-! # Completeness, extraction and uniqueness, played with the crate

Under a fixed table g the honest parties and the verifiers run the translated calls, over any outside calls that compute g. The
attacker calls g as an oracle. A game in the random oracle model is the mean of these games over g. Attackers are classical, their
hash calls are counted and their time is not. No proof is simulated here. Hiding is in the next file. -/
noncomputable section
namespace VrfRefine.Rotatable
open Classical Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common MeasureTheory
open Rust (bytes unbytes)
open Vrf.Core (Scheme anyOf)
variable {cap : ℕ} {α : Type}

def uniform (cap : ℕ) : Measure (Table cap) := .infinitePi fun z => (law cap z).toMeasure
/-- The mean of f over uniform tables exists and is at most ε. -/
def Mean (f : Table cap → ℝ) (ε : ℝ) : Prop := Integrable f (uniform cap) ∧ ∫ g, f g ∂uniform cap ≤ ε
/-- What a call returns, or nothing if it fails. -/
def got (c : Result (Option α)) : Option α := if h : ∃ a, c = ok a then h.choose else none
abbrev Octets := Slice U8
/-- The names before and after an input, and a proof for all of them. -/
abbrev Among := List Octets × List Octets × Octets
/-- Names are read as they are, and the generator reads a tape. -/
def asIs : core.convert.AsRef Octets Octets := ⟨ok⟩
def tape : rng.CryptoRng (List U8) := ⟨fun s buf => if buf.val.length ≤ s.length then
  ok (.Ok (), s.drop buf.val.length, .from (s.take buf.val.length) ((List.length_take_le ..).trans buf.length_ineq)) else fail .panic⟩

/-! ## Verifiers -/
/-- What a proof is offered for. Public keys are bytes. -/
inductive Task | key (pk : Octets) | labels (pk : Octets) (xs : Slice Octets) | rotation (old new : Octets) (y y' : Slice keys.Label)
section
variable [X : Ext] (long : Bool)
def parsed (pk : Octets) (k : keys.PublicKey → Result (Option α)) : Result (Option α) :=
  keys.PublicKey.from_bytes (size long) pk >>= fun r => (opt r).elim (ok none) k
/-- The crate's verdict: the labels shown, if it accepts. -/
def verdict : Task → Octets → Result (Option (List F320))
  | .key pk, π => parsed long pk fun k => Option.map (fun _ => []) <$>
      checked (direct.KeyProof.from_bytes (size long) π) (direct.PublicKey.verify_knowledge k)
  | .labels pk xs, π => parsed long pk fun k => Option.map (·.val.map lab) <$>
      checked (direct.DirectProof.from_bytes (size long) π) (direct.PublicKey.verify asIs k xs)
  | .rotation old new y y', π => parsed long old fun k => parsed long new fun k' => Option.map (fun _ => []) <$> audit k k' y y' π
/-- The VRF for one size of key. A proof shows the input among other names. The caller picks them, and the prover's coins. -/
@[reducible] def vrf (odd : Bool) : Scheme Pt (Ans cap) :=
  let batch {β : Type} (l : List Octets) (x : Octets) (r : List Octets) (k : Slice Octets → Result (Option β)) : Option β :=
    if h : (l ++ x :: r).length ≤ Usize.max then got (k (.from _ h)) else none
  { PK := Octets, In := Octets, Out := F320, Proof := Among, SK := Option keys.SecretKey, Leak := Unit
    Aux := {a : List Octets × List Octets × List U8 // a.1.length + a.2.1.length < 2 ^ 16 ∧ a.2.2.length = 224}
    keygen := do
      let b ← sample (unif (Fin (keyBits long / 8 + 16) → Fin 256))
      pure ((got do
        let (r, _) ← keys.SecretKey.generate tape (size long) (parity odd) (unbytes (.ofFn b))
        (opt r).elim (ok none) fun k => do
          let p ← keys.SecretKey.public_key k; let u ← p.to_bytes; ok (some (u.to_slice, some k))).getD (.new _, none))
    eval _ sk x := pure (sk.bind fun k => got ((some ∘ lab) <$> keys.SecretKey.label asIs k x))
    prove _ sk x a := pure ((sk.bind fun k => batch a.1.1 x a.1.2.1 fun xs => do
      let (r, _) ← direct.SecretKey.prove asIs tape k xs a.1.2.2
      (opt r).elim (ok none) fun π => do let v ← π.to_bytes; ok (some (a.1.1, a.1.2.1, v.deref)), ()), sk)
    verify pk x π := pure ((batch π.1 x π.2.1 fun xs => verdict long (.labels pk xs) π.2.2).bind (·[π.1.length]?)) }
end

/-! ## Completeness -/
/-- At some digest all 2^32 counters fail: none has nine zero bits of work and a nonzero challenge that 106 seeds open. -/
def Stalls (g : Table cap) : Prop := ∃ h < 2 ^ 256, ∀ i < 2 ^ 32, let x := out g (.last h i) 0 137
  ¬ (field x 128 9 = 0 ∧ x % 2 ^ 121 ≠ 0 ∧ (copath (bits spotNo x)).length ≤ 106)
/-- The chance that one counter passes. -/
def passes : ℝ := 1 / 2 ^ 9 * (Nat.card {c : G.Chal // c ≠ 0 ∧ (copath c).length ≤ 106} / 2 ^ 121)
/-- Few tables stall. -/
def Seldom : Prop := ∀ cap, 137 ≤ cap → (uniform cap).real {g | Stalls g} ≤ 2 ^ 256 * (1 - passes) ^ 2 ^ 32
def Figure : Prop := 2 ^ 256 * (1 - passes) ^ 2 ^ 32 ≤ 1 / 2 ^ 128
section
variable (g : Table cap) [X : Ext] (long : Bool)
/-- There is a proof unless g stalls, and it is accepted with the labels y. -/
def Passes (t : Task) (y : List F320) (r : Option Bytes) : Prop :=
  r.elim (Stalls g) fun b => ∃ π : Octets, bytes π.val = b ∧ verdict long t π = ok (some y)
/-- **Honest proofs are accepted,** for all keys, inputs and coins. -/
structure Complete : Prop where
  key : ∀ (G : Type) I (s s' : G) b sk k (pk : Octets), IsSecret g long sk k → bytes pk.val = writePub k.2 → b.length = 16 * 14 → Draws I s b s' →
    (do let (r, _) ← direct.SecretKey.prove_knowledge I sk s; written direct.KeyProof.to_bytes r) ⦃ r => Passes g long (.key pk) [] r ⦄
  labels : ∀ (G : Type) I (s s' : G) b sk k (pk : Octets) (xs : Slice Octets), IsSecret g long sk k → bytes pk.val = writePub k.2 → b.length = 16 * 14 →
    Draws I s b s' → xs.val.length ≤ 2 ^ 16 →
    (do let (r, _) ← direct.SecretKey.prove asIs I sk xs s; written direct.DirectProof.to_bytes r)
      ⦃ r => Passes g long (.labels pk xs) (xs.val.map fun x => val g (eval k (bytes x.val))) r ⦄
  rotation : ∀ (G : Type) I (s s' : G) b old new k k' (pk pk' : Octets) r₀ r (y y' : Slice keys.Label) e, IsSecret g long old k → IsSecret g long new k' →
    bytes pk.val = writePub k.2 → bytes pk'.val = writePub k'.2 → rotation.Rotator.impl.new old new = ok (.Ok r₀) → Keeps r₀ r →
    y'.val.map lab = (y.val.map lab).map (relabel k k') → e ≤ 5 → y.val.length = 2 ^ (15 + e) →
    b.length = 16 * (14 + 24 * (2 * (15 + e) + 21)) → Draws I s b s' →
    (do let (π, _, _) ← rotation.Rotator.prove I r y y' s; written rotation.RotationProof.to_bytes π)
      ⦃ π => Passes g long (.rotation pk pk' y y') [] π ⦄
/-- In the games of Vrf.Core no proof that is given fails, and none is missing unless g stalls. -/
def Correct : Prop := ∀ odd, let S := vrf (cap := cap) long odd
  (∀ U A, (S.system U).chance (.fixed g) (Scheme.errs U) A = 0) ∧ (¬ Stalls g → (∀ x a, S.gapAt (.fixed g) x a = 0) ∧
    ∀ U due A, (S.system U).chance (.fixed g) (Scheme.gaps U due) A = 0)
end

/-! ## Extraction -/
/-- A size of key, a task and a proof. -/
abbrev Item := Bool × Task × Octets
/-- What an accepted proof means: keys of the set ks open the public keys and give the labels. -/
def Task.holds (long : Bool) (ks : Set (Key long)) : Task → List F320 → Run cap Prop
  | key pk, _ => (∃ p ∈ ·, ∃ k ∈ ks, (keys long).opens p k) <$> readPub (bytes pk.val)
  | labels pk xs, y => do
    let o ← readPub (bytes pk.val); let u ← xs.val.mapM fun x => input (bytes x.val)
    pure (∃ p ∈ o, ∃ k ∈ ks, (keys long).opens p k ∧ y = u.map ((keys long).label k p))
  | rotation old new y y', _ => do
    let o ← readPub (bytes old.val); let o' ← readPub (bytes new.val)
    pure (∃ p ∈ o, ∃ p' ∈ o', ∃ k ∈ ks, ∃ k' ∈ ks, (keys long).opens p k ∧ (keys long).opens p' k' ∧ p.odd ≠ p'.odd ∧
      y'.val.map lab = (y.val.map lab).map (relabel (k, p) (k', p')))
/-- The statement and the proof in the model's proof system. -/
def claim : Item → Run cap (Option ((Bool × Claim) × Bytes))
  | (long, .key pk, π) => Option.map (fun p => ((long, .key p), bytes π.val)) <$> readPub (bytes pk.val)
  | (long, .labels pk xs, π) => if 2 ^ 16 < xs.val.length then pure none else do
    let p ← readPub (bytes pk.val); let u ← each xs.val.length fun i => input (bytes xs.val[i].val)
    pure (p.map fun p => ((long, .labels p (.ofFn fun i => (u i, el (number (((bytes π.val).drop (40 * i)).take 40))))),
      (bytes π.val).drop (40 * xs.val.length)))
  | (long, .rotation old new y y', π) => do
    let p ← readPub (bytes old.val); let p' ← readPub (bytes new.val)
    pure (p.bind fun p => p'.map fun p' => ((long, .rotation p p' ((y.val.map lab).zip (y'.val.map lab))), bytes π.val))
/-- The attacker's list, the seeds of its public keys, and the keys of each size that were extracted. -/
structure Mined where
  (items : List Item) (seeds : List ℕ) (keys : ∀ long, List (Key long))
variable (h : ∀ long, Builds long) (D : ℕ)
/-- **The extractor** runs A once, and then the verifier and the extractor of the model on each proof. -/
def mine (A : Run cap (List Item)) : Run cap Mined :=
  (fun r => ⟨r.1.1.1, r.1.1.2.flatMap fun c => c.1.2.says.pubs.map fun p => (Pub.pair p).1,
    fun long => Vrf.Transparency.keys ((r.1.2.filterMap (·.2)).filterMap (Vrf.Nizk.pick long))⟩) <$>
  Hop.raise ((system h D 0 0).ideal true (extractor (Hop.lower do
    let l ← A; let c ← l.mapM claim; pure (l, c.reduceOption)) (·.2)))
def Task.names : Task → ℕ | labels _ xs => xs.val.length | _ => 0
def Asks (A : Run cap α) (q : ℕ) : Prop := Law.Calls (fun _ => true) A q
/-- A makes at most q calls and lists at most m proofs, each for at most D names, or for more than the 2^16 that the crate takes. -/
def Within (A : Run cap (List Item)) (q m : ℕ) : Prop :=
  D ≤ 2 ^ 16 ∧ Asks A q ∧ Leaves (fun l => l.length ≤ m ∧ ∀ c ∈ l, c.2.1.names ≤ D ∨ 2 ^ 16 < c.2.1.names) A
/-- The calls of the extractor. Reading the keys and names of a proof takes D + 6 of them. -/
def spent (q m : ℕ) : ℕ := q + m * (D + 6 + most D)
/-- The error of Theorem 1 on bytes. -/
def err (q m : ℕ) : ℝ := 3 * spent D q m / 2 ^ 128 + 7 * spent D q m ^ 2 / 2 ^ 256
/-- The crate accepts some proof of the list, and the keys of ks do not bear its claim out. -/
def fooled (X : Ext) (l : List Item) (ks : ∀ long, Set (Key long)) : Run cap Prop :=
  anyOf l fun c => (got (verdict c.1 c.2.1 c.2.2)).elim (pure False) fun y => Not <$> c.2.1.holds c.1 (ks c.1) y
/-- A claim on all families of outside calls, one for each table. -/
def InRom (P : ∀ {cap : ℕ}, (Table cap → Ext) → Prop) : Prop :=
  ∀ cap (F : Table cap → Ext), 2 ^ 25 ≤ cap → (∀ g, Computes (F g) g) → P F
/-- **Accepted proofs yield keys that bear their claims out,** and so false claims are refused. -/
def Knows (F : Table cap → Ext) : Prop := ∀ h D A q m, Within D A q m → Asks (mine h D A) (spent D q m) ∧
  Mean (fun g => (Env.fixed g).Pr do let r ← mine h D A; fooled (F g) r.items fun long => {k | k ∈ r.keys long}) (err D q m) ∧
  Mean (fun g => (Env.fixed g).Pr do let l ← A; fooled (F g) l fun _ => .univ) (err D q m)

/-! ## Uniqueness -/
variable (long : Bool)
/-- **The reduction to binding** lists each seed with each two keys that were extracted. -/
def binder (A : Run cap (List Item)) : Run cap (List (ℕ × Key long × Key long)) :=
  (fun r => r.seeds ×ˢ r.keys long ×ˢ r.keys long) <$> mine h D A
/-- Two keys agree at the hash of a seed. Evaluations of E are not counted here, so the term is small only for an attacker that
makes few of them. -/
def binds (B : Run cap (List (ℕ × Key long × Key long))) : ℝ := (Env.random (law cap)).Pr do
  let l ← B; anyOf l fun b => (fun u => b.2.1 ≠ b.2.2 ∧ Nets.E b.2.1 (el u) = Nets.E b.2.2 (el u)) <$> H 320 (.seed b.1)
/-- The game f costs the error of extraction, the chance of the reduction, which lists at most 8m³ candidates, and ε. -/
def Bound (f : Table cap → ℝ) (A : Run cap (List Item)) (ε : ℝ) : Prop := ∀ h D q m, Within D A q m →
  Mean f (err D q m + binds long (binder h D long A) + ε) ∧ Leaves (·.length ≤ 8 * m ^ 3) (binder h D long A)
/-- A claim of the VRF as an item. -/
def offer (pk x : Octets) (π : Among) : List Item :=
  if h : (π.1 ++ x :: π.2.1).length ≤ Usize.max then [(long, .labels pk (.from _ h), π.2.2)] else []
/-- **No forks under any key,** at one size of key. -/
def Unique (F : Table cap → Ext) : Prop := ∀ long odd (A : Unit → Run cap ((Octets × Octets × Among) × Among)),
  Bound long (fun g => (vrf (X := F g) long odd).forks (.fixed g) A)
    ((fun a => offer long a.1.1 a.1.2.1 a.1.2.2 ++ offer long a.1.1 a.1.2.1 a.2) <$> A ()) 0
/-- **Under one key, two names share a label only if they share a hash.** -/
def Apart (F : Table cap → Ext) : Prop := ∀ long odd (A : Run cap (Octets × (Octets × Among) × Octets × Among)) q, Asks A q →
  Bound long (fun g => (vrf (X := F g) long odd).collides (.fixed g) fun _ => (fun a => ((a.1, a.2.1), (a.1, a.2.2))) <$> A)
    ((fun a => offer long a.1 a.2.1.1 a.2.1.2 ++ offer long a.1 a.2.2.1 a.2.2.2) <$> A) ((q + 2) ^ 2 / 2 ^ 321)
/-- A shard, and lookups of one name under its old key and its new key. -/
structure Move where
  (old new : Octets) (y y' : Slice keys.Label) (π x : Octets) (a a' : Among)
/-- All three are accepted, and some row holds one of the two labels without the other. -/
def strays (g : Table cap) (X : Ext) (A : Run cap Move) : ℝ := (Env.fixed g).Pr do
  let o ← A; let S := vrf (cap := cap) long false
  let v ← S.verify o.old o.x o.a; let v' ← S.verify o.new o.x o.a'
  pure (got (verdict long (.rotation o.old o.new o.y o.y') o.π) ≠ none ∧ v ≠ none ∧ v' ≠ none ∧
    ∃ r ∈ o.y.val.zip o.y'.val, ¬ (v = lab r.1 ↔ v' = lab r.2))
/-- **No audited row holds one of a name's two labels without the other.** -/
def Moves (F : Table cap → Ext) : Prop := ∀ long A, Bound long (fun g => strays long g (F g) A)
  ((fun o => (long, .rotation o.old o.new o.y o.y', o.π) :: offer long o.old o.x o.a ++ offer long o.new o.x o.a') <$> A) 0

/-- All claims of this file, with the facts that give them content: tables are served, the circuit is built, and labels are read one to one. -/
def Games : Prop := (Served ∧ (∀ long, Builds long) ∧ Function.Injective lab) ∧
  (ForAll Complete ∧ ForAll Correct ∧ OnShake Complete ∧ OnShake Correct ∧ Seldom ∧ Figure) ∧
  InRom Knows ∧ InRom Unique ∧ InRom Apart ∧ InRom Moves
end VrfRefine.Rotatable
