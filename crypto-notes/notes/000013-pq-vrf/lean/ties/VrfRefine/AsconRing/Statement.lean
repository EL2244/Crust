import VrfRust.AsconRing.Funs
import Rust.Std.SpecFuns
import VrfRefine.Primitives.Statement
import Vrf.Ring.Statement.Code
/-! # The crate ascon-ring-vrf computes the ring VRF of Vrf.Ring.Code

Each claim says that a call returns, with no panic, and what it returns. The claims hold in both suites, for all tables that
the calls of the module oracle compute. VrfRefine.AsconRingHash puts the crate's own hashes in their place. -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Result Rust Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)

deriving instance Inhabited for voleith.tree.Leaf

/-! ## Rust's values as the model's -/
/-- Words as one number, the first word lowest. -/
def words (l : List U64) : ℕ := Nat.ofDigits (2 ^ 64) (l.map (·.val))
/-- Bytes as one number. -/
abbrev bnum (l : List U8) : ℕ := Code.number (bytes l)
def digest (a : Array U64 4#usize) : BitVec 256 := word (words a.val) 0 256
def state (a : Array U64 5#usize) : Block := block (words a.val) 0
def input (s : Slice U8) : In := ⟨bytes s.val, by have := s.property; have := usize_small; simp only [bytes, List.length_map]; omega⟩
def label (a : Array U64 19#usize) : Vrf.Vole.Bits (Wire c10) := fun w => bit (words a.val) (wire w)
def tape (l : voleith.tree.Leaf) (i : Fin 11) : W.S.Tape i :=
  (digest l.commitment, fun w => bit (words l.tape.val) (wire w), fun m t => bit (words l.tape.val) (1195 + 11 * mask m + t))
def commitments (l : List (Array U64 4#usize)) : G.Leaves (BitVec 256) := fun i j => digest l[2048 * i.val + num j]!
def elements {n : ℕ} (l : List U128) : Fin n → Gf 128 := fun i => el l[i.val]!
abbrev Out := Fin 32 → Fin 256
def out (y : Array U8 32#usize) : Out := fixed 32 y.val

/-- r holds the ring R with its hash. -/
structure Loaded (X : Ext) (r : ring.Ring) (R : Fin 1024 → Block) : Prop where
  (size : r.keys.val.length = 1024) (keys : ∀ i, state r.keys.val[i.val]! = R i) (hash : X.oracle_ring r.keys.slice = ok r.hash)
/-- The calls of the module oracle return in the suite u, and compute the tables T. -/
structure Computes (X : Ext) (u : params.Suite) (T : Tables) : Prop where
  key : X.oracle_key_point ⦃ a => state a = T.H none ⦄
  point : ∀ x, X.oracle_input_point x ⦃ a => state a = T.H (some (input x)) ⦄
  output : ∀ x v, X.oracle_output x v ⦃ y => out y = T.out (input x) (state v) ⦄
  ring : ∀ l, l.val.length = 1024 → X.oracle_ring l ⦃ _ => True ⦄
  salt : ∀ s R v r, s.suite = u → Loaded X s.ring R → X.oracle_statement s v r
    ⦃ h => digest h = T.g (.salt (T.st R (input s.input) (bytes s.message.val) (state v)) r.bv) ⦄
  nodes : ∀ h p s, (∀ i < 8, p.val[i]!.val < 22528) → X.oracle_nodes u h p s ⦃ o => ∀ i < 8,
    (o.val[i]!.val[0]!.bv, o.val[i]!.val[1]!.bv) = T.g (.node (digest h) p.val[i]!.val s.val[i]!.bv) ⦄
  leaves : ∀ h p s (x : Fin 8 → Leaf), (∀ i, p.val[i.val]!.val = spotOf (x i)) → X.oracle_leaves u h p s ⦃ o => ∀ i,
    tape o.val[i.val]! (x i).1 = T.g (.leaf (digest h) (x i).1 (x i).2 s.val[i.val]!.bv) ⦄
  labels : ∀ h l, l.val.length = 312 → (∀ a ∈ l.val, words a.val < 2 ^ 1195) → X.oracle_labels h l ⦃ o => (∀ a ∈ o.val, a.val < 2 ^ 12) ∧ ∀ e m,
    bit o.val[Crt.index e]!.val (mask m) = T.g (.label (digest h) none e (label l.val[Crt.index e]!)) m ⦄
  first : ∀ h (c : Slice _) (b : Array U8 2112#usize), c.val.length = 22528 → let n := bnum b.val; word n (11 * 1195) 7 = 0 → X.oracle_first_message h c b
    ⦃ o => digest o = T.g (.first none (digest h) (commitments c.val, fix n 0, garbled n (8 * 1644)) ()) ⦄
  matrix : ∀ h, X.oracle_line_matrix u h ⦃ v => v.val.length = 4812 ∧
    ∀ (r : Fin 4) k, el v.val[1203 * r + column k]! = (T.g (.one (digest h))).1 r k ⦄
  second : ∀ h α β, X.oracle_second_message h α β
    ⦃ o => digest o = T.g (.second (digest h) (elements α.val) (elements β.val) ()) ⦄
  weights : ∀ h, X.oracle_constraint_weights u h ⦃ v => v.val.length = 2544 ∧ ∀ k, el v.val[check k]! = T.g (.chi (digest h)) k ⦄
  third : ∀ h a c, X.oracle_third_message h a c
    ⦃ o => digest o = T.g (.third (digest h) (fun k => elements a.val (Fin.rev k)) (el c)) ⦄
  grind : ∀ h f, f.val < 2 ^ 32 → X.oracle_grinding h f ⦃ b w => ∀ i < 8, ∀ c : Fin (2 ^ 32), c = f.val + i →
    chal b.val[i]!.val 0 = T.g (.delta (digest h) c) ∧
    b.val[i]!.val / 2 ^ 121 + 128 * (w.val[i]!.val % 512) = (T.g (.grind (digest h) c)).val ⦄

/-! ## The calls -/
variable [X : Ext] (u : params.Suite) (T : Tables)
def key (k : keys.SecretKey) : KeyBits := keyAt (words [k.k1, k.k2, k.k3]) 0
/-- Proof::from_bytes, then verify. -/
def verifyBytes (s : proof.Statement) (b : Slice U8) : Result (core.result.Result keys.Output error.Error) := do
  let r ← proof.Proof.from_bytes b
  match r with
  | .Ok p => proof.Proof.verify p s
  | .Err e => ok (.Err e)
/-- prove, then to_bytes. -/
def proveBytes (k : keys.SecretKey) (s : proof.Statement) (c : Array U8 60#usize) :
    Result (core.result.Result (Array U8 4428#usize) error.Error) := do
  let r ← keys.SecretKey.prove k s c
  match r with
  | .Ok p => do let b ← proof.Proof.to_bytes p; ok (.Ok b)
  | .Err e => ok (.Err e)

/-- **The verifier.** On every string it returns the model's verdict, and its error names the reason. -/
def Verifies : Prop := ∀ s R b, s.suite = u → Computes X u T → Loaded X s.ring R → verifyBytes s b ⦃ r =>
  let v := T.verify R (input s.input) (bytes s.message.val) (bytes b.val)
  match r with
  | .Ok y => v = some (out y)
  | .Err e => v = none ∧ e = if b.val.length ≠ 4428 then .ProofLength b.len
      else if decode (bytes b.val) = none then .MalformedProof else .InvalidProof ⦄
omit u T in
/-- Keys are read bit by bit and written back, and each proof has one encoding. -/
def Parses : Prop :=
  (∀ b, keys.SecretKey.from_bytes b ⦃ k => key k = keyAt (bnum b.val) 0 ∧ k.k3.val < 2 ^ 32 ∧
    keys.SecretKey.to_bytes k = ok b ⦄) ∧
  (∀ b, keys.PublicKey.from_bytes b ⦃ k => state k = block (bnum b.val) 0 ∧ keys.PublicKey.to_bytes k = ok b ⦄) ∧
  (∀ k, keys.PublicKey.to_bytes k ⦃ b => keys.PublicKey.from_bytes b = ok k ⦄) ∧
  (∀ y, keys.Output.as_bytes y = ok y) ∧
  (∀ b, proof.Proof.from_bytes b ⦃ r => ((∃ p, r = .Ok p) ↔ decode (bytes b.val) ≠ none) ∧
    ∀ p, r = .Ok p → proof.Proof.to_bytes p ⦃ c => c.val = b.val ⦄ ⦄) ∧
  ∀ b b' d, decode b = some d → decode b' = some d → b = b'
/-- A list of 1,024 keys is loaded, and any other list is refused. -/
def Loads : Prop := ∀ l, Computes X u T → ring.Ring.new l ⦃ r => match r with
  | .Ok r => Loaded X r (fun i => state l.val[i.val]!) ∧ ring.Ring.impl.keys r ⦃ s => s = l ⦄
  | .Err e => l.val.length ≠ 1024 ∧ e = .RingSize l.len ⦄
/-- Public keys and outputs. -/
def Evaluates : Prop := ∀ k, k.k3.val < 2 ^ 32 → Computes X u T → keys.SecretKey.public_key k ⦃ p => state p = T.pk (key k) ⦄ ∧
  ∀ x, keys.SecretKey.evaluate k x ⦃ y => out y = T.eval (key k) (input x) ⦄
/-- **The prover.** It proves for the last place that holds its key, and its bytes hold the model's proof with the spare bits
that the verifier asks for. It fails only if the key is not in the ring or if the model finds no counter. -/
def Proves : Prop := ∀ k s R c, k.k3.val < 2 ^ 32 → s.suite = u → Computes X u T → Loaded X s.ring R → proveBytes k s c ⦃ r =>
  let x := input s.input; let m := bytes s.message.val; let v := T.value (key k) x
  let π := fun i => T.prove (key k) R x m i (bnum c.val)
  let Last := fun i => R i = T.pk (key k) ∧ ∀ j > i, R j ≠ T.pk (key k)
  match r with
  | .Ok b => ∃ i p e, Last i ∧ π i = some p ∧ decode (bytes b.val) = some (v, p, e) ∧ Vrf.Vole.val T.g (ground (T.st R x m v) p) = e.toNat
  | .Err e => e = .NotInRing ∧ (∀ i, R i ≠ T.pk (key k)) ∨ e = .NoChallenge ∧ ∃ i, Last i ∧ π i = none ⦄
/-- A proof that the prover returns is the one that its bytes parse to. -/
def Rereads : Prop := ∀ k s R c, k.k3.val < 2 ^ 32 → s.suite = u → Computes X u T → Loaded X s.ring R →
  keys.SecretKey.prove k s c ⦃ r => ∀ p, r = .Ok p →
    proof.Proof.to_bytes p ⦃ b => proof.Proof.from_bytes b.to_slice = ok (.Ok p) ⦄ ⦄
end VrfRefine.AsconRing
