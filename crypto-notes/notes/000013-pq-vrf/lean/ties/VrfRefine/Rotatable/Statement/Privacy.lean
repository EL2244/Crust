import VrfRefine.Rotatable.Statement.Hiding
/-! # Privacy under rotation, played with the crate

The attacker and the front of the directory are those of Theorem 2, on bytes. The back makes keys, labels and proofs with the
crate. The attacker calls all points of the table, among them those that hash keys and names. The reduction runs it in the world of
Theorem 2, where keys and names have oracles of their own. -/
noncomputable section
namespace VrfRefine.Rotatable
open Classical Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Math Common
open Rust (bytes unbytes)
variable {cap N : ℕ} {α : Type}

/-! ## The game -/
/-- Names stand for themselves in statements. Public keys, stolen keys and proofs are bytes. -/
abbrev Spy (cap N : ℕ) := Attacker Nothing Octets Octets keys.Label Bytes Bytes (Ans cap) Bytes N
abbrev Rows (Y : Type) := List (Y × Y)
def slice (l : List α) : Option (Slice α) := if h : l.length ≤ Usize.max then some (.from l h) else none
/-- The order for a statement, with the secret keys of its generations. With no name it is a proof of knowledge. -/
def ordered (k k' : Octets) : Says Octets keys.Label Bytes → Option Task
  | .direct _ [] => some (.key k)
  | .direct _ l => (slice (l.map (·.1))).map (.labels k)
  | .rotate _ _ l => (slice (l.map (·.1))).bind fun y => (slice (l.map (·.2))).map (.rotation k k' y)
section
variable [X : Ext] (long : Bool)
/-- The bytes of a new secret key for generation j. By `Evaluates.next`, `generate_next` gives the same key. -/
def made (j : ℕ) (b : Fin (keyBits long / 8 + 16) → Fin 256) : Option Octets := got do
  let (r, _) ← keys.SecretKey.generate tape (size long) (parity j.bodd) (unbytes (.ofFn b))
  (opt r).elim (ok none) fun k => do let v ← k.to_bytes; ok (some v.deref)
def publicOf (k : Octets) : Option Bytes := got (opened long k fun k => do let p ← k.public_key; let u ← p.to_bytes; ok (some (bytes u.val)))
def labelOf (k x : Octets) : Option keys.Label := got (opened long k fun k => some <$> keys.SecretKey.label asIs k x)
/-- The back keeps the bytes of the secret keys, and orders proofs from the server of Hiding. A thief gets the key, which is a
secret key without its last 16 bytes. These are the seed of the public key, which a rotation shows, and for generation 0 a lookup
with no name, at the cost of one proof. New labels come from the names, and by `Evaluates.relabel` the rotator gives the same. -/
def back : (c : Back ((Empty ⊕ Octets) ⊕ Pt) Octets (Says Octets keys.Label Bytes) N) → (Fin N → Option Octets) →
    Prog (Pt ⊕ Order) (Two (Ans cap) fun _ => Option Bytes)
      (c.Reply (Hashes Nothing Octets Octets (Ans cap)) keys.Label Bytes Bytes Bytes × (Fin N → Option Octets))
  | .pass (.inl (.inl _)), s => pure ((), s)
  | .pass (.inl (.inr x)), s => pure (x, s)
  | .pass (.inr z), s => (·, s) <$> call (Sum.inl z)
  | .pub j _, s => (fun k => ((k.bind (publicOf long)).getD [], Function.update s j k)) <$>
      (s j).elim (made long j <$> sample (unif _)) fun k => pure (some k)
  | .label j _ x, s => pure (((s j).bind (labelOf long · x)).getD (.repeat _ 0#u8), s)
  | .key j, s => pure ((s j).map fun k => (bytes k.val).take (keyBits long / 8), s)
  | .prove σ j j' _, s => (·, s) <$> ((s j).bind fun k => (s j').bind fun k' => ordered k k' σ).elim (pure none) fun t =>
      call (Sum.inr (long, t))
end
variable (long : Bool) (D : ℕ) (cut : Rows keys.Label → List (Rows keys.Label)) [NeZero N]
/-- The game with the bit b. -/
def directory (X : Ext) (b : Bool) (A : Spy cap N) : Run cap Prop :=
  serving D X ((·.1.1) <$> (run cut b A).serve (back long) fun _ => none)

/-! ## The reduction -/
abbrev KeyCalls := Alternating.KeyHash (Word 127) F320
/-- Calls in the world of Theorem 2. -/
abbrev Ideal (cap : ℕ) := Prog _ (Hashes KeyCalls Octets F320 (Ans cap))
def seedOf (s : ℕ) : Bool × Word 127 := (s.bodd, word 127 (s / 2))
/-- The value that stands for the first 320 bits at a point that hashes a key or a name. -/
def low : Pt → Option (Ideal cap F320)
  | .seed s => if s < 2 ^ 128 then some (call (Sum.inl (Sum.inl (Sum.inl (seedOf s))))) else none
  | .alpha p => if p.1 < 2 ^ 128 ∧ p.2 < 2 ^ 320 then
      some ((fun a : F320ˣ × F320 => a.1) <$> call (Sum.inl (Sum.inl (Sum.inr (seedOf p.1, el p.2))))) else none
  | .beta p => if p.1 < 2 ^ 128 ∧ p.2 < 2 ^ 320 then
      some ((fun a : F320ˣ × F320 => a.2) <$> call (Sum.inl (Sum.inl (Sum.inr (seedOf p.1, el p.2))))) else none
  | .input x => if h : ∃ o : Octets, bytes o.val = x then some (call (Sum.inl (Sum.inr h.choose))) else none
  | _ => none
/-- The answer at z: one call of z, with the first 320 bits replaced. -/
def patch (z : Pt) : Ideal cap (Ans cap z) := do
  let v : Fin (2 ^ cap) ← call (Sum.inr z)
  (low z).elim (pure v) fun p => (fun a => .ofNat _ (v / 2 ^ 320 * 2 ^ 320 + num320 a)) <$> p
/-- The inverse of `lab`. -/
def unlab : F320 → keys.Label := @Function.invFun _ _ ⟨.repeat _ 0#u8⟩ lab
/-- **The reduction** passes each call on, and writes the replies as bytes. -/
def lift (A : Spy cap N) : Attacker KeyCalls Octets F320 F320 (Key long) Pub (Ans cap) Bytes N := A.via fun
  | .pass (.inl (.inl _)) => pure ()
  | .pass (.inl (.inr x)) => (fun _ => x) <$> call (Call.pass (Sum.inl (Sum.inr x)))
  | .pass (.inr z) => (patch z).via fun c => call (Call.pass c)
  | .insert x => Option.map unlab <$> call (Call.insert x)
  | .lookup xs => Option.map (fun r => (writePub r.1, r.2.1.map unlab, r.2.2.map ((r.2.1.flatMap fun y => le 40 (num320 y)) ++ ·))) <$>
      call (Call.lookup xs)
  | .rotate => Option.map (fun r => (writePub r.1, r.2.1.map (Prod.map unlab unlab), r.2.2)) <$> call Call.rotate
  | .steal j => Option.map (fun k => le (keyBits long / 8) (numb Fin.val k)) <$> call (Call.steal j)
  | .challenge x y => Option.map unlab <$> call (Call.challenge x y)
def recut (l : Rows F320) : List (Rows F320) := (cut (l.map (Prod.map unlab unlab))).map (·.map (Prod.map lab lab))
/-- The advantages against the keyed Ascon-p as a weak PRF, at the distinguishers of Theorem 2, whose provers try c counters.
Attackers are classical, and neither time nor evaluations of E are counted, so the term is small only for an attacker that makes
few of them. -/
def tells (h : ∀ long, Builds long) (t c : ℕ) (A : Spy cap N) : ℝ :=
  let L := Alternating.labelling (S := Word 127) (Nets.E (long := long))
  let Γ := (system (cap := cap) h D t c).comap (sizeHom long) id fun _ w => (Vrf.Nizk.pick long w).getD (0, 0)
  ∑ b, ∑ two, ∑ test, ∑ j : Fin N, |weakPrf (Alternating.world (law cap)) (fun k => Nets.E (long := long) k) (Alternating.reduction j
    (L.teller Γ id Says.pubs two test j ((fun r => r.1 ∧ (two → r.2 = some j)) <$> run (recut cut) b (lift long A))))|
/-- The error for N generations, q calls of the hash and n proofs. A counter passes with a chance of at least 7/2^16. The last
terms are for a digest at which the crate needs more than c counters (below 2^-390 at c = 2^22), for the value of a seed's hash at
which the string of a key is zero, and for α = 0, which the crate replaces by 1. -/
def blur (t c N q n : ℕ) : ℝ := let M : ℝ := q + n * c + 3 * n * most D; let f : ℝ := (1 - 7 / 2 ^ 16) ^ c
  2 * (N + 1) * (t * M / 2 ^ 128 + n.choose (t + 1) / (2 ^ 128) ^ t + n * f + M ^ 2 / 2 ^ 256) +
    4 * N * (2 ^ keyBits long / 2 ^ 320) + 2 * (2 ^ 256 * f + 1 / 2 ^ 192 + (q + N) / 2 ^ 320)
omit long D cut
/-- **Theorem 2 for the crate.** The attacker makes at most q calls of the hash, and the directory at most n proofs. The
reduction keeps these counts, and adds at most q calls that hash keys and q that hash names. `Vrf.Transparency.Counts` and
`Vrf.Transparency.Passes` carry the counts to the distinguishers. -/
def Private (F : Table cap → Ext) : Prop := ∀ h long (N : ℕ) [NeZero N] D t c q n cut (A : Spy cap N), D ≤ 2 ^ 16 → 0 < t → c ≤ 2 ^ 32 →
  (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, (run cut b A).Fits q n) → ∀ b, let B := run (recut cut) b (lift long A)
  B.Fits q n ∧ Law.Calls (· matches .pass (.inl (.inl _))) B q ∧
  (∀ m, Law.Calls (fun | .pass (.inl (.inr _)) | .label .. => true | _ => false) (run cut b A) m →
    Law.Calls (fun | .pass (.inl (.inr _)) | .label .. => true | _ => false) B (m + q)) ∧
  Mean (fun g => (Env.fixed g).Pr (directory long D cut (F g) b A) - (Env.fixed g).Pr (directory long D cut (F g) (!b) A))
    (blur long D t c N q n + tells long D cut h t c A)
end VrfRefine.Rotatable
