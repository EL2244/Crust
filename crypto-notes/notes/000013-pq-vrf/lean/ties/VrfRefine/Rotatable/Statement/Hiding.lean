import VrfRefine.Rotatable.Statement.Games
/-! # The crate's proofs hide the keys

A server runs the crate's provers on fresh uniform coins, and proves a rotation only for true rows, which the crate leaves to its
caller. A client names the secret keys and reads the proofs. It could have had them from a simulator that is told public keys,
names, labels and the truth of each rotation, unless one of its queries holds the keys. -/
noncomputable section
namespace VrfRefine.Rotatable
open Classical Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Math Common
open Rust (bytes unbytes)
open Vrf.Nizk (Ask Asker)
variable {cap : ℕ} (D : ℕ)

/-- An order is a size of key and a task that holds secret keys in the place of public keys. -/
abbrev Order := Bool × Task
/-- The server takes at most D names a proof and 2^20 rows a shard. -/
def Task.large : Task → Prop | key _ => False | labels _ xs => D < xs.val.length | rotation _ _ y _ => 2 ^ 20 < y.val.length
def opened {α : Type} [Ext] (long : Bool) (sk : Octets) (k : keys.SecretKey → Result (Option α)) : Result (Option α) :=
  keys.SecretKey.from_bytes (size long) sk >>= fun r => (opt r).elim (ok none) k
/-- The crate's proof at the coins s. By `Rotates`, a rotator that is used again gives the same proof as a new one. -/
def proof [Ext] : Order → List U8 → Result (Option Bytes)
  | (long, .key sk), s => opened long sk fun k => do
    let (r, _) ← direct.SecretKey.prove_knowledge tape k s; written direct.KeyProof.to_bytes r
  | (long, .labels sk xs), s => opened long sk fun k => do
    let (r, _) ← direct.SecretKey.prove asIs tape k xs s; written direct.DirectProof.to_bytes r
  | (long, .rotation old new y y'), s => opened long old fun k => opened long new fun k' =>
    rotation.Rotator.impl.new k k' >>= fun r => (opt r).elim (ok none) fun r => y.val.mapM r.relabel >>= fun z =>
      if z = y'.val then do let (π, _, _) ← rotation.Rotator.prove tape r y y' s; written rotation.RotationProof.to_bytes π
      else ok none
/-- A client calls the hash and the server. -/
abbrev Client (cap : ℕ) := Prog (Pt ⊕ Order) (Two (Ans cap) fun _ => Option Bytes) Prop
def serving (X : Ext) (B : Client cap) : Run cap Prop := B.via fun
  | .inl z => call z
  | .inr o => if o.2.large D then pure none else (fun s => got (proof o (unbytes (.ofFn s)))) <$> sample (unif (Fin (2 ^ 15) → Fin 256))

/-- The statement, its witness, and the labels that go before the proof. -/
def order : Order → Run cap (Option ((Bool × Claim) × (Σ long, Keys2 long) × Bytes))
  | (long, .key sk) => Option.map (fun k => ((long, .key k.2), ⟨long, k.1, k.1⟩, [])) <$> readSecret long (bytes sk.val)
  | (long, .labels sk xs) => do
    let k ← readSecret long (bytes sk.val); let u ← xs.val.mapM fun x => input (bytes x.val)
    pure (k.map fun k => let l := u.map fun u => (u, (keys long).label k.1 k.2 u)
      ((long, .labels k.2 l), ⟨long, k.1, k.1⟩, l.flatMap fun a => le 40 (num320 a.2)))
  | (long, .rotation old new y y') => do
    let k ← readSecret long (bytes old.val); let k' ← readSecret long (bytes new.val)
    pure (k.bind fun k => k'.bind fun k' => if y.val.length = y'.val.length then
      some ((long, .rotation k.2 k'.2 ((y.val.map lab).zip (y'.val.map lab))), ⟨long, k.1, k'.1⟩, []) else none)
/-- The client as a program that asks the model's proof system. -/
def asker (B : Client cap) : Asker Nothing (Ans cap) (Bool × Claim) (Σ long, Keys2 long) Bytes Prop := B.via fun
  | .inl z => call (Ask.hash z)
  | .inr o => if o.2.large D then pure none else Ask.own (order o) >>= fun c => c.elim (pure none) fun c =>
      Option.map (c.2.2 ++ ·) <$> call (Ask.prove c.1 c.2.1)
variable (h : ∀ long, Builds long) (t : ℕ) (B : Client cap)
/-- The chance that the client accepts simulated proofs. -/
def simulated : ℝ := let Γ := system (cap := cap) h D t (2 ^ 32)
  (Env.random (law cap)).Pr (Hop.raise ((·.1.1) <$> Γ.ideal false (Γ.forget (asker D B))))
/-- The chance that, beside simulated proofs, a query holds the keys of an order. A client that uses the keys makes this large. It
is small only for one that passes them on unread and cannot find them from public keys and labels, which bounds its time. -/
def recovers : ℝ := let Γ := system (cap := cap) h D t (2 ^ 32)
  (Env.random (law cap)).Pr (Hop.raise (Prod.fst <$> Γ.ideal true (Γ.guessed (asker D B))))
/-- The error for q calls of the hash and n orders. The last term is for one value of a seed's hash, where the string of the key
is zero. -/
def leak (q n : ℕ) : ℝ := let N : ℝ := q + n * (D + 8 + 2 * most D : ℕ)
  t * N / 2 ^ 128 + n.choose (t + 1) / (2 ^ 128) ^ t + n / 2 ^ 384 + N ^ 2 / 2 ^ 256 + 1 / 2 ^ 192
/-- **Hiding for the crate,** in both directions. -/
def Hidden (F : Table cap → Ext) : Prop := ∀ h D t (B : Client cap) q n, D ≤ 2 ^ 16 → 0 < t → Law.Calls Sum.isLeft B q →
  Law.Calls Sum.isRight B n →
  Mean (fun g => (Env.fixed g).Pr (serving D (F g) B)) (simulated D h t B + recovers D h t B + leak D t q n) ∧
  Mean (fun g => -(Env.fixed g).Pr (serving D (F g) B)) (-simulated D h t B + recovers D h t B + leak D t q n)
end VrfRefine.Rotatable
