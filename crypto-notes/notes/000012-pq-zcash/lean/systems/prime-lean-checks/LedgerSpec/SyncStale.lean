import LedgerSpec.Completeness
/-! Syncing and stale notes. LIMITS. Synced says that LISTING the nodes needs no key (any node may still hang on the secret); S hears cm, e0 and maybe the
next spend's nullifier; nothing is claimed of what it learns, or of notes under three epochs old. -/
namespace PrimeDesign
variable (c : Cfg) {Hi : Hist} (v : View Hi)
/-- A note filed three or more epochs back shows no nullifier; thin as in ready. -/
def stale (R : W → Nat → W) (x : Held) : Pg Unit := do
  let y := c.ep v.ch.len; let k ← x.look y; let ws := fun e : Nat => (v.arch.zipIdx.filter (c.ep ·.2 = e)).flatMap (·.1.flatMap (·.2))
  need (k.cm ∈ ws x.e0 ∧ x.e0 + 2 < y ∧ y ≤ c.emax ∧ thin c Hi v R k ∧ ∀ e ∈ List.range y, ∀ w ∈ k.nfs, w ∉ ws e)
def atTip (id : W) : Obj Hi → Bool | .liveHd i e a => i = id ∧ (e, a) ∈ Hi.seen v.st ∧ c.names v.ch.len e | _ => false
/-- S hears epoch, cm and nullifiers only, and lists every node but the one that starts the note; the note is then spendable at an anchor that the next block takes. -/
def synced (S : Nat → W → List W → Pg (Dag Hi)) (x : Held) : Pg Unit := do
  let k ← x.look (c.ep v.ch.len); let D ← S x.e0 k.cm (k.nfs.drop x.e0)
  need ((← eval c ((.noteStart x.o.v x.o.psi x.o.rcm x.ak x.nk, none, none) :: D)).any (atTip c v k.cm))
def Synced (hist : Cfg → Hist) : Prop := ∃ S : ∀ c, View (hist c) → (W → Nat → W) → Nat → W → List W → Pg (Dag (hist c)), ∀ c E bs v R x, c.Ok →
  (validate c (hist c) all bs).run E = some v → Then E ((validate c (hist c) all bs).log E) (stale c v R x) (synced c v (S c v R) x)
    (2 ^ (c.cb + c.cd + 20) * ((v.arch.flatMap (·.flatMap (·.2))).length + v.ch.len + 2 ^ 16) * (v.ch.len / 2 ^ c.lgE + 2))
/-- With no break, a note at an address of a sound account shows a nullifier only in a transaction on one of whose screens it stood as spent.
So ready's premise 'unhit' fails only by the account's consent (stale reads arch, not the bodies). -/
def NfOnly (hist : Cfg → Hist) : Prop := ∀ c E acc bs D N r, c.Ok → (world c (hist c) acc bs D N).run E = some r → Extracted r acc bs →
  let L := (world c (hist c) acc bs D N).log E
  Pair E L ∨ Slip L ∨ Forge L r N.safe ∨ ∀ x ∈ r.looks, ∀ a, (a, x.o.pk) ∈ r.pks → Sound N.safe a → ∀ b ∈ r.ch.bodies, x.hit b.2 →
    ∃ p ∈ r.shown, p.grp.acct = a ∧ p.eff = b.2.eff ∧ ∃ y ∈ p.grp.items, y.role = .spend ∧ y.o = x.o
end PrimeDesign
