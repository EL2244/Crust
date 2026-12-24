import ByteInstance.StandardDials
import WalletProgram.Env
import LedgerRules.BranchRecord
import LedgerRules.SingleDevice
import LedgerRules.WalletRules
/-! The wallet program's types on the recursive design, with a static memo and its lane. Pure. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits
/-- public settings: dial, branch table, tree depth of keys, members (1: single seed), label and t of a roster, first length this software does not know (0: none); scale: tests with small blocks; me: the link of the user's own device; au: authority of one-time keys -/
structure Conf where
  (d : Dial) (tb : Table W) (dq n : Nat) (label : W) (t : Nat) (life : HostTiming.Life) (m fin nodes till birth : Nat) (scale : Nat := 1) (me : Nat := 0) (au : Auth := box)
structure AK where (au vr : W) (t : Nat) (ks : List (W × W)) (zk : List Nat)      -- zk: lane keys
abbrev Ks := List AK
def AK.lane (a : AK) (d : Dial) : TransparentLane.View := TransparentLane.view FixedLane.prim d.o ⟨1, a.t, 0, 0, a.zk⟩ a.vr
def AK.pk (a : AK) (d : Dial) (j : Nat) : PK W := pakV d.o a.au a.vr j
inductive Nt | note (a j : Nat) (x : Note W) | coin (a : Nat) (e : Lane.Ent Nat)
structure Ln where (sent : Bool) (id : W) (to : List (W × Nat × List W))      -- a line of history
/-- a block as kept; txs: txid or digest, coins spent, lane outputs; found, log, own (txids under an own change record): set by thin -/
structure Bk where (id anc : W) (blk : Blk W) (made : List (Lane.Ent Nat)) (spent : List Nat) (txs : List (W × List Nat × List (Lane.Out Nat))) (units : Nat) (found : Option (List Nt)) (log : List Ln) (own : List W := [])
def Nt.acct : Nt → Nat | .note a .. => a | .coin a _ => a
def Nt.v : Nt → Nat | .note _ _ x => x.v.toNat | .coin _ e => e.v
def coinW (i : Nat) : W := .ofNat i
def Nt.id (d : Dial) : Nt → W | .note _ _ x => x.cm d.o | .coin _ e => coinW e.id
inductive Kind | pay | deposit | withdraw | lane deriving DecidableEq
/-- values are absolute; cap: most fee; fee: a lane payment's, 0 = class 1; only: ids of the notes or coins to spend, if any -/
structure Act where
  (acct : Nat) (kind : Kind) (to : List (List W × Nat × List W)) (outs : List (Lane.Out Nat)) (own : List Nat)
  (life cap fee : Nat) (only : List W) (again deleg oldest : Bool) (most amt : Nat) (aid : W)      -- amt: a deposit's value; aid: the act, equal in a retry
  (src : W) (late last : Nat) (self : Nat := 0) (was : W := .z)      -- avk that she read; latest expiry, latest index + 1; leading outs at own addresses; name of the inputs first shown
structure Pl where
  (act : Act) (plan : Option (Plan W)) (ev : List W) (sec : Option FixedLane.Sc)      -- ev: payees as putY; sec: unsigned
  (ents : List (Lane.Ent Nat)) (y : Nat) (quo : Option (List Nat)) (u cap : Nat)             -- coins spent, lane height at planning, places
/-- a member's answer: txid or digest, box pairs, signature bytes, lane signatures -/
structure Sg where (tx : W) (ss : List (W × W)) (g : ByteArray) (ls : List ((Nat × Nat) × ByteArray))
abbrev Wi := WPack ⊕ FixedLane.Sc
structure Fm (d : Dial) where (anc : W) (pack : Option (Pack W × Steps (netK d).c)) (sec : Option FixedLane.Sc)      -- sec: signed
/-- oracles (work, ver, call) and advice (anc, find, row, front: own files) -/
structure Ora where
  (work : Hdr → Bool) (ver : W → W → ByteArray → Bool) (call : Char → List ByteArray → Option (List ByteArray))
  (anc : Nat → Option (Anc W) := fun _ => none) (find : Nat → W → Option (Path W Bool) := fun _ _ => none) (row : Nat → W → Option Rw := fun _ _ => none)
  (lok : W × W → Bool := fun _ => true)      -- games: a lane signature is known to the box
  (front : Nat → Option (Nat × List (Option W) × W) := fun _ => none)
cod AK
cod Nt
cod Ln
cod Bk
cod Kind
cod Act
cod Pl
cod Sg
cod Wi
cod LedgerRules.ConsentProgram.File W Pl Sg Wi
/-- the memo holds a change record of one of these accounts (no MAC: a stranger's passes by chance, and costs one txid) -/
def ownHd (cf : Conf) (ks : Ks) (h : Hd W) : Bool := ks.any fun a => (DefaultFormat.all cf.tb.tab).any fun V => (V.s.mine cf.d.o (cf.d.sel (cf.d.nb h.branch)).P a.au a.vr h).any fun y => V.s.inner y.1 && y.2.1.v ≤ cf.d.P.MAX
def blks (ch : List Bk) : List (Blk W) := ch.map (·.blk)
end WalletNet.PlanLaws
