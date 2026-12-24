import MemorylessTrace
import Scan
/-! The general cache lemma applied to the wallet: cache = Scan state per block hash, advice = nullifiers already released. -/
namespace WalletSymbolic
open Tm
namespace Glue
set_option linter.unusedSectionVars false
abbrev Blk := List Item
abbrev St := List (Real × Nat) × List Rd × List Tm
abbrev Key := Acct × Tm     -- (Z, hk)
inductive Msg | tx (t : List Item) | bal (n : Nat) | fail
  deriving DecidableEq
/-- scan, or build for a request -/
inductive Rq (Q : Type) | scan | build (q : Q)
section
variable [Sc]
def blkStep (k : Key) (s : St) (b : Blk) : St := b.foldl (stStep k.1) s
def s0 : St := ([], [], [])
def live (A : Acct) (s : St) : List (Real × Nat) := s.1.filter fun n => decide (n.1.nf A ∉ s.2.2)
/-- input choice: any function of account, unspent notes, chain, request and advice; gives (x of V, plans, phi) -/
abbrev Sel (Q : Type) := Acct → List (Real × Nat) → List Blk → Q → List Tm → Option (Tm × List Plan × Nat)
variable {Q BH : Type}
def act (sel : Sel Q) (k : Key) (u : List (Real × Nat)) (q : List Blk × Rq Q) (a : List Tm) (z : Tm) : Msg :=
  match q.2 with
  | .scan => .bal (u.map (·.2)).sum
  | .build r => match sel k.1 u q.1 r a with
    | some (x, ps, phi) => .tx (Build z k.2 x ps phi)
    | none => .fail
def g (sel : Sel Q) (k : Key) (s : St) (q : List Blk × Rq Q) (a : List Tm) (z : Tm) : MemorylessTrace.SProg Msg Unit :=
  .send (act sel k (live k.1 s) q a z) .done
/-- the wallet with a disk -/
def wallet [DecidableEq BH] (chk : Bool) (Hb : List Blk → BH) (junk : St) (keep : Nat) (sel : Sel Q) :=
  MemorylessTrace.cacheP chk Hb blkStep s0 junk keep (g sel)
/-- the diskless wallet: a function of keys, chain, request, advice and coins, through Scan's unspent -/
def spec (sel : Sel Q) (k : Key) (q : List Blk × Rq Q) (a : List Tm) (z : Tm) : MemorylessTrace.SProg Msg Unit :=
  .send (act sel k (unspent k.1 q.1.flatten) q a z) .done
def adv : MemorylessTrace.Adv (List Tm) (List Blk × Rq Q) Msg := ⟨[], fun a _ m => match m with | .tx t => nfs t ++ a | _ => a⟩
theorem fold_blocks (k : Key) (C : List Item) (bs : List Blk) :
    bs.foldl (blkStep k) (st k.1 C) = st k.1 (C ++ bs.flatten) := by
  induction bs generalizing C with
  | nil => simp
  | cons b t ih => rw [List.foldl_cons, blkStep, fold_batch, ih]; simp
theorem spec_eq (sel : Sel Q) : MemorylessTrace.cacheS blkStep s0 (g sel) = spec sel := by
  funext k q a z
  have := fold_blocks k [] q.1
  have e : st k.1 [] = s0 := rfl
  rw [e] at this
  simp only [MemorylessTrace.cacheS, g, spec, this]; rfl
/-- If the block hash Hb is Clean on the chains G, the run is fed from G and checksums are on, then under Restore, Clone, Rollback, Crash, torn writes, reorgs and any interleaving, the wallet with a disk sends what the diskless wallet sends. -/
theorem wallet_memoryless [DecidableEq BH] {G} {Hb : List Blk → BH} (inj : MemorylessTrace.Clean G Hb) (junk keep) (sel : Sel Q)
    (E key coin n) (fed : MemorylessTrace.Fed (G ·.1) adv [] (wallet true Hb junk keep sel) key coin E n) :
    (MemorylessTrace.run adv [] (wallet true Hb junk keep sel) key coin E n).out =
    (MemorylessTrace.srun (spec sel) key coin (MemorylessTrace.sim adv E) n).out := by
  rw [← spec_eq]; exact MemorylessTrace.cache_memoryless inj _ _ _ _ _ _ _ _ _ _ fed
end
attribute [local instance] scMK
/-! sanity run: pay v from the first unspent note that advice does not mark pending -/
def sel1 : Sel (Addr × Nat) := fun A u _ q a =>
  (u.find? fun n => decide (n.1.nf A ∉ a ∧ q.2 + 2 ≤ n.2)).map fun n =>
    (num 0, [⟨A, A, some n.1, none, A, A, num (n.2 - q.2), .pay q.1 (num q.2) (num 0) true⟩], 2)
abbrev O := MemorylessTrace.Op (List Blk × Rq (Addr × Nat)) Unit
def play {BH} [DecidableEq BH] (chk : Bool) (Hb : List Blk → BH) (l : List O) : List Msg :=
  ((MemorylessTrace.run adv [] (wallet chk Hb s0 4 sel1) (fun _ => (ScanExecutable.al, nm 41)) (fun i => nm (100 + i))
    (fun os => l.getD os.length (.kill 0)) l.length).out.filterMap id).reverse
def c1 : List Blk := [[.mint ScanExecutable.m0]]
def c2 : List Blk := [[.mint ScanExecutable.m0], ScanExecutable.tx]
def c2' : List Blk := [[.mint ScanExecutable.m0], []]
def pay : Rq (Addr × Nat) := .build (ScanExecutable.bo.addr (nm 31), 30)
def reorg : List O := [.start 0 (0,0) (c2, .scan) 0 false, .step 0 (), .install (0,1) 0 0, .start 1 (0,1) (c2', .scan) 1 false, .step 1 ()]
def crash : List O := [.start 0 (0,0) (c1, .scan) 0 false, .tick 0, .tick 0, .kill 0, .start 1 (0,0) (c1, .scan) 1 false, .step 1 ()]
def retry (wipe : Bool) (ci : Nat) : List O := [.start 0 (0,0) (c1, pay) 0 false, .step 0 (), .start 1 (0,0) (c1, pay) ci wipe, .step 1 ()]
def flds : Msg → List Tm
  | .tx t => t.flatMap fun | .cell c => [c.nf0, c.nf1, c.cm0, c.cm1, c.N, c.hdr0, c.hdr1, c.c, c.out, c.mem] | _ => []
  | _ => []
def shared : List Msg → Nat | [a, b] => ((flds a).filter fun t => decide (t ∈ flds b)).length | _ => 99
/-- clone then reorg; crash after a torn write; advice blocks a second spend; Restore reselects the input and shares
one field (nf), or all ten with replayed coins -/
theorem sane : play true id reorg = [.bal 48, .bal 100] ∧ play true id crash = [.bal 100] ∧
    (play true id (retry false 1)).getD 1 (.bal 0) = .fail ∧ shared (play true id (retry true 1)) = 1 ∧
    shared (play true id (retry true 0)) = 10 := by decide +kernel
/-- negative: records keyed by height lose 52 after the reorg; no checksum believes the torn record -/
theorem neg : play true List.length reorg = [.bal 48, .bal 48] ∧ play false id crash = [.bal 0] := by decide +kernel
end Glue
end WalletSymbolic
