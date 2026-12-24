import MemorylessLogTrace
import WalletCache
import MarkedScan
/-! The record with undo data and the log, filled with the marked scan and Build, for one account. A setting sg (birthday, level)
selects the blocks scanned. -/
namespace WalletSymbolic
namespace Glue
open MemorylessLogTrace
open MemorylessTrace (Clean)
variable [Sc] {Q BH Sg En R : Type} [DecidableEq BH] [DecidableEq Sg] (see : Sg → Blk → Bool) (sel : Sel Q) (pend : Key → Log En → List Tm)
/-- credited notes with spent marks, and outgoing records -/
abbrev Kept := Held × List Rd
def stepSeen (k : Key) (sg : Sg) (s : Kept) (b : Blk) : Kept :=
  if see sg b then (b.foldl (markStep k.1) s.1, s.2 ++ sent k.1.ovk b) else s
/-- inl: a range read; inr: the release. Pending nf are derived from key and log at use. -/
def release (k : Key) (s : Kept) (q : QRead Blk Sg (Rq Q)) (lg : Log En) (z : Tm) : (Sg × Nat × Nat) ⊕ Msg :=
  .inr (act sel k (unmarked s.1) (q.1, q.2.2) (pend k lg) z)
omit [DecidableEq Sg] in
theorem fold_seen (k : Key) (sg : Sg) : ∀ (ch : List Blk) (s : Kept),
    (ch.foldl (stepSeen see k sg) s).1 = (ch.filter (see sg)).flatten.foldl (markStep k.1) s.1
  | [], _ => rfl
  | b :: t, s => by
    rw [List.foldl_cons, fold_seen k sg t, List.filter_cons, stepSeen]
    split <;> simp
theorem seen_sublist (p : Blk → Bool) : ∀ ch : List Blk, (ch.filter p).flatten.Sublist ch.flatten
  | [] => .slnil
  | b :: t => by
    rw [List.filter_cons]; split
    · exact (List.Sublist.refl b).append (seen_sublist p t)
    · exact (seen_sublist p t).trans (List.sublist_append_right ..)
omit [DecidableEq Sg] in
/-- on a valid chain that obeys the spend rule, the unmarked notes of positive value are Scan's unspent ones of the blocks seen -/
theorem liveStep (k : Key) (sg : Sg) {ch : List Blk} {ws} (v : Valid ch.flatten) (r : Rooted ws [] ch.flatten) :
    worth (unmarked (ch.foldl (stepSeen see k sg) ([], [])).1) = worth (unspent k.1 (ch.filter (see sg)).flatten) := by
  rw [fold_seen]; exact marks_unspent ((ordered_of_rooted k.1 v r).sublist (seen_sublist _ ch))
/-- the host: w retained blocks, and gu is any keyless rule on overwriting -/
abbrev host (Hb : List Blk → BH) (w : Nat) (gu : QRead Blk Sg (Rq Q) → UndoLb Sg BH → Bool) (junk : Kept)
    (en : Key → Kept → QRead Blk Sg (Rq Q) → Log En → Tm → En) :
    Key → QRead Blk Sg (Rq Q) → Tm → Prog (Option (Undo Sg BH Kept)) En ((Sg × Nat × Nat) ⊕ Msg) R :=
  undoP Hb (stepSeen see) ([], []) junk (fun s a b => .inl (s, a, b)) en (release sel pend) w gu
/-- if G holds the chains of this run and the block hash does not collide on their prefixes, the host fed by G has the same output as the diskless program under the simulated oracle -/
theorem wallet_refine_shape {G} {Hb : List Blk → BH} (inj : Clean G Hb) (w gu junk en)
    (E : _ → Op (QRead Blk Sg (Rq Q)) R) (key coin n) (fed : Fed (G ·.1) none (host see sel pend Hb w gu junk en) key coin E n) :
    (run none (host see sel pend Hb w gu junk en) key coin E n).out =
    (srun (undoS Hb (stepSeen see) ([], []) (fun s a b => .inl (s, a, b)) en (release sel pend)) key coin (sim (undoN Hb w gu) E) n).out :=
  refine_undo _ _ _ _ _ _ _ _ _ inj _ _ _ _ fed
/-- a block server, which sees ranges and times only, learns nothing of keys, coins, hits or logs, under all oracles -/
theorem server_blind {G} {Hb : List Blk → BH} (inj : Clean G Hb) (w gu junk en) (key key' coin coin')
    (E : _ → Op (QRead Blk Sg (Rq Q)) R) (n)
    (a : Fed (G ·.1) none (host see sel pend Hb w gu junk en) key coin (E ∘ view Sum.getLeft?) n)
    (b : Fed (G ·.1) none (host see sel pend Hb w gu junk en) key' coin' (E ∘ view Sum.getLeft?) n) :
    view Sum.getLeft? (run none (host see sel pend Hb w gu junk en) key coin (E ∘ view Sum.getLeft?) n).out =
    view Sum.getLeft? (run none (host see sel pend Hb w gu junk en) key' coin' (E ∘ view Sum.getLeft?) n).out :=
  reads_freeUndo _ _ _ _ _ _ _ _ _ inj _ (fun _ _ _ _ _ _ _ _ _ => rfl) _ _ _ _ _ _ a b
end Glue
namespace Glue
open MemorylessLogTrace
attribute [local instance] scMK
def hostRun (l : List (List Blk)) : List (Nat ⊕ Msg) :=
  let ops : List (Op (QRead Blk Unit (Rq (Addr × Nat))) Unit) := l.flatMap fun x => .start 0 (0,0) (x, (), .scan) 0 :: steps 0 7
  ((run none (host (En := Unit) (fun _ _ => true) sel1 (fun _ _ => []) id 128 (fun _ _ => true) ([], []) fun _ _ _ _ _ => ())
    (fun _ => (ScanExecutable.al, .nm 41)) (fun i => .nm i) (fun os => ops.getD os.length (.kill 9)) ops.length).out.filterMap
      fun o => o.map (Sum.map (·.2.1) id)).reverse
/-- the payment in block 2 is orphaned, the record is rewound to block 1 and the mint is unmarked again -/
theorem host_play : hostRun [c2, c2'] = [.inl 0, .inr (.bal 48), .inl 1, .inr (.bal 100)] := by decide +kernel
end Glue
end WalletSymbolic
