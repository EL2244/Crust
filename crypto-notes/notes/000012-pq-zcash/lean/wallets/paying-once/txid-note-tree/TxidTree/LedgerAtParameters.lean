import TxidTree.TypedPathLink
import LedgerRules.SafeNonVacuity
/-! ledgerT at the page's parameters, on the toy hash, within one epoch: groups of 4, depths 10, 13, 14 and 32, epochs of 4,096 blocks, lag 511, history reads of depth 13 with 8 ports (4 reads, not 16,384).
    Two stamps and a mint in block 0, an empty block, then one bundle spends an output, a fee change and the mint. -/
set_option maxRecDepth 100000
namespace LedgerRules.Safe.AtParameters
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree LedgerRules.Safe.Demo List Fam
def k : Kit Nat := { kitN mix false with
  P := { C := 4, lag := 511 }, ok := by constructor <;> first | exact fun _ => rfl | decide
  hl := nofun, slot := fun N => .plain N rfl }
abbrev o := k.o
abbrev P := k.P
abbrev H := hQuad P false false 13 8 4
def N : Slot o P H := .plain (hQuad_sound (two := false) (cv := false) o k.ok nofun 13 8 4 k.ord k.num (split_plain o P)) rfl
def run : List (TB Nat) → Option (List (Anc Nat) × ChainCircuits.St Nat (H.S Nat))
  | [] => some ((Arch.init o P H).ancs, genesis o P H)
  | l :: r => (run r).bind fun a => (applyT o P H 14 13 a.2 l).toOption.map fun s => (a.1 ++ [newAnc o P H a.2 (viewT o P 14 l) s.hs], s)
theorem run_ok : ∀ {ch a}, run ch = some a → ChainT o P H 14 13 ch a.1 a.2
  | [], _, e => by cases e; exact .nil
  | l :: r, _, e => by
    obtain ⟨b, q, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨s, p, rfl⟩ := Option.map_eq_some_iff.1 e
    refine .cons (run_ok q) ?_
    cases u : applyT o P H 14 13 b.2 l <;> rw [u] at p <;> cases p; rfl
def dp (l : List Nat) := (2 * l.length - 1).log2
def np0 : NP Nat := ⟨0, [], 0, 0, 0, 0, 0, 0, [], [], .replicate 46 (false, 0)⟩
def paths (c : List (List (TxidNoteTree.Mem Nat))) : List (Nat × NP Nat) := c.zipIdx.flatMap fun (b, h) => b.zipIdx.flatMap fun (y, j) =>
  let up (u : Nat) : NP Nat := { np0 with
    p2 := pathOf o DomainTagNumber.wb (dp (y.ids o P)) (y.ids o P) u, p3 := pathOf o DomainTagNumber.nd 14 (b.map (Mem.word o P)) j ++ pathOf o DomainTagNumber.nd 32 (c.map (blkR o P 14)) h }
  if j = 0 then (y.ids o P).zipIdx.map fun (x, u) => (x, { up u with kind := 2 }) else y.bodies.zipIdx.flatMap fun (x, u) =>
    let q := quads o (x.pairs.map (·.1)); let w := wIn o P x; let hq := q.map (o.H DomainTagNumber.wc)
    let mk (kind i : Nat) : NP Nat := { up u with
      kind, q := q.getD (i / 4) [], ef := w.getD 0 0, chg := w.getD 1 0, m := w.getD 3 0, t0 := w.getD 4 0, t1 := w.getD 5 0, p1 := pathOf o DomainTagNumber.wt (dp hq) hq (i / 4) }
    (x.cmF, mk 1 0) :: x.pairs.zipIdx.map fun (g, i) => (g.1, mk 0 i)
abbrev Fm := (Body Nat × Nat × Nat) × List (CW Nat)
def prove (ch : List (TB Nat)) (sd : Nat) (p : Plan Nat) (fee : Nat) : Option Fm := do
  let an ← (← run ch).1.getLast?; let tb := paths (bsOf o ch)
  let ws ← p.wits o P (nks k sd) an (fun x => (tb.lookup x).map fun n => .replicate P.dI (false, 0) ++ n.p3.drop 14) (H.build o (viewsT o P 14 ch)) []
  pure ((p.body o P H (P.x an.n) fee ws, an.n, an.word o P),
    ws.map fun (v, s) => ⟨[], v, v.pos.map fun y => (y, if y.sp then (tb.lookup (y.cm (val o) P v.rho)).getD np0 else np0), s⟩)
def story : Option (List (TB Nat) × List Fm × List (Nat × Nat)) := do
  let pk (sd j : Nat) := (key k sd j).pk o P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 3, 10), (pk 1 3, 10), (pk 1 3, 5), (pk 1 3, 5), (pk 1 1, 60)] (-100) 10 (pk 1 0) 2) [0, 1, 2, 3, 4]
  let (q, s) ← s.plan k 2 (pay k [] [(pk 2 1, 5)] (-5) 0 (pk 2 0) 4)
  let a ← prove [] 1 p 3; let b ← prove [] 2 q 0
  let m : Note Nat := ⟨pk 1 2, mintPsi o 9, 6, 40⟩
  let ch := [([], []), ([[a.1], [b.1]], [(9, kOf (val o) m.rcm m.pk, 40)])]
  let (r, s) ← (s.idle 2).plan k 1 (pay k [(1, ← p.dr.outs[4]?), (0, atFee (← p.q.chg o P) 3), (2, m)] [(pk 2 2, 105)] 0 2 (pk 1 0) 0) [0, 1, 2, 3]
  let c ← prove ch 1 r 1
  pure (([[c.1]], []) :: ch, [a, b, c], s.log)
def ch := (story.map (·.1)).getD []
def fm := (story.map (·.2.1)).getD []
def lg := (story.map (·.2.2)).getD []
def as := ((run ch).map (·.1)).getD []
def wt : WT Nat := fun _ y j => ((fm.lookup y).getD []).getD j ⟨[], vwOf o (fun _ => none) (y.1.vpub o P 0 0), [], swOf o (fun _ => none) (y.1.spub o P 0)⟩
def cells := ch.flatMap fun l => l.1.flatten.flatMap fun y => (range y.1.As.length).map (y, ·)
def D := clearT 14 N.sc ch as ++ cells.flatMap fun (y, j) => cellCT 14 N.sc (lvOf o (bsOf o ch)) y j (wt 0 y j)
def t : BT Nat := eval% BT.of k D
/-- the hypotheses of ledgerT on this chain, then its conclusion -/
theorem ledger_at : ∃ c : Cx o P D, (∃ s, ChainT o P H 14 13 ch as s) ∧ clearT 14 N.sc ch as ⊆ D ∧
    (∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ j < y.1.As.length, let x := wt r.length y j; cellOk o P H box 14 10 13 y j x = true ∧
      cellCT 14 N.sc (lvOf o (bsOf o ch)) y j x ⊆ D ∧ (x.s.au, x.s.msg (val o) P (y.1.spub o P j)) ∈ lg) ∧
    OneUse (ch.map (·.1)) ∧ (((mints ch).map (·.1)).Nodup ∧ ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) ∧ (∀ h e r, (P.vt.leaf (val o) h e r).1 = false) ∧
    (Fam.const box N c.ok).Ledger (mkT o P 14 wt ch) (mkM o P ch) ∧ (mkM o P ch).length = 1 ∧
    (mkT o P 14 wt ch).map (fun z => (z.t, z.c, (z.sps o P).length)) = [(0, 2, 0), (0, 1, 0), (2, 1, 3)] := by
  have c : Cx o P D := ⟨BT.nc (k := k) (t := t) (by decide +kernel), k.num, k.ok⟩
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (run ch).isSome = true)
  have h := run_ok e; rw [show a.1 = as by rw [as, e]; rfl] at h
  have g : (cells.all fun (y, j) => let x := wt 0 y j; cellOk o P H box 14 10 13 y j x && lg.contains (x.s.au, x.s.msg (val o) P (y.1.spub o P j))) = true := by decide +kernel
  have w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ j < y.1.As.length, let x := wt r.length y j; cellOk o P H box 14 10 13 y j x = true ∧
      cellCT 14 N.sc (lvOf o (bsOf o ch)) y j x ⊆ D ∧ (x.s.au, x.s.msg (val o) P (y.1.spub o P j)) ∈ lg := fun l r e y my j lt => by
    have m : (y, j) ∈ cells := mem_flatMap.2 ⟨l, e.subset (.head _), mem_flatMap.2 ⟨y, my, mem_map_of_mem (mem_range.2 lt)⟩⟩
    have := all_eq_true.1 g _ m; simp only [Bool.and_eq_true, contains_iff_mem] at this
    exact ⟨this.1, fun x q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩), this.2⟩
  have u : OneUse (ch.map (·.1)) := by decide +kernel
  have mi : ((mints ch).map (·.1)).Nodup ∧ ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256 := by decide +kernel
  exact ⟨c, ⟨_, h⟩, subset_append_left _ _, w, u, mi, fun _ _ _ => rfl,
    ledgerT (Sg := (· ∈ lg)) (k1 := 10) c h (subset_append_left _ _) w u mi fun _ _ _ => rfl, by decide +kernel⟩
end LedgerRules.Safe.AtParameters
#print axioms LedgerRules.Safe.AtParameters.ledger_at
