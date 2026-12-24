import SignedFloor.FloorKernelInstance
import SignedFloor.FloorReader
/-! floor_form, read_len and floor_complete at the page's parameters (groups of 4, dI = 25, dH = 32, epochs of 4,096 blocks, lag 511) on the toy hash,
    and the fork of the page: the approval is proved again on a fork below the floor. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
set_option synthInstance.maxSize 2000
def kR : Kit Nat := { kitN mix false with
  P := { C := 4, lag := 511 }, ok := by constructor <;> first | exact fun _ => rfl | decide
  hl := nofun, slot := fun N => .plain N rfl }
def lvR (s : Scn Nat) := ChainCircuits.leaves kR.o kR.P s.ch
def tauR (X : Nat) := kR.o.H DomainTagNumber.fl [5, X]
def Scn.planR (s : Scn Nat) (X : Nat) (q : Req (Note Nat) Nat) : Option (Plan Nat × Scn Nat) := do
  let k := kR; let ks (a : Acct) := key k 1 a.2; let x := k.P.x s.ch.length
  let d ← draft k.o k.P (fun _ => true) ks x q 77; let e ← draft k.o k.P (fun _ => true) ks x q 77 [] (some (k.o.H DomainTagNumber.r [tauR X, d.gr]))
  let p ← Draft.close k.o k.P box (fun x => .ofNat x) { e with tr := tauR X, gr := d.gr, acts := (d.acts.zip e.acts).map fun y => if y.1.any (·.1.sp) then y.1 else y.2 } (range d.acts.length)
  let g ← sign k.o k.P box (fun _ _ => true) 1 p.q
  pure (p, { s with log := g.2 ++ p.q.tau.toList.map (·, p.q.msg k.o k.P) ++ s.log })
/-- block 0: a deposit. The host sees a above it (1 = another deposit, 0 = empty) and floors a payment of two groups there; the chain has b above block 0, then the payment. -/
def sR (a b : List Nat) : Scn Nat × List (List Nat) := (do
  let k := kR; let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let put (s : Scn Nat) (p : Plan Nat) := do let (b, s) ← s.prove k (HS k) (nks k 1) p 0; pure (s.mine [b])
  let (p, s) ← Scn.planR {} 0 (pay k [] [(pk 1 1, 60)] (-60) 0 (pk 1 0) 2); let s ← put s p
  let (u, s) ← s.planR 0 (pay k [] [(pk 1 2, 9)] (-9) 0 (pk 1 0) 3)
  let ext (l : List Nat) := l.foldlM (fun s i => if i = 0 then some (s.idle 1) else put s u) s
  let v ← ext a; let (q, w) ← v.planR (rt2 k.o k.P (lvR v)) (pay k [(1, ← p.dr.outs[0]?)] [(pk 2 1, 30), (pk 2 2, 10), (pk 2 3, 10), (pk 2 4, 10)] 0 0 (pk 1 0) 0)
  pure (← put { ← ext b with log := w.log } q, lvR v) : Option _).getD ({}, [])
def blkR (L : List (List Nat)) := L.map (AppendTrees.root (nd kR.o DomainTagNumber.nd) 0 25)
def ZR (r : Scn Nat × List (List Nat)) := mkZ kR.o kR.P r.1.wb
def rR := sR [1, 0] [1, 0, 0, 0]
def yR : FRow Nat Bool := ⟨5, 0, true, AppendTrees.path (nd kR.o DomainTagNumber.nd) 0 32 (blkR ((lvR rR.1).take 5)) 2⟩
def DR := calls kR (flrC kR.o yR) rR.1
def tR : BT Nat := eval% BT.of kR DR
theorem cR : Cx kR.o kR.P DR := ⟨BT.nc (t := tR) (by decide +kernel), kR.num, kR.ok⟩
/-- r = 3 with an empty last block; the payment is mined at height 5. First the hypotheses (clean calls, a valid witnessed chain, both conditions in each group,
    a nonce seed that binds the floor), then the conclusions of floor_form, read_len and floor_complete -/
theorem floor_at : (kR.P.C, kR.P.dI, kR.P.dH, kR.P.E, kR.P.lag) = (4, 25, 32, 4096, 511) ∧ Cx kR.o kR.P DR ∧
    COk box (NS kR) (· ∈ rR.1.log) DR (ChainCircuits.leaves kR.o kR.P rR.1.ch) (views kR.o kR.P rR.1.ch) (mkZ kR.o kR.P rR.1.wb) ∧ rR.2.length = 3 ∧
    ∃ z ∈ ZR rR, z.c = 2 ∧ z.t = 5 ∧ Flr kR.o kR.P DR 0 z ∧ (∃ k < z.c, (z.vw k).rho = kR.o.H DomainTagNumber.r [tauR (rt2 kR.o kR.P rR.2), (z.vw 0).gr]) ∧
    (rR.2.length ≤ z.t ∧ ∀ i < rR.2.length, ∀ j < 2 ^ 25, ((lvR rR.1).getD i []).getD j 0 = (rR.2.getD i []).getD j 0) ∧
    (3 ≤ z.t ∧ 3 ≤ (lvR rR.1).length ∧ yR.X (val kR.o) = rt2 kR.o kR.P ((lvR rR.1).take 3)) ∧
    ∃ r : FRow Nat Bool, r.p.length + 0 = 32 ∧ kR.P.ok (flr (val kR.o) (z.x kR.o kR.P 0) (z.vw 0) r) = true := by
  have G := (show bareOk kR rR.1 = true by decide +kernel); have c := cR
  have H := cok' G c (fun _ a => mem_append_left _ (mem_append_left _ a)) (subset_append_right ..)
  have fD : flrC kR.o yR ⊆ DR := fun _ a => mem_append_left _ (mem_append_right _ a)
  obtain ⟨e, l, x, ts, z, mz, a, b, f, ⟨w1, w2⟩, k, hk, u, v⟩ : rR.2 = (lvR rR.1).take 3 ∧ rR.2.length = 3 ∧ yR.X (val kR.o) = rt2 kR.o kR.P rR.2 ∧
      tst kR.o kR.P (yR.X (val kR.o)) 3 0 (lft kR.o yR.p) = true ∧ ∃ z ∈ ZR rR, z.t = 5 ∧ z.c = 2 ∧
      (∀ k < z.c, kR.P.ok (flr (val kR.o) (z.x kR.o kR.P k) (z.vw k) yR) = true) ∧
      ((z.vw 0).rt = rt2 kR.o kR.P ((lvR rR.1).take 5) ∧ (z.vw 0).tr = tauR (rt2 kR.o kR.P (((lvR rR.1).take 5).take 3))) ∧ ∃ k < z.c,
      (DomainTagNumber.r, [tauR (rt2 kR.o kR.P rR.2), (z.vw 0).gr]) ∈ DR ∧ (z.vw k).rho = kR.o.H DomainTagNumber.r [tauR (rt2 kR.o kR.P rR.2), (z.vw 0).gr] := by decide +kernel
  have h := (H.body z mz).1; obtain ⟨p, q⟩ := c.bodyO h hk
  have fl : Flr kR.o kR.P DR 0 z := fun k h => ⟨yR, AppendTrees.path_length .., f k h, fD⟩
  have la : z.b.toHd.As[k]? = some ((z.lk kR.o kR.P k).cell (val kR.o) kR.P) := by rw [← q, WB.A, getD_eq_getElem?_getD, getElem?_eq_getElem hk]; rfl
  refine ⟨rfl, c, H, l, z, mz, b, a, fl, ⟨k, hk, v⟩, (H.fam c).floor_form (g := 0) c mz fl ⟨mC_sub h.hd, h.short⟩ rfl la p.1 (e ▸ H.tree 3) (ne_nil_of_length_pos (by omega))
    (by rw [l]; decide) (.inl (by omega)) (x ▸ fD (.head _)) u v, ?_, ?_⟩
  · exact (H.fam c).read_len c mz fl ⟨⟨mC_sub h.hd, h.short⟩, k, _, 5, _, 0, _, la, p.1, fD (.head _), x ▸ u, x ▸ v, ts, (append_subset.1 (cons_subset.1 fD).2).2⟩ rfl
  · exact floor_complete (P := kR.P) (fun _ => rfl) (g := 0) (k := 3) (Nat.zero_le _) (lv := (lvR rR.1).take 5) (by decide +kernel) (by decide) w1 w2
def rowsR (L : List (List Nat)) : List (FRow Nat Bool) := ⟨5, 0, false, replicate 32 (false, 0)⟩ :: (range (L.length + 1)).flatMap fun n => (range (n + 1)).map fun i =>
  ⟨5, ((blkR L).take n).getD i 0, true, AppendTrees.path (nd kR.o DomainTagNumber.nd) 0 32 ((blkR L).take n) i⟩
def runR (off : List Nat) (r : Scn Nat × List (List Nat)) : Bool := let P := { kR.P with off := fun c => off.any (c == Ck.slot ·) }
  !r.2.isEmpty && bareOk kR r.1 && (ZR r).all fun z => (range z.c).all fun k => (rowsR (lvR r.1) ++ rowsR r.2).any fun y => P.ok (flr (val kR.o) (z.x kR.o kR.P k) (z.vw k) y)
/-- on a fork that moves block 1 the unedited ledger takes the approval again and the edited one refuses it; with either row deleted the edited one takes it too; the even, empty floor fails to bind -/
theorem fork_at : bareOk kR (sR [1, 0] [0, 1]).1 = true ∧ runR [] (sR [1, 0] [0, 1]) = false ∧ runR [40] (sR [1, 0] [0, 1]) = true ∧ runR [41] (sR [1, 0] [0, 1]) = true ∧
    runR [] (sR [0] [1]) = true := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.floor_at
#print axioms LedgerRules.Safe.Demo.fork_at
