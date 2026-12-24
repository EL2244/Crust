import SignedFloor.FloorSafety
import LedgerRules.SafeNonVacuity
/-! Kernel instance (g = 0, slot empty, with lag), the even-h counter-instance, deletions. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
section
variable {W : Type} [DecidableEq W] {k : Kit W}
theorem cok' {s : Scn W} {D} (b : bareOk k s = true) (c : Cx k.o k.P D) (cD : chainC (NS k).sc s.ch ⊆ D) (wD : s.X.flatMap (witC (NS k).sc) ⊆ D) :
    COk box (NS k) (· ∈ s.log) D (ChainCircuits.leaves k.o k.P s.ch) (views k.o k.P s.ch) (mkZ k.o k.P s.wb) := by
  obtain ⟨⟨st, ch⟩, u, t, v⟩ := bareOk_iff b
  have wd : ∀ f ∈ s.X.map (·.1), Wd box (NS k) (· ∈ s.log) D (lk s.X) f := fun f m => by
    obtain ⟨x, mx, ex⟩ := mem_map.1 m
    cases q : s.X.find? (·.1 == f) with
    | none => simpa [ex] using find?_eq_none.1 q x mx
    | some y =>
      have e : y.1 = f := by simpa using find?_some q
      have my := mem_of_find?_eq_some q
      exact ⟨y.2, by simp only [lk, q]; rfl, e ▸ (t y my).1, e ▸ fun _ a => wD (mem_flatMap.2 ⟨y, my, a⟩), e ▸ (t y my).2⟩
  have e : s.wb.map (·.1) = s.ch := by simp [Scn.wb, Function.comp_def]
  have H := link (ls := s.wb) c (e.symm ▸ ch) (e.symm ▸ cD) (fun l m y my f mf => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact wd f (v b mb y my f mf))
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H; exact H
end
abbrev kF := kitL
def lvs (s : Scn Nat) := ChainCircuits.leaves kF.o kF.P s.ch
def tauF (X : Nat) := kF.o.H DomainTagNumber.fl [5, X]
/-- Build with tau = H_fl(5, X) -/
def Scn.planF (s : Scn Nat) (sd X : Nat) (q : Req (Note Nat) Nat) : Option (Plan Nat × Scn Nat) := do
  let k := kF; let ks (a : Acct) := key k sd a.2; let x := k.P.x s.ch.length
  let d ← draft k.o k.P (fun _ => true) ks x q 77; let e ← draft k.o k.P (fun _ => true) ks x q 77 [] (some (k.o.H DomainTagNumber.r [tauF X, d.gr]))
  let p ← Draft.close k.o k.P box (fun x => .ofNat x) { e with tr := tauF X, gr := d.gr, acts := (d.acts.zip e.acts).map fun y => if y.1.any (·.1.sp) then y.1 else y.2 } (range d.acts.length)
  let g ← sign k.o k.P box (fun _ _ => true) sd p.q
  pure (p, { s with log := g.2 ++ p.q.tau.toList.map (·, p.q.msg k.o k.P) ++ s.log })
/-- block 0: a deposit grounded on the lane id, no floor. The host sees a (1 = another deposit, 0 = empty) above it and floors a two-cell payment there;
    the chain has b above block 0, then the payment. -/
def sF (a b : List Nat) : Scn Nat × List (List Nat) := (do
  let k := kF; let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let put (s : Scn Nat) (p : Plan Nat) := do let (b, s) ← s.prove k (HS k) (nks k 1) p 0; pure (s.mine [b])
  let (p, s) ← Scn.planF {} 1 0 (pay k [] [(pk 1 1, 60)] (-60) 0 (pk 1 0) 2); let s ← put s p
  let (u, s) ← s.planF 1 0 (pay k [] [(pk 1 2, 9)] (-9) 0 (pk 1 0) 3)
  let ext (l : List Nat) := l.foldlM (fun s i => if i = 0 then some (s.idle 1) else put s u) s
  let v ← ext a; let (q, w) ← v.planF 1 (rt2 k.o k.P (lvs v)) (pay k [(1, ← p.dr.outs[0]?)] [(pk 2 1, 50), (pk 2 2, 10)] 0 0 (pk 1 0) 0)
  pure (← put { ← ext b with log := w.log } q, lvs v) : Option _).getD ({}, [])
def rowsF (L : List (List Nat)) : List (FRow Nat Bool) := let bs := L.map (AppendTrees.root (nd kF.o DomainTagNumber.nd) 0 4)
  ⟨5, 0, false, replicate 5 (false, 0)⟩ :: (range (L.length + 1)).flatMap fun n => (range (n + 1)).map fun i => ⟨5, (bs.take n).getD i 0, true, AppendTrees.path (nd kF.o DomainTagNumber.nd) 0 5 (bs.take n) i⟩
def ZF (r : Scn Nat × List (List Nat)) := mkZ kF.o kF.P r.1.wb
/-- V accepts, and each cell has rows among all true paths of both views -/
def runs (off : List Nat) (r : Scn Nat × List (List Nat)) : Bool := let P := { kF.P with off := fun c => off.any (c == Ck.slot ·) }
  !r.2.isEmpty && bareOk kF r.1 && (ZF r).all fun z => (range z.c).all fun k => (rowsF (lvs r.1) ++ rowsF r.2).any fun y => P.ok (flr (val kF.o) (z.x kF.o kF.P k) (z.vw k) y)
def r0 := sF [1, 0] [1, 0, 0, 0, 0, 0, 0]
def yF : FRow Nat Bool := ⟨5, 0, true, AppendTrees.path (nd kF.o DomainTagNumber.nd) 0 5 (((lvs r0.1).take 8).map (AppendTrees.root (nd kF.o DomainTagNumber.nd) 0 4)) 2⟩
def DF := calls kF (flrC kF.o yF) r0.1
def tF : BT Nat := eval% BT.of kF DF
/-- floor_form applied: h = 3 with an empty last block, mined an epoch later -/
theorem flr_inst : r0.2.length = 3 ∧ ∃ z ∈ ZF r0, z.t = 8 ∧ z.c = 2 ∧ r0.2.length ≤ z.t ∧ ∀ i < r0.2.length, ∀ j < 16, ((lvs r0.1).getD i []).getD j 0 = (r0.2.getD i []).getD j 0 := by
  have G := (show bareOk kF r0.1 = true by decide +kernel); have c : Cx kF.o kF.P DF := ⟨BT.nc (t := tF) (by decide +kernel), kF.num, kF.ok⟩
  have H := cok' G c (fun _ a => mem_append_left _ (mem_append_left _ a)) (subset_append_right ..)
  have fD : flrC kF.o yF ⊆ DF := fun _ a => mem_append_left _ (mem_append_right _ a)
  obtain ⟨e, l, x, z, mz, a, b, f, k, hk, u, v⟩ : r0.2 = (lvs r0.1).take 3 ∧ r0.2.length = 3 ∧ yF.X (val kF.o) = rt2 kF.o kF.P r0.2 ∧ ∃ z ∈ ZF r0, z.t = 8 ∧ z.c = 2 ∧
      (∀ k < z.c, kF.P.ok (flr (val kF.o) (z.x kF.o kF.P k) (z.vw k) yF) = true) ∧ ∃ k < z.c, (DomainTagNumber.r, [tauF (rt2 kF.o kF.P r0.2), (z.vw 0).gr]) ∈ DF ∧
      (z.vw k).rho = kF.o.H DomainTagNumber.r [tauF (rt2 kF.o kF.P r0.2), (z.vw 0).gr] := by decide +kernel
  have h := (H.body z mz).1; obtain ⟨p, q⟩ := c.bodyO h hk
  exact ⟨l, z, mz, a, b, (H.fam c).floor_form (g := 0) c mz (fun k h => ⟨yF, AppendTrees.path_length .., f k h, fD⟩) ⟨mC_sub h.hd, h.short⟩ rfl
    (by rw [← q, WB.A, getD_eq_getElem?_getD, getElem?_eq_getElem hk]; rfl) p.1 (e ▸ H.tree 3) (ne_nil_of_length_pos (by omega)) (by rw [l]; decide) (.inl (by omega)) (x ▸ fD (.head _)) u v⟩
/-- even h, last block empty: the form runs IN block h - 1, and above a full block h - 1; odd h or a full last block: it does not. Forks below h fail; each deletion lets them in. -/
theorem flr_runs : runs [] (sF [0] []) = true ∧ runs [] (sF [0] [1]) = true ∧ runs [] (sF [1] [1, 0]) = true ∧
    [(40, sF [1, 0] [0, 1]), (41, sF [1, 0] [0, 1]), (41, sF [0, 0] [0, 1]), (41, sF [0, 0] [0]), (41, sF [1] [])].all (fun y => !runs [] y.2 && runs [y.1] y.2) = true := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.flr_inst
#print axioms LedgerRules.Safe.Demo.flr_runs
