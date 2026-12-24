import SeedRecovery.VersionKit
import SeedRecovery.PlainLedgerUnder
/-! Kernel instance of found0: no leaf, no floor; Cx, Facts, HPress, Under and Obeyed hold. -/
namespace LedgerRules.Safe.SeedKitScenes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo LedgerRules.Safe.Ex List Fam
set_option maxRecDepth 100000
abbrev X0 := XV 0
def y0 (z : Nat) : List (Option (Pay0 Nat)) := [if z = zOf 11 then none else some ⟨adV 0 2 1, 4242, if z = zOf 12 then some 1 else none, [7]⟩]
def memo0 (a : Ak (Cl Nat)) (q : SReq Nat) : List Nat :=
  let es := ((q.cells.zip (y0 (zOf a.salt))).zipIdx.mapM (X0.cellE0 o (vr 1) q)).getD []; let n := (q.chg o P).getD ⟨0, 0, 0, 0⟩
  X0.put o (X0.rcd o (X0.chg o (vr 1)) n.psi [putV o n.v, zOf a.salt]) (es.map (·.1)) ++ es.map (·.2.1)
def ak0 (a : Ak (Cl Nat)) : Ak (Cl Nat) := { a with em := fun q _ => memo0 a q }
def k0 := X0.ch0 o (vr 1) (adV 0 2 1) 4242
def fp0 := X0.fp o (adV 0 2 1).pk (X0.hr o (adV 0 2 1))
def nt0 (psi : Nat) (v : U) := X0.note o (adV 0 2 1).pk fp0 k0 psi v (X0.ht o [7])
def pay0 (salt : Nat) (i : Sl) (v : U) : Ak (Cl Nat) := ak0 { v := 0, sd := 1, salt, h := 0, till := 8, cells := [([i, .out (nt0 · v)], none)] }
/-- 0: deposit; 2: fat; 4: thin. Also the ground, the parent's psi and its path under the last anchor -/
def story0 : Option (Sn × Note Nat × Nat × Path Nat Bool) := do
  let a := ak0 (shV 0 1 11 0 3)
  let ([p], s) ← Sn.go { leaf := false } [a] | none
  let b := pay0 12 (chgV a p) 9
  let ([r], s) ← s.go [b] | none
  pure ((← s.go [pay0 13 (chgV b r) 7]).2, atFee (← p.q.chg o P) 1, (outN r).psi, ← (archS o P HD FA.sch s.mb).find o P 4 ((outN r).cm o))
def w0 : Sn × Note Nat × Nat × Path Nat Bool := eval% story0.getD ({}, ⟨0, 0, 0, 0⟩, 0, [])
abbrev s0 := w0.1
def kg := key kD 1 (X0.jF o (X0.chg o (vr 1)) (zOf 11))
def Pv.l0 (p : Pv) := X0.check0 o P (au p.sd) (vr p.sd) p.q p.ev.z (y0 p.ev.z)
def pc0 (p : Pv) := (p.q.cells.zip (y0 p.ev.z)).flatMap fun a => a.2.toList.flatMap fun y => (outsOfCell a.1).flatMap (payC0 o X0 (vr p.sd) · y)
def gC : List (Call Nat) := [(DomainTagNumber.pad, [o.H DomainTagNumber.r [12, w0.2.1.cm o], mix DomainTagNumber.co [12, 4]]), (DomainTagNumber.r, [12, w0.2.1.cm o]), (DomainTagNumber.pk, [o.H DomainTagNumber.ow [au 1, kg.bl], mix DomainTagNumber.nk [kg.nk]]), (DomainTagNumber.ow, [au 1, kg.bl])] ++ noteC o w0.2.1
def x0 := s0.prs.flatMap pc0 ++ (shwC o P X0 (au 2) (vr 2) 1 ++ (lnkC o X0 (adV 0 2 1).pk fp0 k0 w0.2.2.1 9 (X0.ht o [7]) ++ (climbC o DomainTagNumber.nd ((nt0 w0.2.2.1 9).cm o) w0.2.2.2 ++ gC)))
theorem nobase_run : s0.mb = s0.cm.map (mb o) ∧ Cx o P (s0.D x0) ∧ Facts o P HD (s0.D x0) (· ∈ s0.log) nfA s0.bods (insOfZ FA s0.zb) ∧ HPress o P X0 (s0.D x0) (· ∈ s0.log) (au 1) (vr 1) ∧
    Under o P (s0.D x0) (· ∈ s0.log) s0.bods (au 1) (Over o P (s0.D x0) s0.zb (au 1)) ∧ Obeyed o P X0 (s0.D x0) s0.bods (au 1) (vr 1) (Over o P (s0.D x0) s0.zb (au 1)) k0 4 ∧
    ∃ q z ys a b, Mn0 o P X0 (s0.D x0) s0.bods (au 1) (vr 1) q z ys [a] 4 0 b ∧ a.fat = false ∧ a.nt.v = 7 ∧
      .cr (lcr o X0 a 1 4) ∈ X0.Rec0 o P HD (au 2) (vr 2) (s0.bods.take 5) := by
  have g := good (s := s0) (x := x0) (t := eval% BT.of kD (s0.D x0)) (by decide +kernel)
  have c := g.cx; have F := g.facts; have L := lawV (Q := P) rfl 0
  obtain ⟨k1, k⟩ := append_subset.1 g.sub; obtain ⟨k2, k⟩ := append_subset.1 k; obtain ⟨k3, k⟩ := append_subset.1 k; obtain ⟨k4, k5⟩ := append_subset.1 k
  have ok : ∀ p ∈ s0.prs, p.l0 = some (p.l0.getD []) := by decide +kernel
  have G : HPress o P X0 (s0.D x0) (· ∈ s0.log) (au 1) (vr 1) := fun m l => by
    obtain ⟨p, mp, e, u, v⟩ := g.sig 1 (.head _) m l; exact ⟨_, _, _, _, e ▸ Press0.mk (g.run p mp) (ok p mp) (fsub k1 mp), u, v⟩
  have U := under (au := au 1) c g.ix.ok g.ix.lay; rw [g.ch] at U
  obtain ⟨y, my, a, ma, e1, e2, e3, e4, e5, e6, e7, e8, e9, ea, eb, ec⟩ : ∃ y ∈ mined s0.bods s0.prs (·.q), ∃ a ∈ y.1.l0.getD [], y.1.l0.getD [] = [a] ∧ y.1.sd = 1 ∧ y.2.1 = 4 ∧ y.2.2.1 = 0 ∧
    a.fat = false ∧ a.nt.v = 7 ∧ y.1.q.acts false = [a.nt] ∧ a.ch = k0 ∧ lfp o X0 a = fp0 ∧ a.nt.pk = (adV 0 2 1).pk ∧ y.2.2.2.till = 8 ∧
    X0.shw o P (au 2) (vr 2) 1 = some fp0 := by decide +kernel
  obtain ⟨m1, m2, m3⟩ := mined_ok my
  have m : Mn0 o P X0 (s0.D x0) s0.bods (au 1) (vr 1) y.1.q y.1.ev.z (y0 y.1.ev.z) [a] 4 0 y.2.2.2 :=
    ⟨e1 ▸ e2 ▸ ⟨g.run _ m1, ok _ m1, fsub k1 m1⟩, e3 ▸ e4 ▸ m2, congrArg _ m3⟩
  have only : ∀ B ∈ s0.bods.zipIdx, ∀ b ∈ B.1.zipIdx, ∀ r ∈ range b.1.As.length, X0.nOk o k0 (X0.row o B.2 b.2 (strip b.1) r) = true → B.2 = 4 ∧ b.2 = 0 := by decide +kernel
  obtain ⟨l, z1, z, z2, z3, z4, z5, z6, z7, z8⟩ : ∃ l ∈ s0.zb[4]?, ∃ z ∈ l[0]?, 0 < z.c ∧ w0.2.2.2.length = P.dI + P.dH ∧ AppendTrees.idx (w0.2.2.2.drop P.dI) = 2 ∧
    AppendTrees.climb (nd o DomainTagNumber.nd) ((nt0 w0.2.2.1 9).cm o) w0.2.2.2 = (z.vw 0).rt ∧ w0.2.1.pk = o.H DomainTagNumber.pk [o.H DomainTagNumber.ow [au 1, kg.bl], mix DomainTagNumber.nk [kg.nk]] ∧
    w0.2.2.1 = o.H DomainTagNumber.pad [o.H DomainTagNumber.r [12, w0.2.1.cm o], mix DomainTagNumber.co [12, 4]] := by decide +kernel
  have O : Obeyed o P X0 (s0.D x0) s0.bods (au 1) (vr 1) (Over o P (s0.D x0) s0.zb (au 1)) k0 4 := fun t _ q _ _ _ i b n a' ma' f e => by
    have h := n.got c L F; obtain ⟨lr, p, k⟩ := h.line a' ma'; obtain ⟨B, u, v⟩ := n.at'
    have lb : p.lab = none := by simpa [f] using k.face.2.2.2.2
    obtain ⟨rfl, rfl⟩ : t = 4 ∧ i = 0 := only (B, t) (mem_zipIdx_iff_getElem?.2 u) (b, i) (mem_zipIdx_iff_getElem?.2 v) _ (mem_range.2 lr)
      (by simp [Ver.nOk, k.e, Ver.payE0, lb, k.face.2.2.1, e])
    cases n.at'.uniq m.at'
    have h' := m.got c L F; obtain ⟨_, _, k'⟩ := h'.line a (.head _)
    obtain ⟨_, mg, eg⟩ := mem_filterMap.1 k.opn; cases (opn_some L eg).2.1
    have en : a'.nt = a.nt := mem_singleton.1 (e7 ▸ F.all m.at' m.pr.run h'.hd h'.lo h'.len (k.nt.1 ▸ (append_subset.1 k.calls.2.2).1)
      (mem_map_of_mem (f := Prod.fst) (mem_of_mem_drop (mem_of_mem_take mg))))
    rw [(lnk_inj c L k.calls.2.2 k'.calls.2.2 (k.nt.1.symm.trans (en.trans k'.nt.1))).1, e9, en, ea, h.hd]
    exact ⟨_, 9, _, 2, k3, ⟨z, ⟨l, z1, z2⟩, 0, z3, _, z4, z5, k4, z6, _, _, _, _, _, z7, z8, k5⟩, by rw [eb]; decide⟩
  exact ⟨by decide +kernel, c, F, G, U, O, _, _, _, a, _, m, e5, e6, ((found0 c L F G U (e8 ▸ O) m (.head _)).2 (e9 ▸ ec) k2).resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ => noFail (by decide) x⟩
end LedgerRules.Safe.SeedKitScenes
#print axioms LedgerRules.Safe.SeedKitScenes.nobase_run
