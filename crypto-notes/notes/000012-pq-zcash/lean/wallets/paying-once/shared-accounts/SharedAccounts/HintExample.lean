import SharedAccounts.HeadHints
import SharedAccounts.GateScene
/-! Instances and deletions for hints: F with hints (here in the memo's last two words) is mined; junk: seed 12's hint is false. -/
namespace LedgerRules.Safe.GateInstances
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo LedgerRules.Safe.SetupScenes List Fam
set_option maxRecDepth 100000
def hw (l : List Nat) : Nat × Nat × Nat := (l.getD 1 0, l.getD (l.length - 2) 0, l.getLastD 0)
def sH0 (junk : Bool) : Option (Sc × Fp Nat) := do
  let s ← scene 0 9; let f := (← g0).f; let c1 := s.ch.drop 3
  let h (d : Nat) := if junk && d == 12 then 5 else hintOf o xm (partOf o (fs o d) (nu o lab)) (f.q.hd.As.getLastD 0)
  let f := { f with q.hd.memo := f.q.hd.memo ++ [h 11 + 2 ^ 32 * h 12 + 2 ^ 64 * h 13, 0] }
  let kF := pakV o (avkF o P0 2 s.w.t s.w.lv s.w.vf) s.w.vf; let kA := pakV o (s.w.avk o 2) (s.w.vr o)
  let p0 ← plan [] hot (pay kk [] [((kF 0).pk o P0, 10), ((kF 1).pk o P0, 11), ((hot 1).pk o P0, 60), ((hot 2).pk o P0, 9)] (-100) 10 ((hot 0).pk o P0) 2)
  let r0 ← prv [] hot p0 (Au.sign o p0.tmp p0.tmp)
  let p1 ← plan c1 kF (pay kk [(0, ← p0.dr.outs[0]?)] [((kA 1).pk o P0, 6)] 0 4 ((kA 0).pk o P0) 0)
  let r1 ← prv c1 kF { p1 with q := f.q } (rowsL o 3 2 3 s.w.lv (o.H DomainTagNumber.hv [s.w.vf]) (fun i => myLeaf o KL (11 + i) lab) [0, 1, 2])
  let Lf ← [11, 12].mapM fun d => (pressFd o P0 KL 2 d xm chkO f.q f.b f.nk).map ((⟨0, d, f.q, f.b, f.nk⟩ : Fp Nat), ·)
  let c3 := [] :: [r1.1] :: c1; let pk := (kA (adr 1 0 15)).pk o P0
  let p3 ← plan c3 hot (pay kk [(1, ← p0.dr.outs[2]?)] [(pk, 50)] 0 10 ((hot 0).pk o P0) 0)
  let r3 ← prv c3 hot p3 (Au.sign o 1 1)
  pure ({ s with ch := [r3.1] :: c3, X := r0.2 ++ r1.2 ++ r3.2, Lf, pk, y := ← r3.1.head?, n := ← p3.dr.outs[0]? }, f)
def sH : Option (Sc × Fp Nat) := eval% sH0 false
def sJ : Option (Sc × Fp Nat) := eval% sH0 true
def hint_found (off d : Nat) (f : Fp Nat) := hintRelease o (E d off) hw d { kind := 7, who := some (false, 70), cap := 10, till := 9 } 1 (.found f.q f.b f.nk ([], []))
def scan (s : Sc) (d : Nat) := s.Z.filter fun b => hit o xm (fs o d) (headOf o hw b.b.toHd)
def ksH (s : Sc) (j : Nat) := (pakV o (s.w.avk o 2) (s.w.vr o) j).pk o P0
def tbh : BT Nat := eval% (sH.map fun s => BT.of kk (s.1.D ++ s.1.E)).getD .nil
def okH (s : Sc) : Bool := s.pre2 && tbh.ok kk (s.D ++ s.E) && (s.x ∈ s.iss 11 && !s.x.single && s.x.vr == o.H DomainTagNumber.vr [s.vf, s.mk0] && s.pt.length == P0.dI + P0.dH &&
    (val o).climb DomainTagNumber.nd (HS.Nf (val o) s.mk0 s.e) s.pt == AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P0.dH P0.dI ((leaves o P0 s.ch).take 2)) &&
  s.Lf.all (fun f => hit o xm (fs o f.1.sd) (headOf o hw f.1.q.hd)) && (s.x.label == lab && (myLeaf o KL 11 lab).1 ∉ s.bad && s.Lf.all fun f => (myLeaf o KL f.1.sd lab).1 != (myLeaf o KL 11 lab).1 || f.1.sd == 11) && (s.pk == ksH s (adr 1 0 15) && s.Z.any fun z => 0 < z.c && hostOkPast o P0 s.X0 (z.vw 0).rt s.L 1 1)
theorem sH_ok : sH.any (fun s => okH s.1 && [11, 12].all fun d => (hint_found 0 d s.2).isSome && (scan s.1 d).map (·.t) == [1] &&
    (scan s.1 d).all fun y => (see 0 d y.b.toHd).isSome && (opn o 2 xm (fs o d) y.b.toHd).isNone) = true := by decide +kernel
/-- DELETION of the hint test: seed 12's device refuses; without it F is mined, the reader opens it, the scan of heads is empty -/
theorem del_hint : sJ.any (fun s => s.1.pre2 && (hint_found 0 12 s.2).isNone && (hint_found 149 12 s.2).isSome && (opn o 2 xm (findKey o 12) s.2.q.hd).isSome && (scan s.1 12).isEmpty) = true := by decide +kernel
def hint_shw (off j : Nat) := hintRelease o (E 21 off) hw 21 { kind := 2, who := some (true, 0) } 1 (.shwCard cd21.1 cd21.2 j 1 9)
/-- hint_rel on a single's Show; DELETION 128 (an index off every list is shown) -/
theorem del_hint_more : (hint_shw 0 (adr 1 0 15)).isSome = true ∧ (hint_shw 0 (adr 1 1 0)).isNone = true ∧ (hint_shw 128 (adr 1 1 0)).isSome = true ∧ adr 1 1 0 ∉ range 16 ++ watch 1 1 0 9 := by decide +kernel
attribute [local irreducible] mix End ChainCircuits.hit Finds
/-- INSTANCES: heads for seed 11; slots1 on the payment -/
theorem inst_heads : ∃ s : Sc, (∃ R i, ∃ y ∈ scan s 11, Finds o P0 2 xm KL s.iss 11 y.b.toHd R i) ∧
    ∃ z ∈ s.Z, 1 * 2 ^ 1 < z.t ∧ ∃ j ∈ range 16 ++ watch 1 1 0 z.t, s.pk = ksH s j := by
  obtain ⟨⟨s, f⟩, e, h⟩ := (Option.any_eq_true _ _).mp sH_ok
  simp only [okH, Bool.and_eq_true, any_eq_true, all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨p, nc⟩, ⟨⟨⟨mi, sg⟩, v⟩, pl⟩, rt⟩, ht⟩, ⟨lb, nb⟩, un⟩, pk, z, mz, lt, ho⟩, _⟩ := h
  have w := world p nc
  have bD : s.B ⊆ s.D ++ s.E := fun _ a => mem_append_left _ (mem_append_left _ (mem_append_right _ a))
  simp only [Sc.B, append_subset] at bD
  obtain ⟨⟨⟨_, b⟩, b6⟩, b7⟩ := bD
  simp only [shwC, cons_subset, append_subset] at b
  have f : (250, [s.pk, (val o).n 1, s.X0]) ∈ s.D ++ s.E := mem_append_right _ (.head _)
  obtain ⟨J, _, jj, _, y, _, _, ye⟩ := ready w mi sg v b.1 b.2.1.2 b.2.2 pl ((climb_val ..).symm.trans rt)
  have l1 : (J.fill o P0 KL 11).label = lab := (congrArg Card.label (join_ok P0_ok jj).1).symm.trans lb
  have hd := heads ye ht (fill_own (o := o) P0_ok KL 11 (join_ok P0_ok jj).2.2.1).1 (l1 ▸ b7 (.head _)) (l1 ▸ nb) (l1 ▸ fun f m e => (un f m).resolve_left (· e))
  exact ⟨s, ⟨_, _, y, hd⟩, z, mz, slots1 (ks := ksH s) (k := 1) (k' := 1) (ct := 15) w.c w.H (by decide) (congrArg (fpS o P0 250 · 1 s.X0) pk.symm) (pk ▸ f) f mz lt ho b6⟩
end LedgerRules.Safe.GateInstances
#print axioms LedgerRules.Safe.GateInstances.sH_ok
#print axioms LedgerRules.Safe.GateInstances.del_hint
#print axioms LedgerRules.Safe.GateInstances.del_hint_more
#print axioms LedgerRules.Safe.GateInstances.inst_heads
