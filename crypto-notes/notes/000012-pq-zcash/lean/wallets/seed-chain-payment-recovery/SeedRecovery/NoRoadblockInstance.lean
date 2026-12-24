import SeedRecovery.BranchInstances
import TxidTree.ShadowExamples
/-! On a toy hash, the hypotheses of OkY.noRoadblock hold for a bundle that is not on the chain. It is valid on a fork, and the chain carries a rival.
    At a word of a virtual action the conclusion can fail. -/
set_option maxRecDepth 100000
set_option synthInstance.maxSize 1000
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {z : WB W}
theorem BOk.more {Au} {N : Slot o P Hs} {Sg Sg' D D'} (g : ∀ x, Sg x → Sg' x) (d : D ⊆ D') (h : BOk Au N Sg D z) : BOk Au N Sg' D' z :=
  { h with hd := h.hd.trans d, v := fun k l => let ⟨a, b, c, e⟩ := h.v k l; ⟨a, b, c.trans d, e⟩, s := fun k l => let ⟨a, b, c⟩ := h.s k l; ⟨a, b.trans d, g _ c⟩ }
/-- an anchor reads only the blocks below the bundle's height -/
theorem Anch.fork {lv lv'} {vs vs' : List (View W)} (t : z.t ≤ vs.length) (e : lv'.take z.t = lv.take z.t)
    (f : (vs'.take z.t).map (fun v => (v.pairs, v.root)) = (vs.take z.t).map fun v => (v.pairs, v.root)) (a : Anch o P Hs lv' vs' z) : Anch o P Hs lv vs z := fun k l => by
  obtain ⟨n, a1, _, a⟩ := a k l
  replace f := map_injective_iff.2 (fun ⟨_, _⟩ ⟨_, _⟩ q => by cases q; rfl) f
  have u : ∀ {α} {x y : List α}, x.take z.t = y.take z.t → x.take n = y.take n := fun q => by simpa only [take_take, Nat.min_eq_left a1] using congrArg (take n) q
  exact ⟨n, a1, by omega, u e ▸ u f ▸ a⟩
end
namespace SeedKitScenes
open SeedWalletLaws Demo Ex
/-- dep: the first deposit with another expiry, at height 4; otherwise another payment from the fee change that the chain spends at height 6 -/
def fork (dep : Bool) : Option Sn := do
  let k := shV 0 1 11 4 (if dep then 6 else 7)
  let ([p], s) ← (Sn.idle {} 4).go [k] | none
  if dep then pure s else pure (← s.go [payV 0 1 16 6 9 (chgV k p) (fatV 0 2 2 0) 20]).2
def sF (dep : Bool) : Sn := if dep then eval% (fork true).getD {} else eval% (fork false).getD {}
abbrev DY (dep : Bool) := sB.D ((sF dep).D [])
abbrev lgY (dep : Bool) := sB.log ++ (sF dep).log
def tY (dep : Bool) : BT Nat := if dep then eval% BT.of kD (DY true) else eval% BT.of kD (DY false)
/-- All hypotheses hold, on a chain with extra leaves, for a bundle z whose body is not on the chain. The conclusion gives a mined y with the same coin (dep) or a common input. -/
theorem noRoadblockY_instance : ∀ dep, Cx o P (DY dep) ∧ FA.OkY (· ∈ lgY dep) (DY dep) sB.lv (viewsM o P sB.mb) sB.zb.flatten (mkM o P sB.cm) sB.ex ∧ (∃ y ∈ sB.ex 1, y ∈ sB.lv.getD 1 []) ∧
    ∃ z, FA.B (· ∈ lgY dep) (DY dep) z ∧ Anch o P HD sB.lv (viewsM o P sB.mb) z ∧
      (∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts (viewsM o P sB.mb)), (d.2 = g.1 ∨ d.2 = g.2) ∧ ¬ FA.virt z d.2) ∧ z ∉ sB.zb.flatten ∧
      ∃ y ∈ sB.zb.flatten, y.b ≠ z.b ∧ if dep then z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin else ∃ n ∈ (FA.mv z).ins, n ∈ (FA.mv y).ins := fun dep => by
  have G : Good sB ((sF dep).D []) := good (t := tY dep) (by cases dep <;> decide +kernel)
  have G' : Good (sF dep) [] := good (t := tY dep) (by cases dep <;> decide +kernel)
  have H : FA.OkY (· ∈ lgY dep) (DY dep) _ _ _ _ _ := { G.ix.ok with body := fun z m => (G.ix.ok.body z m).imp_left (·.weak fun _ => mem_append_left _) }
  obtain ⟨z, mz, t, e1, e2, off, one, g, mg, d, md, e⟩ : ∃ z ∈ (sF dep).zb.flatten, z.t ≤ (viewsM o P sB.mb).length ∧ (sF dep).lv.take z.t = sB.lv.take z.t ∧
    ((viewsM o P (sF dep).mb).take z.t).map (fun v => (v.pairs, v.root)) = ((viewsM o P sB.mb).take z.t).map (fun v => (v.pairs, v.root)) ∧ (∀ y ∈ sB.zb.flatten, y.b ≠ z.b) ∧
    (if dep then (FA.mv z).ins = [] else z.b.coin = 0) ∧ ∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts (viewsM o P sB.mb)), d.2 = g.1 := by cases dep <;> decide +kernel
  have b : FA.B (· ∈ lgY dep) (DY dep) z := (G'.ix.ok.body z mz).1.more (fun _ => mem_append_right _) G.sub
  have an := (G'.ix.ok.body z mz).2.fork t e1 e2
  have nv : ¬ FA.virt z d.2 := no_virt rfl _ _
  obtain ⟨y, my, r⟩ := H.noRoadblock G.cx b an mg md (.inl e) nv
  refine ⟨G.cx, H, by decide +kernel, z, b, an, ⟨g, mg, d, md, .inl e, nv⟩, fun m => off z m rfl, y, my, off y my, ?_⟩
  cases dep
  · exact r.resolve_right fun a => a.1 one
  · exact r.resolve_left fun ⟨_, a, _⟩ => by rw [show (FA.mv z).ins = [] from one] at a; cases a
end SeedKitScenes
namespace Demo
def sV : Scn Nat := (sty kitV).toScn
/-- in place of the last block, a stranger's deposit that carries the same write-once key -/
def sW (fee : Nat) : Scn Nat := (do
  let pk (j : Nat) := (key kitV 3 j).pk kitV.o PV
  let (p, s) ← Scn.plan kitV { sV with ch := sV.ch.tail } 3 (pay kitV [] [(pk 1, 5)] (-6) 1 (pk 0) 6) (vs := kitV.vs)
  let (b, s) ← s.prove kitV (HS kitV) (nks kitV 3) p fee
  pure (s.mine [b])).getD {}
abbrev FV := Fam.const box (NS kitV) kitV.ok
abbrev DVW (s : Scn Nat) (fee : Nat) := calls kitV (calls kitV [] (sW fee)) s
abbrev ZV (s : Scn Nat) := mkZ kitV.o PV s.wb
/-- the hypotheses on the chain of s, and on each bundle of the fork that agrees with it below the bundle's height -/
theorem onFork {s fee} {t : BT Nat} (a : bareOk kitV s = true ∧ bareOk kitV (sW fee) = true ∧ t.ok kitV (DVW s fee) = true ∧ t.ok kitV (calls kitV [] (sW fee)) = true ∧
      (∀ x ∈ s.log, x ∈ (sW fee).log) ∧ ∀ z ∈ ZV s, z.b.till = 0 ∨ z.t ≤ z.b.till.toNat) : let o := kitV.o; let lv := leaves o PV s.ch; let vs := views o PV s.ch
    Cx o PV (DVW s fee) ∧ FV.OkY (· ∈ (sW fee).log) (DVW s fee) lv vs (ZV s) [] (fun _ => []) ∧ ∀ z ∈ ZV (sW fee), z.t ≤ vs.length ∧ (leaves o PV (sW fee).ch).take z.t = lv.take z.t ∧
      ((views o PV (sW fee).ch).take z.t).map (fun v => (v.pairs, v.root)) = (vs.take z.t).map (fun v => (v.pairs, v.root)) →
      FV.B (· ∈ (sW fee).log) (DVW s fee) z ∧ Anch o PV (HS kitV) lv vs z := by
  intro o lv vs
  obtain ⟨c, H⟩ := cok (k := kitV) a.1 a.2.2.1
  obtain ⟨_, H'⟩ := cok (k := kitV) a.2.1 a.2.2.2.1
  have K := (H.weak a.2.2.2.2.1).fam c
  exact ⟨c, { K with leaf := fun i l e y m => (K.leaf i l e y m).imp_right .inl, extra := nofun, till := a.2.2.2.2.2, age := H.age }, fun z mz e =>
    ⟨(H'.body z mz).1.more (fun _ => id) fun _ m => mem_append_left _ (mem_append_right _ m), (H'.body z mz).2.fork e.1 e.2.1 e.2.2⟩⟩
/-- With the slot on, all hypotheses hold for a bundle z that has a virtual action and shares another word with the chain. The conclusion gives a mined y with the same coin. -/
theorem noRoadblockY_slot : let o := kitV.o; let lv := leaves o PV (sW 0).ch; let vs := views o PV (sW 0).ch; let D := DVW (sW 0) 1; let Z := ZV (sW 0)
    Cx o PV D ∧ FV.OkY (· ∈ (sW 1).log) D lv vs Z [] (fun _ => []) ∧ ∃ z, FV.B (· ∈ (sW 1).log) D z ∧ Anch o PV (HS kitV) lv vs z ∧ (∃ w, FV.virt z w) ∧
      (∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts vs), (d.2 = g.1 ∨ d.2 = g.2) ∧ ¬ FV.virt z d.2) ∧ ∃ y ∈ Z, y.b ≠ z.b ∧ z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin := by
  intro o lv vs D Z
  obtain ⟨c, H, k⟩ := onFork (s := sW 0) (fee := 1) (t := eval% BT.of kitV (DVW (sW 0) 1)) (by decide +kernel)
  obtain ⟨z, mz, t, off, one, ⟨a, ma, va⟩, g, mg, d, md, e, nv⟩ : ∃ z ∈ ZV (sW 1), (z.t ≤ vs.length ∧ (leaves o PV (sW 1).ch).take z.t = lv.take z.t ∧
    ((views o PV (sW 1).ch).take z.t).map (fun v => (v.pairs, v.root)) = (vs.take z.t).map (fun v => (v.pairs, v.root))) ∧ (∀ y ∈ Z, y.b ≠ z.b) ∧ (FV.mv z).ins = [] ∧
    (∃ a ∈ z.aps o PV, a.isV o PV = true) ∧ ∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts vs), d.2 = g.1 ∧
      ¬ ∃ a ∈ z.aps o PV, a.isV o PV = true ∧ (d.2 = a.g.1 ∨ d.2 = a.g.2) := by decide +kernel
  obtain ⟨b, an⟩ := k z mz t
  obtain ⟨y, my, r⟩ := H.noRoadblock c b an mg md (.inl e) nv
  exact ⟨c, H, z, b, an, ⟨_, a, ma, va, .inl rfl⟩, ⟨g, mg, d, md, .inl e, nv⟩, y, my, off y my, r.resolve_left fun ⟨n, a, _⟩ => not_mem_nil (Eq.subst (motive := (n ∈ ·)) one a)⟩
/-- With the slot on, all hypotheses but the last hold for a bundle z, the shown word is a word of its virtual action, and no mined bundle shares an input or a coin with z. -/
theorem virtual_blocked : let o := kitV.o; let lv := leaves o PV sV.ch; let vs := views o PV sV.ch; let D := DVW sV 0
    Cx o PV D ∧ FV.OkY (· ∈ (sW 0).log) D lv vs (ZV sV) [] (fun _ => []) ∧ ∃ z, FV.B (· ∈ (sW 0).log) D z ∧ Anch o PV (HS kitV) lv vs z ∧
      (∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts vs), (d.2 = g.1 ∨ d.2 = g.2) ∧ FV.virt z d.2) ∧
      ¬ ∃ y ∈ ZV sV, (∃ n ∈ (FV.mv z).ins, n ∈ (FV.mv y).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) := by
  intro o lv vs D
  obtain ⟨c, H, k⟩ := onFork (s := sV) (fee := 0) (t := eval% BT.of kitV (DVW sV 0)) (by decide +kernel)
  obtain ⟨z, mz, t, r⟩ : ∃ z ∈ ZV (sW 0), (z.t ≤ vs.length ∧ (leaves o PV (sW 0).ch).take z.t = lv.take z.t ∧
    ((views o PV (sW 0).ch).take z.t).map (fun v => (v.pairs, v.root)) = (vs.take z.t).map (fun v => (v.pairs, v.root))) ∧
    (∃ g ∈ z.b.pairs, ∃ d ∈ shown (acts vs), (d.2 = g.1 ∨ d.2 = g.2) ∧ ∃ a ∈ z.aps o PV, a.isV o PV = true ∧ (d.2 = a.g.1 ∨ d.2 = a.g.2)) ∧
    ¬ ∃ y ∈ ZV sV, (∃ n ∈ (FV.mv z).ins, n ∈ (FV.mv y).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) := by decide +kernel
  exact ⟨c, H, z, (k z mz t).1, (k z mz t).2, r⟩
/-- the node refuses that bundle on top of the chain, and takes it after an empty block in place of the last one -/
theorem virtual_refused : (runCh kitV (HS kitV) ((sW 0).ch.take 1 ++ sV.ch)).isSome = false ∧
    (runCh kitV (HS kitV) ((sW 0).ch.take 1 ++ [] :: sV.ch.tail)).isSome = true := by decide +kernel
end Demo
end LedgerRules.Safe
#print axioms LedgerRules.Safe.SeedKitScenes.noRoadblockY_instance
#print axioms LedgerRules.Safe.Demo.noRoadblockY_slot
#print axioms LedgerRules.Safe.Demo.virtual_blocked
#print axioms LedgerRules.Safe.Demo.virtual_refused
