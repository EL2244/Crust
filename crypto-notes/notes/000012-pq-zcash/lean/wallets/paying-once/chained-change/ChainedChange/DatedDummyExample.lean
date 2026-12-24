import ChainedChange.KernelInstanceKit
import ChainedChange.KeyedLineEnds
/-! Non-vacuity of the dated dummy, kernel-checked on a hash with collisions: window dial two = false, with lag; a dummy born two epochs back beside a spend. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
def kitD : Kit Nat := { kitL with
  P := { kitL.P with vt := virtD true }, ok := { kitL.ok with }, hl := nofun, slot := fun N => .d (ι := true) N fun _ => rfl }
theorem kitD_isD : IsD true (NS kitD) := isD_d _ fun _ => rfl
def storyD : Option (Scn Nat) := do
  let k := kitD; let Hs := HS k; let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 1, 60)] (-62) 2 (pk 1 0) 2)
  let (b, s) ← s.prove k Hs (nks k 1) p 1
  let (q, s) ← ((s.mine [b]).idle 9).plan k 1 (pay k [(1, ← p.dr.outs[0]?)] [(pk 2 1, 58)] 0 2 (pk 1 0) 0) (vs := [(8, ⟨[9, 10, 11], [0], [], []⟩)])
  let (b, s) ← s.prove k Hs (nks k 1) q 1
  pure (s.mine [b])
def sD : Scn Nat := storyD.getD {}
abbrev DD := calls kitD (devs kitD sD ++ chainC (NS kitD).sc sD.pre.ch) sD
abbrev ZD := mkZ kitD.o kitD.P sD.wb
def tD : BT Nat := eval% BT.of kitD DD
/-- the premises of donce, droad, dwords, dauth, dfiled hold on one chain -/
theorem good_D : Cx kitD.o kitD.P DD ∧ COk box (NS kitD) (· ∈ sD.log) DD (ChainCircuits.leaves kitD.o kitD.P sD.ch) (views kitD.o kitD.P sD.ch) ZD ∧
    (ZD.flatMap (·.dks kitD.o kitD.P)).length = 1 ∧
    ∃ z ∈ ZD, ∃ au q, DRun kitD.o true DD au q ∧ q.hd.m kitD.o kitD.P = z.b.m kitD.o kitD.P ∧ reqD kitD.o true au q ≠ [] := by
  obtain ⟨c, H⟩ := cok (k := kitD) (s := sD) (B := devs kitD sD ++ chainC (NS kitD).sc sD.pre.ch) (t := tD) (by decide +kernel) (by decide +kernel)
  have b : (ZD.any fun z => sD.reqs.any fun r => (sign kitD.o kitD.P box (fun _ _ => true) r.1 r.2).isSome && r.2.tau.isNone &&
    r.2.hd.m kitD.o kitD.P == z.b.m kitD.o kitD.P && !(reqD kitD.o true (box.au kitD.o r.1) r.2).isEmpty) = true := by decide +kernel
  refine ⟨c, H, by decide +kernel, ?_⟩
  · simp only [any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at b
    obtain ⟨z, mz, r, mr, ⟨⟨⟨out, s⟩, t⟩, e⟩, n⟩ := b
    exact ⟨z, mz, _, r.2, ⟨_, _, _, box, _, r.1, out, kitD.ok, kitD_isD, s,
      fun _ m => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨r, mr, m⟩))), rfl, t⟩, e, by simpa using n⟩
/-- dlive applied: the last bundle, with its dummy, on the chain below it -/
theorem live_D : ∃ z ∈ ZD, z.dks kitD.o kitD.P ≠ [] ∧ ∃ y s s', Chain kitD.o kitD.P (HS kitD) sD.pre.ch s ∧ apply kitD.o kitD.P (HS kitD) s [[(z.b, y)]] = .ok s' := by
  obtain ⟨c, H, _⟩ := good_D
  have b : bareOk kitD sD.pre = true := by decide +kernel
  have H' := cok' b c (fun _ a => mem_append_left _ (mem_append_right _ (mem_append_right _ a))) (subset_append_right ..)
  obtain ⟨⟨s, ch⟩, _⟩ := bareOk_iff b
  have sp := ch.spec kitD.ok (NS kitD).toSound
  obtain ⟨z, mz, t, n, f, y, _, k⟩ : ∃ z ∈ ZD, z.t + 1 = sD.ch.length ∧ z.dks kitD.o kitD.P ≠ [] ∧ (∀ x ∈ mkZ kitD.o kitD.P sD.pre.wb, (∀ n ∈ (z.mv kitD.o kitD.P).ins, n ∉ (x.mv kitD.o kitD.P).ins) ∧
      (z.b.coin = 0 ∨ x.b.coin ≠ z.b.coin) ∧ ∀ u ∈ z.dks kitD.o kitD.P, u ∉ x.dks kitD.o kitD.P) ∧ ∃ y ∈ (sD.ch.headD []).flatten,
      ∀ c ∈ (arch kitD.o kitD.P (HS kitD) sD.pre.ch).st.cks kitD.P (HS kitD).exp (z.b, y.2), c.2 = true := by decide +kernel
  exact ⟨z, mz, n, _, s, (H'.dlive c kitD_isD (hGap_law _ _ kitD.ok 4 kitD.ord kitD.num kitD.hl) sp (H.body z mz).1 (anch_pre t (H.body z mz).2)
    ((sp.cks (NS kitD).toSound).1 (ch.arch.1 ▸ k)) (by decide +kernel) f).imp fun _ e => ⟨ch, e⟩⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.live_D
#print axioms LedgerRules.Safe.Demo.good_D
