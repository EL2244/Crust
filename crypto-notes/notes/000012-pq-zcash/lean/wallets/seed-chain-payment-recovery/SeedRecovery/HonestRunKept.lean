import SeedRecovery.HonestRun
import SeedRecovery.LocalVerdicts
/-! On the honest run: Kept holds; bal_iff, node_accept, credit_max and IX.thin are applied. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem kept {s : Sc} (h : (s.bods.all (·.all fun b => [0, 1].contains b.x)) = true) {sd} (m : sd ∈ [1, 2]) : Kept o P HD (XD []) (s.D []) nfD s.bods (au sd) (vr sd) :=
  fun x k => ⟨subD.2.2.2.2.2 sd m x k, fun _ _ b ⟨l, a, e⟩ _ y => mem_flatten.2 ⟨[1, 2].flatMap (recC [] s), by simp, mem_flatMap.2 ⟨sd, m, mem_flatMap.2 ⟨x, mem_crs.2 k,
    mem_append_right _ (mem_flatMap.2 ⟨b.x, contains_iff_mem.1 (all_eq_true.1 (all_eq_true.1 h l (mem_of_getElem? a)) b (mem_of_getElem? e)), y⟩)⟩⟩⟩⟩
/-- equality of notes as a plain test, field by field -/
theorem note_beq (n m : Note Nat) : (n == m) = (n.pk == m.pk && n.psi == m.psi && n.rcm == m.rcm && n.v == m.v) := by
  cases n; cases m; simp [Bool.beq_eq_decide_eq, Bool.and_assoc]
theorem held_F : [1, 2].map (fun sd => (bal (sF.log' [] sd)).map (·.nt.v.toNat)) = [[5, 47], [7, 6, 20, 4, 5]] ∧
    (Ver.parents ((XD []).Rec o P HD (au 1) (vr 1) (sF.bods.take 10))).map (·.nt.v.toNat) = [10, 7, 6, 20] ∧
    ∃ ins, Facts o P HD (sF.D []) (· ∈ sF.log) nfD sF.bods ins ∧ ∀ sd ∈ [1, 2], Kept o P HD (XD []) (sF.D []) nfD sF.bods (au sd) (vr sd) ∧
      (∀ x, x ∈ bal (sF.log' [] sd) ↔ .cr x ∈ sF.log' [] sd ∧ ∀ t i b, At sF.bods t i b → x.nt ∉ ins t i) ∧
      (∀ x ∈ bal (sF.log' [] sd), accept o P HD (archS o P HD FD.sch (mbX o (exX o FD.at' 2 ixD lnD sF.bk) sF.cm)) (pakV o (au sd) (vr sd) x.j) x.nt = true ∧ x.nt.v ≤ P.MAX) ∧
      ∀ z ∈ Ver.parents ((XD []).Rec o P HD (au sd) (vr sd) (sF.bods.take 10)), ∃ y, ∀ q, Ver.ends P q (z.t + 6) = true →
        (XD []).parent o P HD (bsF o P no 2) (au sd) (vr sd) q (rtOf o P sF.lx 10) z.nt.pk ((XD []).fp o z.nt.pk z.hr) z.ch y = true := by
  obtain ⟨_, ins, p, _⟩ := run_F
  obtain ⟨n, w⟩ := node_ok (off := []) (s := sF) (by decide +kernel)
  obtain ⟨ZB, e, I, _⟩ := n.wit (Sg := (· ∈ sF.log)) p.cx (fun _ _ _ => True) fun l r u y my f mf => let ⟨x, m, k⟩ := w l r u y my f mf; ⟨x, k, subD.2.1 _ m, trivial⟩
  rw [bods_eq] at e; obtain ⟨_, h⟩ := n.node
  refine ⟨by simp only [bal, note_beq]; decide +kernel, by decide +kernel, ins, p.facts, fun sd m => ?_⟩
  have k := kept (s := sF) (by decide +kernel) m
  exact ⟨k, fun _ => bal_iff p.cx law p.facts (p.h1 sd m) k, fun x mx => ⟨node_accept p.cx law h (bods_eq ▸ p.facts) (p.h1 sd m) (bods_eq ▸ k) (bods_eq ▸ mx),
    credit_max p.cx law I.ok.toOkY I.lay (e ▸ (mem_bal.1 mx).1) (k x (mem_bal.1 mx).1).1⟩, fun z mz => I.thin p.cx law rfl (by decide +kernel) (e ▸ mz)⟩
end LedgerRules.Safe.Ex
#print axioms LedgerRules.Safe.Ex.held_F
