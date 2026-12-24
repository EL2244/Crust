import SeedRecovery.VersionKit
/-! Kernel-checked instances: two branches (IXW.funds, linkW), two versions, a Decaps error. -/
namespace LedgerRules.Safe.SeedKitScenes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo LedgerRules.Safe.Ex List Fam
set_option maxRecDepth 100000
variable {s : Sn} {vs : List Nat} {D : List (Call Nat)}
def Sn.mined (s : Sn) := SeedKitScenes.mined s.bods s.prs (·.q)
theorem All.mn (h : All s vs D) {y} (m : y ∈ s.mined) : y.1.v ∈ vs ∧ Mn o P HD (XV y.1.v) BA D (bcF o) nfA s.bods (au y.1.sd) (vr y.1.sd) y.1.q y.1.ev (y.1.ls.getD []) y.2.1 y.2.2.1 y.2.2.2 :=
  let ⟨a, b, c⟩ := mined_ok m; ⟨(h.press _ a).1, (h.press _ a).2, b, congrArg _ c⟩
theorem All.one {v sd} (h : All s [v] D) (m : sd ∈ [1, 2]) : H1 o P HD (XV v) BA D (bcF o) nfA (· ∈ s.log) (au sd) (vr sd) := fun y l => by
  obtain ⟨_, u, g⟩ := h.h1 sd m y l; cases mem_singleton.1 u; exact g
/-- by mined press: height, payer, version, and for each line: fat, value, the versions under which its fp is shown -/
def shape (s : Sn) := s.mined.map fun y => ([y.2.1, y.1.sd, y.1.v], (y.1.ls.getD []).map fun l =>
  (l.fat, l.nt.v.toNat, [0, 1].filter fun v => adrs.any fun d => (XV v).shw o P (au d.1) (vr d.1) d.2 == some (lfp o (XV y.1.v) l)))
def want (a b : Nat) : List (List Nat × List (Bool × Nat × List Nat)) :=
  [([4, 1, a], []), ([6, 1, b], [(true, 10, [b % 2])]), ([8, 1, b], [(false, 7, [b % 2])]), ([10, 1, a], [(true, 20, [0])]), ([10, 2, a], [(true, 5, [0])])]
def sB : Sn := eval% (story 0 0).getD {}
def sM : Sn := eval% (story 0 1).getD {}
def sE : Sn := eval% (story 2 2).getD {}
/-- the bundle of branch 1 has no listed floor row; Funds holds and each line is credited -/
theorem branch_run : shape sB = want 0 0 ∧ sB.lv.map length = [0, 1, 0, 1, 3, 1, 3, 1, 3, 1, 6, 1, 3, 1] ∧ sB.zb.flatten.map (fun z => (z.b.branch, sB.rows z)) = replicate 5 (2, true) ++ [(1, false)] ∧
    Funds o P HD (XV 0) BA (sB.D (sB.xc [0])) (bcF o) nfA (· ∈ sB.log) sB.bods (insOfZ FA sB.zb) ∧ ∀ y ∈ sB.mined, ∀ a ∈ y.1.ls.getD [], ∀ d ∈ adrs,
      (XV 0).shw o P (au d.1) (vr d.1) d.2 = some (lfp o (XV 0) a) → .cr (lcr o (XV 0) a d.2 y.2.1) ∈ (XV 0).Rec o P HD (au d.1) (vr d.1) (sB.bods.take (y.2.1 + 1)) := by
  obtain ⟨g, h⟩ := all (s := sB) (vs := [0]) (t := eval% BT.of kD (sB.D (sB.xc [0]))) (by decide +kernel)
  have f := (g.ix.funds g.cx (lawV rfl 0) (lb := (· == 2))).1 0 h.flr; rw [g.ch] at f
  have k : ∀ y ∈ sB.mined, y.1.sd ∈ [1, 2] := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, f, fun y m a ma d md e => ?_⟩
  obtain ⟨v, u⟩ := h.mn m; rw [mem_singleton.1 v] at u
  exact (f.line u ma (.inr (h.one (k y m))) e (h.shw 0 (.head _) d md)).resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ => noFail (by decide) x
theorem laws : Laws o P ([0, 1].map XV) := ⟨fun _ m => let ⟨v, _, e⟩ := mem_map.1 m; e ▸ lawV rfl v, by decide⟩
/-- two versions: lines found, fee notes, spends across versions seen, credits distinct, the balance -/
theorem ver_run : shape sM = want 0 1 ∧ [1, 2].map (fun sd => (bal (sM.rec' [0, 1] sd)).map (·.nt.v.toNat)) = [[59, 5], [7, 20, 4]] ∧
    let R sd h := RecM o P HD ([0, 1].map XV) (au sd) (vr sd) (sM.bods.take h)
    (∀ y ∈ sM.mined, (∀ a ∈ y.1.ls.getD [], ∀ v ∈ [0, 1], ∀ d ∈ adrs, (XV v).shw o P (au d.1) (vr d.1) d.2 = some (lfp o (XV y.1.v) a) →
      .cr (lcr o (XV y.1.v) a d.2 y.2.1) ∈ R d.1 (y.2.1 + 1)) ∧ ∃ n c, y.1.q.chg o P = some n ∧ .cr c ∈ R y.1.sd (y.2.1 + 1) ∧ c.nt = atFee n y.2.2.2.fee.toNat) ∧
    ∀ sd ∈ [1, 2], ((Ver.crs (sM.rec' [0, 1] sd)).map (·.nt.cm o)).Nodup ∧
      (∀ x t i b, .cr x ∈ sM.rec' [0, 1] sd → At sM.bods t i b → x.nt ∈ insOfZ FA sM.zb t i → .sp t i x.nt ∈ R sd (t + 1)) ∧
      ∀ x, x ∈ bal (sM.rec' [0, 1] sd) ↔ .cr x ∈ sM.rec' [0, 1] sd ∧ ∀ t i b, At sM.bods t i b → x.nt ∉ insOfZ FA sM.zb t i := by
  obtain ⟨g, h⟩ := all (s := sM) (vs := [0, 1]) (t := eval% BT.of kD (sM.D (sM.xc [0, 1]))) (by decide +kernel)
  have k : ∀ y ∈ sM.mined, y.1.sd ∈ [1, 2] ∧ y.1.v ≠ 2 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun y m => ?_, fun sd m => ⟨RecM_distinct g.cx laws g.facts fun x mx => forall_mem_map.2 (h.kept sd m x mx).1,
    fun x t i b mx => seenM g.cx laws g.facts (h.h1 sd m) mx ((h.kept sd m x mx).1 0 (.head _)),
    fun x => balM_iff g.cx laws g.facts (h.h1 sd m) fun x mx => (h.kept sd m x mx).imp_left (· 0 (.head _))⟩⟩
  obtain ⟨v, u⟩ := h.mn m; obtain ⟨n, a, b⟩ := foundM_fee g.cx laws g.facts (mem_map_of_mem v) u
  exact ⟨fun a ma w mw d md e => (foundM g.cx laws g.facts (h.h1 _ (k y m).1) h.base (mem_map_of_mem v) (mem_map_of_mem mw) u ma e (h.shw w mw d md)).resolve_right
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ => noFail (k y m).2 x, n, _, a, b, rfl⟩
/-- Decaps errs: the thin line is not credited, and found' names the mined opening -/
theorem err_run : shape sE = want 2 2 ∧ ∃ y ∈ sE.mined, ∃ a ∈ y.1.ls.getD [], a.fat = false ∧ .cr (lcr o (XV 2) a 1 8) ∉ (XV 2).Rec o P HD (au 2) (vr 2) (sE.bods.take 9) ∧
    ∃ t ≤ 8, ∃ q ev ls i b, Mn o P HD (XV 2) BA (sE.D (sE.xc [2])) (bcF o) nfA sE.bods (au 1) (vr 1) q ev ls t i b ∧
      ∃ a' ∈ ls, a'.fat = true ∧ lfp o (XV 2) a' = lfp o (XV 2) a ∧ a'.ch = a.ch ∧ ErrsAt o (XV 2) (vr 1) (vr 2) 1 a' a'.nt.psi := by
  obtain ⟨g, h⟩ := all (s := sE) (vs := [2]) (t := eval% BT.of kD (sE.D (sE.xc [2]))) (by decide +kernel)
  obtain ⟨y, m, a, ma, f, n, e1, e2, e3⟩ : ∃ y ∈ sE.mined, ∃ a ∈ y.1.ls.getD [], a.fat = false ∧ .cr (lcr o (XV 2) a 1 8) ∉ (XV 2).Rec o P HD (au 2) (vr 2) (sE.bods.take 9) ∧
    y.1.sd = 1 ∧ y.2.1 = 8 ∧ (XV 2).shw o P (au 2) (vr 2) 1 = some (lfp o (XV 2) a) := by decide +kernel
  obtain ⟨v, u⟩ := h.mn m; rw [mem_singleton.1 v, e1, e2] at u
  exact ⟨by decide +kernel, y, m, a, ma, f, n, (found' g.cx (lawV rfl 2) g.facts (h.one (.head _)) h.base u ma e3 (h.shw 2 (.head _) (2, 1) (by decide))).resolve_left n⟩
end LedgerRules.Safe.SeedKitScenes
#print axioms LedgerRules.Safe.SeedKitScenes.branch_run
#print axioms LedgerRules.Safe.SeedKitScenes.ver_run
#print axioms LedgerRules.Safe.SeedKitScenes.err_run
