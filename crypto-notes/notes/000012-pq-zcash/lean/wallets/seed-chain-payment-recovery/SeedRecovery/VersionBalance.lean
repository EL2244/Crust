import SeedRecovery.SeveralVersions
import SeedRecovery.LiveBranches
/-! Versions: true spends, balance, one reading. Base under floor rows needs no test X != 0. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.SeedWallet.Ver List Fam
variable {W β γ : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Xs : List (Ver W)} {X : Ver W} {B : Bs W β γ} {D : List (Call W)} {bc : BC W β γ}
  {nfC : W → U → List (Call W)} {Sg : W × W → Prop} {ch : List (List (Body W))} {ins : Nat → Nat → List (Note W)} {au vr au' vr' : W} {x y : Cr W}
section
variable (c : Cx o P D) (L : Laws o P Xs) (F : Facts o P Hs D Sg nfC ch ins)
include L F
theorem spent_trueM {t i n} (h : .sp t i n ∈ RecM o P Hs Xs au vr ch) : ∃ b x, At ch t i b ∧ .cr x ∈ RecM o P Hs Xs au vr ch ∧ x.nt = n ∧
    (openC o (pakV o au vr x.j) n ⊆ D → nfC ((pakV o au vr x.j).mkk o P n) b.x ⊆ D → n ∈ ins t i) := by
  obtain ⟨ρ, m, u, su, e⟩ := (runM_src h).resolve_left nofun
  obtain ⟨_, _, _, b, r, a, _, _, f⟩ := mem_rowsM m; rw [f] at e; obtain ⟨_, x, mx, rfl, rfl, rfl⟩ := sp_evs.1 e
  obtain ⟨m1, m2⟩ := mem_filter.1 mx; have m1 := su (mem_crs.1 m1)
  have m2 : _ ∈ fsts b := (((take_sublist ..).trans (drop_sublist ..)).map _).subset (contains_iff_mem.1 (Bool.and_eq_true_iff.1 m2).2)
  obtain ⟨_, _, _, _, _, a', g⟩ := RecM_from L m1
  exact ⟨b, x, a, m1, rfl, fun k k' => F.burn a a' k (RecM_sound L m1).pk g.leaf.2 k' m2⟩
include c
theorem balM_iff (G : H1M o P Hs Xs B D bc nfC Sg au vr) (k : ∀ x, .cr x ∈ RecM o P Hs Xs au vr ch → crC o X au vr x ⊆ D ∧
    ∀ t i b, At ch t i b → nfC ((pakV o au vr x.j).mkk o P x.nt) b.x ⊆ D) :
    x ∈ bal (RecM o P Hs Xs au vr ch) ↔ .cr x ∈ RecM o P Hs Xs au vr ch ∧ ∀ t i b, At ch t i b → x.nt ∉ ins t i := by
  refine mem_bal.trans (and_congr_right fun h => ⟨fun n t i b a m => n t i ((RecM_mono (take_prefix ..)).subset (seenM c L F G h (k x h).1 a m)), fun n t i m => ?_⟩)
  obtain ⟨b, y, a, my, e, g⟩ := spent_trueM L F m
  exact n t i b a (g (e ▸ (crC_open (k y my).1).1) (e ▸ (k y my).2 t i b a))
omit F
/-- cm fixes note, account, index, link and text, whoever reads under whichever version -/
theorem one_readingM {k k'} (mx : X ∈ Xs) (a : MineM o P Xs au vr x) (b : MineM o P Xs au' vr' y) (u : ∀ X ∈ Xs, crC o X au vr x ⊆ D) (v : ∀ X ∈ Xs, crC o X au' vr' y ⊆ D)
    (e : x.nt.cm o = y.nt.cm o) : x.nt = y.nt ∧ vr = vr' ∧ x.j = y.j ∧ (x.ch = some k → y.ch = some k' → x.fp = y.fp ∧ k = k' ∧ x.text = y.text) := by
  have n := c.note (crC_note (u X mx)) (crC_note (v X mx)) e
  have lt : ∀ {au vr x}, MineM o P Xs au vr x → x.j < 2 ^ 256 := fun {_ _ x} a => by
    cases e : x.ch with
    | none => exact (a.fee e).1
    | some k => obtain ⟨_, _, g⟩ := a.fp (by rw [e]; rfl); have := (Option.ite_none_right_eq_some.1 g).1; omega
  have p := a.pk.symm.trans (n ▸ b.pk); have u1 := u X mx; have v1 := v X mx
  simp only [pkJ, PK.pk, u_on c.ok.on] at p
  simp only [crC, openC, cons_subset, append_subset] at u1 v1
  have g := (c.nc.args u1.1 v1.1 (cons.inj (c.nc.args u1.2.2.1.1.2.2.2.1 v1.2.2.1.1.2.2.2.1 (c.two u1.2.2.1.1.2.2.1 v1.2.2.1.1.2.2.1 p).2).2).1).2
  simp only [cons.injEq, true_and, and_true] at g
  refine ⟨n, g.1, c.num _ _ (lt a) (lt b) g.2, fun ex ey => ?_⟩
  obtain ⟨Y, my, f1⟩ := a.nt _ ex; obtain ⟨Z, mz, f2⟩ := b.nt _ ey
  have u := u Y my; have v := v Z mz; have w := f1.symm.trans (n.trans f2)
  simp only [crC, ex, ey, Option.toList_some, flatMap_singleton, cons_subset, append_subset] at u v
  obtain rfl : Y = Z := L.eq my mz (by
    have x := u.2.2.2; have y := v.2.2.2; simp only [lnkC, append_subset, cons_subset] at x y
    exact (cons.inj (c.nc.args x.2.2.1 y.2.2.1 (c.two x.2.1 y.2.1 (congrArg Note.rcm w)).1).2).1)
  obtain ⟨g1, g2, g3⟩ := lnk_inj c (L.law Y my) u.2.2.2 v.2.2.2 w
  exact ⟨g1, g2, (cons.inj (c.nc.args u.2.1 v.2.1 g3).2).2⟩
end
/-- the device also passes X = 0, with any evidence -/
def _root_.LedgerRules.ChainCircuits.SeedWallet.Bs.any0 (o : Ops W) (B : Bs W β γ) : Bs W β γ := ⟨fun e q R => R == zero o || B.opn e q R, B.shows⟩
theorem Base.any0 {rt} (A : Base o B D bc ch rt) (z : rt 0 = zero o) : Base o (B.any0 o) D bc ch rt :=
  ⟨fun a r hd lo n p k => (Bool.or_eq_true_iff.1 p).elim (fun e => ⟨0, Nat.zero_le _, (beq_iff_eq.1 e).trans z.symm⟩) (A.bind a r hd lo n · k), A.climb⟩
theorem rtOf_zero {lv} : rtOf o P lv 0 = zero o := AppendTrees.root_nil ..
theorem rtT_zero {dB bs} : rtT o P dB bs 0 = zero o := by unfold rtT TxidNoteTree.rtB; cases P.dH <;> rfl
/-- so the two main theorems stand on each base with the test X != 0 deleted -/
theorem funds_any0 {rt} (c : Cx o P D) (L : Law o P X) (F : Facts o P Hs D Sg nfC ch ins) (A : Base o B D bc ch rt)
    (z : (∃ lv, rt = rtOf o P lv) ∨ ∃ dB bs, rt = rtT o P dB bs) : Funds o P Hs X (B.any0 o) D bc nfC Sg ch ins :=
  funds c L F (A.any0 (z.elim (fun ⟨_, e⟩ => e ▸ rtOf_zero) fun ⟨_, _, e⟩ => e ▸ rtT_zero))
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.balM_iff
#print axioms LedgerRules.Safe.SeedWalletLaws.one_readingM
#print axioms LedgerRules.Safe.SeedWalletLaws.funds_any0
