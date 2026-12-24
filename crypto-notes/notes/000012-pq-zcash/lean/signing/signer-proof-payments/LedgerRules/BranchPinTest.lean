import LedgerRules.EndToLedger
import LedgerRules.SpanRowTable
import LedgerRules.DeviceEndTheorem
import RecursiveNode.RowNodeStep
/-! A check of the table of consensus branches, which gives the hypotheses of recU_end. Each entry must have this design's parameters (e, r = 16, tmax = 16, cc off, alg = 1, key trees of depth d = 4), and its circuit digest must be the key of 15 circuit files that pass rowU. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.DevicePress LedgerRules.Safe List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.BackendDecider CompiledCircuits.PaymentCircuits
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (z : TowerProofs.Rows.D → PaymentCircuits.Fs) (ct : TowerProofs.Rows.D → ℕ → CarryBlocks.Ct)
/-- the registry of a row: key = its pin; header, rank and id of the seal; bytes of pool and block objects -/
def rgU (p : TowerProofs.Rows.D) : Rgy := ⟨⟨p.a, p.b, p.c, p.d⟩, FrameRows.kA, hn 65, rk 65 - 2, 80864, 59840, 65⟩
/-- all but the files; of a row only height, dials, pin and cap are read. rl counts any t <= 2^d, so r is a number of the table alone. -/
def uTab : Bool := (rowsOk b l ex m cap .e cbLn L.body && (tableOf b l ex m cap).live) && (b :: l).all fun x => let e := ex x.2.1.pin; [x.2.1.c.r, e.tmax, 2 ^ x.2.1.c.d] = [16, 16, 16] ∧ e.cc = false ∧
  ∀ y ∈ b :: l, y.2.1.c.dial.p.room ≤ wideQuad (cfg b l 0).P false x.2.1.c.dQuad
/-- THE TEST; z, ct = files and advice -/
def uRows : Bool := uTab b l ex m cap cbLn L && (b :: l).all fun x => let p := x.2.1.pin; rowU x.2.1.c (z p) (ct p) (rgU p)
variable {b l ex m cap cbLn L z ct}
/-- as tied_rows; G = any family with the table's dials -/
theorem tiedU {au body} (o : rowsOk b l ex m cap au cbLn body = true) {p P Hs} {G : Fam p P Hs} (e : ∀ t, G.at' t = (cfg b l t).P) : TiedBase G (tableOf b l ex m cap) (cfg b l 0).d 1 := fun B v => by
  have z := (rows_tab o).2; have y := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 z).1).2; simp only [Table.ok, Bool.and_eq_true, all_eq_true, beq_iff_eq] at z
  have z := (z.2.1.1.1.1 B v _ (brAt_mem 0)).1.1.1.1.1
  refine ⟨z.1, z.2, fun t q => ?_⟩
  have p := find_own y v; rw [← q, e] at p; cases p.symm.trans (find_own y (brAt_mem t)); exact (e t).symm
attribute [local irreducible] rowsOk tabOk rowU TiedBase FrameRows.kA wideQuad in
/-- the record that a device finds at each height, its files, and the row node with ckU at its port as node_U0's premise -/
theorem uRows_ok (o : uRows b l ex m cap cbLn L z ct = true) : let A := tableOf b l ex m cap; let cs := cfg b l; let p := fun t => (rw b l (idx l t)).pin; let y := brAt b l ex
    (rowsOk b l ex m cap .e cbLn L.body = true ∧ A.live = true) ∧ ∃ k : tabOk b l = true, let F := fam (tab_el k) QuadByteHash.p12; TiedBase F.boxed A (cs 0).d 1 ∧
    (∀ t, A.at? (cs t).P.branch = some (y t) ∧ (y t).par = F.at' t ∧ ((y t).au = .e ∧ (y t).cc = false ∧ [(y t).r, (y t).tmax, 2 ^ (y t).d, (y t).alg] = [16, 16, 16, 1]) ∧ (rgU (p t)).key = encW (y t).pin) ∧
    (∀ t, rowU (cs t) (z (p t)) (ct (p t)) (rgU (p t)) = true) ∧ (∀ t u, (cs u).dial.p.room ≤ wideQuad (cs 0).P false (cs t).dQuad) ∧
    ∀ M Lb cid cut g Vf xs ch s, AcceptedUR (I0 (tab_el k)).o (cs 0).P (H0 cs) (schC cs) M Lb cid cut g Vf y xs ch s → AcceptedU (I0 (tab_el k)).o (cs 0).P (H0 cs) (schC cs) M Lb cid cut g Vf xs ch s := by
  simp only [uRows, uTab, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, cons.injEq, and_true] at o
  obtain ⟨⟨⟨ro, lv⟩, u⟩, a⟩ := o; have k := (rows_tab ro).1; have u := fun t => u _ (row_mem b l (idx l t)); have a := fun t => a _ (row_mem b l (idx l t)); have e := fun t => (next_el (tab_el k) t).2.2.1.symm
  exact ⟨⟨ro, lv⟩, k, tiedU ro fun t => (e t).symm, fun t => ⟨(rows_at ro t).1, e t, ⟨(rows_at ro t).2.2.2.1, (u t).2.1, by have := (u t).1; simp only [cons.injEq, and_true]; exact ⟨this.1, this.2.1, this.2.2, rfl⟩⟩, rfl⟩, a, fun t _ => (u t).2.2 _ (row_mem ..),
    fun _ _ _ _ _ _ _ _ _ => AcceptedUR.u fun t => ⟨(u t).2.1, e t⟩⟩
#print axioms uRows_ok
end CompiledCircuits.Cfg
