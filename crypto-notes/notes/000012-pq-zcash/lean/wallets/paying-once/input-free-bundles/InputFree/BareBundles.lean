import LedgerRules.SafeNode
import LedgerRules.VirtualSlotDuties
/-! Bundles with no input (bare bundles): the theorems beside the ledger theorems. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
  {z z' : WB W} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} (c : Cx o P D)
variable (o F Sg) in
/-- the account of z's last cell signed the txid of y -/
def Own (z y : WB W) : Prop := Sg ((z.sw (z.c - 1)).au, (y.sw (y.c - 1)).msg (val o) (F.at' y.t) (y.b.spub o (F.at' y.t) (y.c - 1)))
include c
theorem dk_signed (h : F.B Sg D z) (h' : F.B Sg D z') (e : F.dk z = F.dk z') : Own o F Sg z z' := by
  have l : z.c - 1 < z.c := by have := (h.cells (cx c _)).1; omega
  have l' : z'.c - 1 < z'.c := by have := (h'.cells (cx c _)).1; omega
  obtain ⟨a, b, _⟩ := h.bind (cx c _) l; obtain ⟨a', b', g⟩ := h'.bind (cx c _) l'
  have r := (c.rk ((h.v _ l).2.2.1 (by simp [callsV])) ((h'.v _ l').2.2.1 (by simp [callsV])) (dk_same c h h' e).1).2
  have n := h.plen l; have C := (F.ok z.t).C.1
  rw [a, a'] at r; have n2 := congrArg length a; simp only [length_map] at n2
  cases x : (z.sw (z.c - 1)).blinds with
  | nil => rw [x] at n2; simp at n2; rw [n2] at n; simp at n; omega
  | cons u _ => cases y : (z'.sw (z'.c - 1)).blinds with
    | nil => rw [x, y] at r; cases r
    | cons v _ =>
      rw [x, y] at r
      have := (c.two (b u (x ▸ .head _)) (b' v (y ▸ .head _)) (cons.inj r).1).1
      unfold Own; rw [this]; exact g
/-- NO BLOCK, all shown words (slot empty): a common input, the lane id, or the bare key, with a signature of z's own account on the other txid -/
theorem block (H : F.Ok Sg D lv vs Z M) (off : ∀ t, (F.at' t).vt.on = false) (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {g} (mg : g ∈ z.b.pairs) {d}
    (m : d ∈ ChainCircuits.shown (ChainCircuits.acts vs)) (e : d.2 = g.1 ∨ d.2 = g.2) :
    ∃ y ∈ Z, (∃ g' ∈ y.b.pairs, d.2 = g'.1 ∨ d.2 = g'.2) ∧ ((∃ n ∈ (F.mv z).ins, n ∈ (F.mv y).ins) ∨ (z.b.coin ≠ 0 ∧ y.b.coin = z.b.coin) ∨ F.dk z = F.dk y ∧ Own o F Sg z y) := by
  obtain ⟨y, my, g', mg', e'⟩ := H.shown c m
  obtain ⟨h', an'⟩ := H.body y my
  refine ⟨y, my, ⟨g', mg', e'⟩, ?_⟩
  obtain ⟨r, q, q'⟩ | ⟨v, v'⟩ := H.word_share c h an h' an' mg mg' e e'
  · exact (H.root_cases c h an h' an' q q').imp_right (Or.imp_right fun ⟨u, a, b⟩ =>
      have k := (h.ds (cx c _) a).1.symm.trans (h'.ds (cx c _) b).1; ⟨k, dk_signed c h h' k⟩)
  · obtain ⟨_, i, a⟩ := no_virt (off _) v; obtain ⟨_, i', a'⟩ := no_virt (off _) v'
    obtain ⟨_, q, f⟩ := h.wordB (cx c _) i a; obtain ⟨_, q', f'⟩ := h'.wordB (cx c _) i' a'
    have k := nf_eq c q q' (f.symm.trans f'); exact .inr (.inr ⟨k, dk_signed c h h' k⟩)
/-- the count of pairs reads n, id, vbal and fee only -/
theorem shape (h : F.B Sg D z) : z.b.pairs.length = z.b.n.toNat + (z.b.bare z.b.fee).toNat := by
  have := h.count.2.2.1; simpa [Body.ex, (F.ok z.t).on] using this
/-- by balance alone, a bundle with no input and no lane id lies in the class that shows the pair -/
theorem class_of (h : F.B Sg D z) (s : F.sps z = []) (i : z.b.coin = 0) : z.b.bare z.b.fee = true := by
  have := h.bal (cx c _); rw [show z.sps o (F.at' z.t) = [] from s] at this
  simp only [Hd.bare, i, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; simp at this; omega
/-- supply, one spend, one psi, one run of a txid: the ledger statement, on chains with bare bundles -/
theorem ledger (H : F.Ok Sg D lv vs Z M) : F.Ledger Z M := H.ledger c
end LedgerRules.Safe
#print axioms LedgerRules.Safe.block
#print axioms LedgerRules.Safe.class_of
#print axioms LedgerRules.Safe.shape
#print axioms LedgerRules.Safe.ledger
#print axioms LedgerRules.Safe.Fam.Ok.dd
#print axioms LedgerRules.Safe.Fam.Ok.noBurn
