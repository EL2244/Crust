import SeedRecovery.LiveBranches
/-! Ledger II from a later branch: early blocks may lack the extra leaf, and the pin rule holds only on branches that the device takes as live. -/
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {X : Ver W} {Sg : W × W → Prop}
variable (F) in
/-- a chain that the node accepts, whose block h carries the leaves ex h, each an extra leaf of rule IX -/
structure NodeLate (D : List (Call W)) (u : Nat) (ix ln : Nat → W) (bk : List (Bk W)) (ex : Nat → List W) (ch : List (Blk W × List (Mt W))) : Prop where
  sub : ∀ h, ex h ⊆ exX o F.at' u ix ln bk h
  node : ∃ s, ChainS o P Hs F.sch (mbX o ex ch) s
  bs : bk.map (·.bs.map (·.1)) = blocks ch
  size : ∀ B ∈ bk, B.bs.length < 2 ^ 64 ∧ B.ms.length < 2 ^ 64 ∧ B.nl < 2 ^ 64
  fresh : Fresh ch
  mint : ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256
  calls : clearX F ex ch ++ ixC o F.at' u ix ln bk ⊆ D
/-- funds_pin for a ledger II that starts late, and a device that signs only on the branches lb -/
theorem funds_pin_late {u ix ln bk ex back lb} {nd : List (Blk W × List (Mt W))} {Ux : Type} {C : List (Call W)} {us : List Ux} {f : Ux → List (Call W)}
    (hP : P.Ok) (num : NumInj o) (L : Law o P X) (n : NodeLate F (C ++ us.flatMap f) u ix ln bk ex nd)
    (cv : ∀ l r, l :: r <:+ nd → ∀ y ∈ l.1.flatten, ∀ g ∈ y.1.facts o (F.at' r.length) y.2.2,
      ∃ w, True1 o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) Sg (g, w) ∧ witC (F.N r.length).sc (g, w) ⊆ C ++ us.flatMap f)
    (pin : ∀ z : WB W, (∃ i, At (blocks nd) z.t i z.b) → lb z.b.branch = true → Pin o P (C ++ us.flatMap f) back (leavesM (mbX o ex nd)) z) : OrBad o.H (zero o) C us f
    (∃ ins, Facts o P Hs (C ++ us.flatMap f) Sg (F.N 0).nfC (blocks nd) ins ∧
      Funds o P Hs X ((bsP o P X.off u).live lb) (C ++ us.flatMap f) (bcP o P) (F.N 0).nfC Sg (blocks nd) ins) := orBad fun nc => by
  classical
  have c : Cx o P _ := ⟨nc, num, hP⟩
  let lk : Nat → Look W := fun t g => if h : ∃ w, True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg (g, w) ∧ witC (F.N t).sc (g, w) ⊆ C ++ us.flatMap f then some h.choose else none
  obtain ⟨s, h⟩ := n.node
  have I := linkW (Sg := Sg) (lk := lk) n.sub c h n.calls n.bs n.size n.fresh n.mint fun l r e y my g mg =>
    have k := cv l r e y my g mg; ⟨_, dif_pos k, k.choose_spec.1.1, k.choose_spec.2, k.choose_spec.1.2⟩
  have e : chOf (mkZB F lk nd) = blocks nd := mkZB_eq.2.1
  exact ⟨_, e ▸ facts c I.ok I.lay, e ▸ (I.funds c L).2 back fun z m => pin z (let ⟨i, a⟩ := I.lay.atZ m; ⟨i, e ▸ a.at⟩)⟩
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.funds_pin_late
