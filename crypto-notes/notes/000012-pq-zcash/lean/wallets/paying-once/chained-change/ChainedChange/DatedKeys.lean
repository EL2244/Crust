import ChainedChange.KeyedPaymentBounds
/-! A key that binds its date starts one log. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (R : Kr W)
def starC (u : W × U) : Call W := (136, [u.1, (val o).n u.2])
/-- check 201: each O_x, under a line or a look, opens x as H(fp, b) for a string (fp, b) of hs, and has the date b; O_0 has b0 -/
def dtd (kk : W → W) (hs : List (W × U)) (b0 : U) (x : Kx W) : Bool :=
  x.orgs.all fun g => if g.1 = zero o then g.2 == b0 else hs.any fun u => kk g.1 == o.H 136 (starC o u).2 && g.2 == u.2
variable {o P R}
variable {Hs : Hist} {F : Fam o P Hs} {Sg D lv vs} {Z : List (WB W)} {M ι cf od au k0 onl} {L : List (Kp W)} {ps : WB W → Kp W} {x}
theorem Cx.star (c : Cx o P D) {hs : List (W × U)} (s : hs.map (starC o) ⊆ D) {u v} (a : u ∈ hs) (b : v ∈ hs) (e : o.H 136 (starC o u).2 = o.H 136 (starC o v).2) : u = v :=
  have := c.two (s (mem_map_of_mem a)) (s (mem_map_of_mem b)) e; Prod.ext this.1 (c.num.n this.2)
/-- From the test: one founding (OneX) of EVERY key -/
theorem Fam.Ok.oneD (c : Cx o P D) (H : F.Ok Sg D lv vs Z M) (i : ∀ t, IsD ι (F.N t)) (r : ∀ p ∈ L, KRun o ι cf R true D au k0 p) {kk hs b0} (s : hs.map (starC o) ⊆ D)
    (t : ∀ p ∈ L, dtd o kk hs b0 p.2 = true) : OneX o P L x Z := by
  refine H.oneX c i r fun p m p' m' b b' l l' => ?_
  · have a := all_eq_true.1 (t p m) _ l; have a' := all_eq_true.1 (t p' m') _ l'
    by_cases z : x = zero o <;> simp only [z, ite_true, ite_false, any_eq_true, Bool.and_eq_true, beq_iff_eq] at a a'
    · exact a.trans a'.symm
    · obtain ⟨u, mu, e, rfl⟩ := a; obtain ⟨v, mv, e', rfl⟩ := a'; rw [c.star s mu mv (e.symm.trans e')]
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Fam.Ok.oneD
