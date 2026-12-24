import FeeChannel.DayDials
/-! The hash calls of the keys that an account holds or has sent to. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (k : Nat) (au vr : W) (bs : List (Rwf W)) (ms : Ms W) (bt : Ft W → Bool)
def keysC : List (Safe.Call W) := (X.found o P Hs au vr bs (ms.map (·.2))).flatMap (keyC o ·.1) ++ (snd o P Hs X vr bs).flatMap fun y => keyC o (X.batK o au vr y.2)
variable {o P Hs X k au vr bs ms bt} {D : List (Safe.Call W)} {Fm : Fam o P Hs} {lv vs} {Z : List (WB W)} {M} {d : Nat} {a : Arch W (Hs.S W)} {ch : List (Blk W)}
variable (X Fm d ms) in
def sendC (ad : Nat) (Lg : List (Pf W)) (p : Quo W) (bl : List (Blk W)) (au vr : W) := lightC X Fm ms d ad Lg p bl au vr ++ keysC o P Hs X au vr (rows bl) ms
theorem sendC_tg (t : ∀ t, (Fm.N t).sc.core.Tg) {ad Lg p bl} : Tg (sendC X ms Fm d ad Lg p bl au vr) :=
  Tg_app.2 ⟨lightC_tg t, Tg_app.2 ⟨Tg_flat fun _ => by unfold keyC; tg, Tg_flat fun _ => by unfold keyC; tg⟩⟩
theorem mintsT_sub {ch : List (Blk W × List (Mt W))} {m} (h : m ∈ mintsT ch) : m.2 ∈ mints ch := by
  induction ch with
  | nil => cases h
  | cons l r ih => rw [mints, reverse_cons, flatMap_append, flatMap_singleton]; exact mem_append.2 ((mem_append.1 h).imp ih fun u => let ⟨_, a, e⟩ := mem_map.1 u; e ▸ a)
end
end LedgerRules.ChainCircuits.FeePay
