import ChainedChange.DummySlotDef
import LedgerRules.VirtualSlotDuties
import LedgerRules.QuorumAuthority
/-! The dummy slot on the ledger: a dummy is never a ground. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {ι : Bool}
variable (o ι) in
def dC (q : W) (r : Ro W) : List (Call W) :=
  [(DomainTagNumber.dk, DummySlotRows.dkIn (val o) ι (DummySlotRows.nk (val o) r) q (DummySlotRows.rc (val o) r) (DummySlotRows.b (val o) r)), (DomainTagNumber.da, DummySlotRows.aIn (val o) ι r q)]
variable (o P) in
/-- keys and dates of the virtual actions -/
def WB.dkb (z : WB W) : List (W × U) := ((z.aps o P).filter (·.isV o P)).map fun a => (a.nk o P z.b.x).2
variable (o P) in
def WB.dks (z : WB W) : List W := (z.dkb o P).map (·.1)
/-- the slot is empty or D -/
def Slot.d (N : Sound o P Hs) (hV : P.vt.on = true → P.vt = virtD ι) : Slot o P Hs where
  toSound := N
  aC := dC o ι
  gC q _ r := dC o ι q r
  va h q r := by rw [hV h]; exact ⟨_, by decide, _, .tail _ (.head _), rfl⟩
  vg h q x r := by rw [hV h]; exact ⟨_, by decide, _, .head _, rfl⟩
structure IsD (ι : Bool) (N : Slot o P Hs) : Prop where
  vt : P.vt.on = true → P.vt = virtD ι
  aC : P.vt.on = true → ∀ q r, dC o ι q r ⊆ N.aC q r
theorem isD_d (N : Sound o P Hs) (hV) : IsD ι (Slot.d (ι := ι) N hV) := ⟨hV, fun _ _ _ => Subset.refl _⟩
theorem rootc {F : Fam o P Hs} {Sg D lv vs Z M z z'} (c : Cx o P D) (H : F.Ok Sg D lv vs Z M) (h : F.B Sg D z) (an : Anch o P Hs lv vs z)
    (h' : F.B Sg D z') (an' : Anch o P Hs lv vs z') {r} (q : r ∈ F.sig.roots z) (q' : r ∈ F.sig.roots z') :
    (∃ n ∈ (F.mv z).ins, n ∈ (F.mv z').ins) ∨ (z.b.coin ≠ 0 ∧ z'.b.coin = z.b.coin) ∨ ∃ u ∈ z.dks o (F.at' z.t), u ∈ z'.dks o (F.at' z'.t) :=
  (H.root_cases c h an h' an' q q').imp_right .inl
theorem root_cm {Au Sg D z g} {N : Slot o P Hs} (c : Cx o P D) (h : BOk Au N Sg D z) (m : g ∈ z.roots o P) (t : Tag o D DomainTagNumber.cm g) :
    ∃ a ∈ z.sps o P, a.cm o P = g := (mem_append.1 m).elim mem_map.1 fun m => by
  cases c.tag t ⟨_, (h.us c m).2⟩
end LedgerRules.Safe
