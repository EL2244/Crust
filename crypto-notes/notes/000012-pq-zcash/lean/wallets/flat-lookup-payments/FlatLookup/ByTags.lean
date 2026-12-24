import FlatLookup.ScanClosureSync
/-! Theorem F1(b): a reader that is shown only the matching entries and marks. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FL
open List Safe PS LookupSessions
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (F : FL W) (kd : Nat) (au vr : W)
/-- entry e shows the tag of one of the account's keys -/
def tagged (b : Body W) (e : List W × Nat) : Bool := (range (F.q kd)).any fun i => F.top o e.1 == F.tg o false (F.tk o (F.X.ek (F.X.dk o (F.ik o vr) i))) b.toHd e.2
/-- the listed entries (some e) and marks (none) that match the account's keys, with their bodies -/
def matching (bs : List (Body W)) : List (Body W × Option (List W × Nat)) := bs.flatMap fun b =>
  ((F.ents o P 1 b.toHd).filter (F.tagged o kd vr b)).map (b, some ·) ++
    if !(F.ents o P 1 b.toHd).isEmpty && F.mark o b.toHd == F.tg o true (F.k0 o vr) b.toHd 0 then [(b, none)] else []
/-- a reader that is shown these alone -/
def readOne : Body W × Option (List W × Nat) → List (Got W)
  | (b, some e) => F.reads o P kd (F.ik o vr) (pkJ o P au vr) b e
  | (b, none) => if F.marked o P au vr b then F.own o P kd au vr b else []
variable {o P F kd au vr}
variable (on : ∀ c, P.off c = false) (k0 : kd ≠ 0)
include on k0
/-- THEOREM F1(b): the matching entries and marks give, body by body, what the scan gives. -/
theorem by_tags {l : List (Body W)} {b g} : (∃ x ∈ F.matching o P kd vr l, x.1 = b ∧ g ∈ F.readOne o P kd au vr x) ↔ b ∈ l ∧ g ∈ F.scan o P kd au vr b := by
  rw [mem_scan on]
  refine ⟨?_, fun ⟨mb, u⟩ => ?_⟩
  · rintro ⟨x, mx, rfl, u⟩
    obtain ⟨c, mc, mx⟩ := mem_flatMap.1 mx
    obtain mx | mx := mem_append.1 mx
    · obtain ⟨e, me, rfl⟩ := mem_map.1 mx
      exact ⟨mc, .inl (mem_flatMap.2 ⟨e, by rw [ents_pos k0]; exact (mem_filter.1 me).1, u⟩)⟩
    · cases mem_singleton.1 (mem_ite_nil_right.1 mx).2
      exact ⟨mc, .inr ((mem_ite_nil_right.1 u).imp_left fun z _ => z)⟩
  · obtain u | ⟨z, u⟩ := u
    · obtain ⟨e, me, u⟩ := mem_flatMap.1 u
      obtain ⟨i, mi, v⟩ := mem_filterMap.1 u
      exact ⟨(b, some e), mem_flatMap.2 ⟨b, mb, mem_append_left _ (mem_map_of_mem (mem_filter.2 ⟨by rwa [ents_pos k0] at me,
        any_eq_true.2 ⟨i, mi, beq_iff_eq.2 ((recv_some on v).1 k0)⟩⟩))⟩, rfl, u⟩
    · exact ⟨(b, none), mem_flatMap.2 ⟨b, mb, mem_append_right _ (mem_ite_nil_right.2 ⟨(Bool.and_eq_true_iff.1 (z k0)).1, .head _⟩)⟩, rfl, mem_ite_nil_right.2 ⟨z k0, u⟩⟩
end LedgerRules.ChainCircuits.FL
#print axioms LedgerRules.ChainCircuits.FL.by_tags
