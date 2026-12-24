import FlatLedger.RealWidthPaying
/-! The chain of toyS, at real widths, meets the hypotheses of the proof steps and the constraints of a real input. -/
set_option maxRecDepth 4000
namespace FlatLedger.SpendWidths
open Par Gate Gate.OneCallLayout

/-- The deposit and the spend, with their ports and witnesses. -/
noncomputable def entries : List (En P) := [⟨⟨0, f true⟩, q true, w true⟩, ⟨⟨33280, f false⟩, q false, w false⟩]

/-- The hypotheses of the steps hold on a chain whose second entry has a real input, which opens the note o. -/
theorem steps_instance : Ctx V.len entries (V.all [w true, w false]) V.short ∧
    1 < entries[1].n ∧ entries[1].real 1 ∧ entries[1].w.op 1 = o := by
  obtain ⟨cl, -, -, nc, -⟩ := toyS
  have fm : ∀ {α : Type} {l : List α} {g : α → List P.Cl} {x}, x ∈ l → g x ⊆ l.flatMap g :=
    fun hx _ hc => List.mem_flatMap.mpr ⟨_, hx, hc⟩
  refine ⟨⟨cl.valid, cl.tr, fun e he => ?_, fun e he => ?_, nc, s1, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩,
    one_lt_two.trans_eq (fn false).symm, rfl, op1⟩
  all_goals rcases List.mem_pair.mp he with rfl | rfl
  exacts [(rel0 true).1, (rel0 false).1, tie true, tie false,
    List.subset_append_of_subset_right _ (fm (g := fun z : P.Mined × P.Wit => z.2.calls z.1.f) (x := (_, w true)) (.head _)),
    List.subset_append_of_subset_right _ (fm (g := fun z : P.Mined × P.Wit => z.2.calls z.1.f) (x := (_, w false)) (.tail _ (.head _))),
    fun _ h => by simp only [View.all, View.wide, List.mem_append]; exact .inl (.inl (.inl (.inl (fm (.head _) h)))),
    fun _ h => by simp only [View.all, View.wide, List.mem_append]; exact .inl (.inl (.inl (.inl (fm (.tail _ (.head _)) h)))),
    fun _ h => by simp only [View.short, List.mem_append]; exact .inl (.inl (fm (.head _) h)),
    fun _ h => by simp only [View.short, List.mem_append]; exact .inl (.inl (fm (.tail _ (.head _)) h))]

/-- The constraints of one input have a solution for the real input of the spend. -/
theorem input_rows : ∃ b : InB P, InRows (OneCallLayout.fmt Z) 512 (stm false) (q false) (w false).k 1 o b ∧ b.real = 1 :=
  (in_complete (pub false) (rel0 false).1 (rel0 false).2 1 ((fn false).symm ▸ one_lt_two)).imp fun _ h => ⟨h.1, h.2.2.1⟩
end FlatLedger.SpendWidths
#print axioms FlatLedger.SpendWidths.steps_instance
#print axioms FlatLedger.SpendWidths.input_rows
