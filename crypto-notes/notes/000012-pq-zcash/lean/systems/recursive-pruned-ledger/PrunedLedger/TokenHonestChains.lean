import PrunedLedger.LinkedCompleteness
import PrunedLedger.TokenStepForgeries
import PrunedLedger.LinkedHonestLocality
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {dc : Nat} {d : DChain} {D : List Call}
theorem DChain.honest (hT : T.Ok) (C : Clean H (d.calls T H dc)) {runs os} (h : d.Honest T H S G dc runs os)
    (fs) : ∃ ev, LinkedOwners.Honest T H S G (d.wit T H) ev runs os ∧ (∀ lost (o : OwnNamed), ∀ x ∈ forms (d.wit T H), x.2.eff.n ≠ 0 →
      d.Fine T H S G dc runs lost o.2.1 x.1 → LinkedOwners.Fine T H S G ev runs lost o x) ∧ LinkedOwners.honCalls T H (d.wit T H) ev runs os fs ⊆
      d.all T H dc ++ runs.flatMap (·.calls T H) ++ os.flatMap (·.calls H fs) := by
  have : ∀ x : Nat × WForm, ∃ e, x ∈ forms (d.wit T H) → x.2.eff.n ≠ 0 → LinkedOwners.Files T H S G x.2.eff e ∧
      LinkedOwners.evCalls T H x.2.eff e ⊆ d.calls T H dc ∧ ∀ lost A, d.Fine T H S G dc runs lost A x.1 →
        LinkedOwners.NoForg T H S G runs (lost (T.row x.1)) A x.2.eff e := fun x => by
    by_cases q : x ∈ forms (d.wit T H) ∧ x.2.eff.n ≠ 0
    swap; · exact ⟨⟨default, 0, [], 0⟩, fun a b => absurd ⟨a, b⟩ q⟩
    rcases h.1.2.2.2 _ (d.wit_pub ▸ mem_pub q.1) with ⟨κ, -, -, e⟩ | ⟨p, s, ms, e, my⟩
    · exact absurd (congrArg (·.eff.n) e) q.2
    have b := s.backed C (h.1.2.2.1 s ms) (d.sc (fun _ a => a) ms) my
    have r : T.rowOf x.2.eff = T.row x.1 := (hT.n7 p.2.2.2.1).2
    have br : x.2.eff.br = (T.row x.1).br := p.2.2.2.1
    dsimp only at e; rw [Backed, e] at b
    simp only [LinkedOwners.Files, LinkedOwners.evCalls, LinkedOwners.NoForg, Files, evCalls, NoForg, Table.parOf, r, br]
    by_cases f : (T.row x.1).file = .Eo <;> simp only [File.reads, f, if_true, if_false] at b ⊢
    · obtain ⟨v, -, b1, b2, b3, b4⟩ := b
      refine ⟨⟨default, v⟩, fun _ _ => ⟨b1, b2, ?_⟩⟩
      rintro lost A ⟨-, u⟩ j hj _ a nl ⟨z, mz, rfl, t, mt, w⟩
      have u := u s ms e z (b3 j hj mz) a nl
      rw [if_pos f] at u; exact u _ _ _ b4 t mt w
    · obtain ⟨v, b1, b2, b3⟩ := b
      refine ⟨⟨v, 0, [], 0⟩, fun _ _ => ⟨b1, b2, ?_⟩⟩
      rintro lost A ⟨-, u⟩ _ a nl j i l ⟨hi, z, mz, rfl, -, -, -, w⟩
      have u := u s ms e z (b3 i hi (List.mem_of_getElem? mz)) a nl
      rw [if_neg f] at u w
      refine u _ (b2 (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_right _ ?_⟩))) w
      rw [if_neg f]; exact .head _
  choose ev g using this
  refine ⟨ev, ⟨d.wd hT C h.1 fun _ a => a, fun x m n => (g x m n).1, h.2⟩, fun lost o x m n u => ⟨u.1, (g x m n).2.2 _ _ u⟩, ?_⟩
  · refine List.append_subset.2 ⟨List.subset_append_of_subset_left _ (List.append_subset.2 ⟨List.subset_append_of_subset_left _
      (List.append_subset.2 ⟨List.subset_append_right .., List.subset_append_of_subset_left _ (flat_sub' fun x m => ?_)⟩),
      List.subset_append_right ..⟩), List.subset_append_right ..⟩
    rw [List.mem_filter, decide_eq_true_eq] at m
    exact (g x m.1 m.2).2.1
theorem DChain.n_ne (k : d.Ok T H S G dc) {x w} (m : x ∈ forms d.ch) (s : w ∈ x.2.shows) : x.2.eff.n ≠ 0 := by
  rcases k.2.2.2 x m with ⟨κ, -, -, e⟩ | ⟨p, -⟩
  · rw [e] at s; cases s
  · exact Nat.one_le_iff_ne_zero.1 p.1.1
end PrunedLedger.M
