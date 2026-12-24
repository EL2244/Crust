import PrunedLedger.StepCompleteness
import PrunedLedger.StepForgeries
import PrunedLedger.HonestLocality
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {dc : Nat} {d : DChain} {D : List Call}
theorem DChain.backed (C : Clean H D) (k : d.Ok T H S G dc) (c : d.calls T H dc ⊆ D) {x} (m : x ∈ forms d.ch)
    (n : x.2.eff.n ≠ 0) : N7 T x.1 x.2 ∧ ∃ s ∈ d.st, s.h = x.1 ∧ ∃ e, Backed T H S G (T.row x.1) D s.ds x.2.eff e := by
  rcases k.2.2.2 x m with ⟨κ, -, -, e⟩ | ⟨p, memo, s, ms, e, my⟩
  · exact absurd (by rw [e]; rfl) n
  · exact ⟨p.2.2.2, s, ms, e, e ▸ s.backed C (k.2.2.1 s ms) (d.sc c ms) my (e ▸ memo)⟩
theorem DChain.honest (hT : T.Ok) (C : Clean H (d.calls T H dc)) {runs os} (h : d.Honest T H S G dc runs os)
    (fs) : ∃ ev, M.Honest T H S G (d.wit T H) ev runs os ∧ (∀ lost (o : OwnNamed), ∀ x ∈ forms (d.wit T H), x.2.eff.n ≠ 0 →
      d.Fine T H S G dc runs lost o.2.1 x.1 → M.Fine T H S G ev runs lost o x) ∧ honCalls T H (d.wit T H) ev runs os fs ⊆
      d.all T H dc ++ runs.flatMap (·.calls T H) ++ os.flatMap (·.calls H fs) := by
  have : ∀ x : Nat × WForm, ∃ e, x ∈ forms (d.wit T H) → x.2.eff.n ≠ 0 → T.rowOf x.2.eff = T.row x.1 ∧
      ∃ s ∈ d.st, s.h = x.1 ∧ Backed T H S G (T.row x.1) (d.calls T H dc) s.ds x.2.eff e := fun x => by
    by_cases q : x ∈ forms (d.wit T H) ∧ x.2.eff.n ≠ 0
    · obtain ⟨n, s, a, b, e, c⟩ := d.backed C h.1 (fun _ a => a) (d.wit_pub ▸ mem_pub q.1) q.2
      exact ⟨e, fun _ _ => ⟨(hT.n7 n.1).2, s, a, b, c⟩⟩
    · exact ⟨default, fun a b => absurd ⟨a, b⟩ q⟩
  choose ev g using this
  refine ⟨ev, ⟨d.wd hT C h.1 fun _ a => a, fun x m n => ?_, h.2⟩, fun lost o x m n ⟨sf, u⟩ => ?_, ?_⟩
  · obtain ⟨e, s, -, -, b⟩ := g x m n; rw [Files, Table.parOf, e]; exact b.1
  · obtain ⟨e, s, ms, q, -, b1, b2⟩ := g x m n
    have u := u s ms q
    refine ⟨sf, ?_⟩
    rw [NoForg, e]
    rintro _ a nl j i l ⟨hi, z, mz, rfl, -, -, -, v⟩
    have u := u z ((b2 i hi).1 (List.mem_of_getElem? mz)) a nl
    by_cases f : (T.row x.1).file = .Eo <;> simp only [File.reads, f, if_true, if_false] at u v ⊢
    · obtain ⟨t, mt, v⟩ := v; exact u _ _ _ ((b2 i hi).2 f) l t mt v
    · refine u _ (b1 (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_right _ ?_⟩))) v
      rw [if_neg f]; exact .head _
  · refine List.append_subset.2 ⟨List.subset_append_of_subset_left _ (List.append_subset.2 ⟨List.subset_append_of_subset_left _
      (List.append_subset.2 ⟨List.subset_append_right .., List.subset_append_of_subset_left _ (flat_sub' fun x m => ?_)⟩),
      List.subset_append_right ..⟩), List.subset_append_right ..⟩
    rw [List.mem_filter, decide_eq_true_eq] at m
    obtain ⟨e, s, -, -, b⟩ := g x m.1 m.2; rw [evCalls, e]; exact b.2.1
theorem DChain.n_ne (k : d.Ok T H S G dc) {x w} (m : x ∈ forms d.ch) (s : w ∈ x.2.shows) : x.2.eff.n ≠ 0 := by
  rcases k.2.2.2 x m with ⟨κ, -, -, e⟩ | ⟨p, -⟩
  · rw [e] at s; cases s
  · exact Nat.one_le_iff_ne_zero.1 p.1.1
end PrunedLedger.M
