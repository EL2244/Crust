import Superquadratic.Contradiction.Reports
import Superquadratic.Contradiction.ZeroSum
/-!
# The contradiction (Sections 13.2 and 13.3)

Suppose that we have the set of good outcomes that Lemma 12.1 provides. The first false line fixes one entry. We choose
six more so that the seven sum to zero, which closes the states into a loop around the cylinder. Under the assignment
spliced from this loop, the first false line is both true and false.
-/
noncomputable section
namespace Superquadratic
open Finset
variable [Parameters] {π : Refutation}

/-- The tables and seeds are regular, and the conclusions of Lemmas 11.4 and 11.5 hold. -/
structure Good (π : Refutation) (W : World) (ι : Indices) : Prop where
  regular : W.Regular
  few : (nonlocalLines π W ι.toFinset).card ≤ q
  staysFirst : StaysFirst π W ι

theorem entry_eq_tableAt (T : Tables) (z : Zone) (j : Index) :
    entry T z j = if z.val % 2 = 0 then T (tableAt z) j else 0 :=
  ite_congr rfl (fun even => congrArg (T · j) (Fin.ext (by simp only [tableAt]; omega))) fun _ => rfl

/-- **Section 13.2.** If the entry that the falsifying pair reads and the six free entries of v* sum to zero, then this
pair extends to a loop of states. -/
theorem Pool.exists_loop (𝓑 : Pool π) (f : FalseLine π) (v : Fin 7 → Word) (ω₀ : 𝓑.Member)
    (pair : ∀ ω, (𝓑.world ω).IsPair 𝓑.reference f.left f.right)
    (sum : ∀ ω, f.entry (𝓑.world ω).renumbered = ∑ t ∈ univ.erase (tableAt f.left.zone), v t)
    (matched : ∀ ω, ∀ t ∈ 𝓑.matched ω, (𝓑.world ω).renumbered t (𝓑.new ω t) = v t) :
    ∃ o : 𝓑.Loop, ∀ ω, o.state ω f.left.zone = f.left ∧ o.state ω (f.left.zone + 1) = f.right := by
  let t₀ := tableAt f.left.zone
  let entries := Function.update v t₀ (∑ t ∈ univ.erase t₀, v t)
  let e (z : Zone) : Word := if z.val % 2 = 0 then entries (tableAt z) else 0
  have zero : ∑ z, e z = 0 :=
    calc ∑ z, e z = ∑ t, entries t := by
          rw [← sum_filter, ← sum_image (f := entries) (g := tableAt) (by decide)]
          exact sum_congr (by decide) fun _ _ => rfl
      _ = ∑ t ∈ univ.erase t₀, v t + ∑ t ∈ univ.erase t₀, v t := by
          rw [← add_sum_erase _ _ (mem_univ t₀)]
          exact congrArg₂ _ (Function.update_self ..) (sum_congr rfl fun t h => Function.update_of_ne (ne_of_mem_erase h) ..)
      _ = 0 := ZModModule.add_self _
  obtain ⟨P, start, step⟩ := exists_closed_walk zero f.left.zone f.left.sum
  let index (ω : 𝓑.Member) (z : Zone) : Index :=
    if z = f.left.zone then f.left.index
    else if z = f.left.zone + 1 ∨ z.val % 2 ≠ 0 then f.right.index else 𝓑.new ω (tableAt z)
  have reads (ω z) (h : z ≠ f.left.zone → tableAt z ∈ 𝓑.matched ω) : entry (𝓑.world ω).renumbered z (index ω z) = e z := by
    rw [entry_eq_tableAt]
    refine ite_congr rfl (fun even => ?_) fun _ => rfl
    have fixed : tableAt z = t₀ ↔ z = f.left.zone ∨ z = f.left.zone + 1 := tableAt_eq_iff even
    by_cases ht : tableAt z = t₀
    · have : index ω z = if f.left.zone.val % 2 = 0 then f.left.index else f.right.index := by
        have := fixed.1 ht
        simp only [index, Fin.ext_iff] at this ⊢
        split_ifs <;> first | rfl | omega
      rw [ht, this]
      exact (sum ω).trans (Function.update_self t₀ _ v).symm
    · obtain ⟨ne, ne'⟩ := not_or.1 (mt fixed.2 ht)
      rw [show index ω z = 𝓑.new ω (tableAt z) by simp [index, ne, ne', even]]
      exact (matched ω _ (h ne)).trans (Function.update_of_ne ht _ v).symm
  refine ⟨⟨index, P, fun z => ?_, fun ω z h => by rw [step, reads ω z fun _ => h]⟩, fun ω => ⟨?_, ?_⟩⟩
  · simp only [index]
    split_ifs with left right
    · exact .inl ⟨_, (pair ω₀).left_mem, fun _ => rfl⟩
    · exact .inl ⟨_, (pair ω₀).right_mem, fun _ => rfl⟩
    · exact .inr ⟨not_not.1 (not_or.1 right).2, fun _ => rfl⟩
  · exact State.ext rfl (ite_eq_left rfl) start
  · refine State.ext (pair ω).compatible.zone_eq.symm
      ((ite_eq_right (Fin.ne_of_val_ne (by omega))).trans (ite_eq_left (.inl rfl))) ?_
    show P _ = _
    rw [step, start, ← reads ω _ fun ne => (ne rfl).elim, (pair ω).compatible.sum_eq]
    simp only [index, ite_true]

variable {σ : Seeds} {ref : References} {B : Set (Outcome Index Word)}

private theorem indices_subset (i : Fin 7 → Index) (J : Finset (Fin 7)) :
    univ.image ref ∪ J.image i ⊆ Indices.toFinset (ref, i) :=
  union_subset_union (Subset.refl _) (image_subset_image (subset_univ _))

/-- In a good outcome, a report is complete. -/
theorem Good.mem_reportedLines {ω : Outcome Index Word} (good : Good π (worldOf σ ω.1) (ref, ω.2)) {J : Finset (Fin 7)}
    {L : Fin π.length} : L ∈ reportedLines π σ ref J ω ↔ L = (firstFalse π (worldOf σ ω.1) ref).number ∨
      ¬(worldOf σ ω.1).Local (univ.image ref ∪ J.image ω.2) (π.line L) := by
  have few : (nonlocalLines π (worldOf σ ω.1) (univ.image ref ∪ J.image ω.2)).card ≤ q := by
    refine (card_le_card fun L => ?_).trans good.few
    simp only [nonlocalLines, mem_filter, mem_univ, true_and]
    exact mt (·.of_subset (indices_subset _ _))
  simp only [reportedLines, ite_eq_left few, mem_insert]
  simp only [nonlocalLines, mem_filter, mem_univ, true_and]

/-- **The end of the proof.** No set of good outcomes selects most vectors of entries and determines all the reports. -/
theorem false_of_reports_determined (good : ∀ ω ∈ B, Good π (worldOf σ ω.1) (ref, ω.2)) (most : SelectsMost B)
    (first : (firstReport π σ ref).DeterminedOn B)
    (reports : ∀ J C : Finset (Fin 7), J.card ≤ 2 → C.card ≤ 1 → (report π σ ref J C).DeterminedOn B) : False := by
  -- All the outcomes have the same first false line, the same falsifying pair, and the same entry X in that pair.
  obtain ⟨_, -, selected⟩ := Law.exists_not_of_pr_lt_one _ (lt_of_le_of_lt most (by norm_num))
  obtain ⟨ω₀, mem₀, -⟩ := not_not.1 selected
  obtain ⟨f, X, same⟩ : ∃ f X, ∀ ω : B, firstFalse π (worldOf σ ω.1.1) ref = f ∧
      (firstFalse π (worldOf σ ω.1.1) ref).entry ω.1.1 = X :=
    ⟨_, _, fun ω => Prod.mk.inj (first ω ω.2 ω₀ mem₀ fun _ h => (notMem_empty _ h).elim)⟩
  have isFirst (ω : B) : f.IsFirst (worldOf σ ω.1.1) (univ.image ref) := (same ω).1 ▸ isFirst_firstFalse ..
  -- Choose v* so that its six free entries sum to X, and compare the outcomes with it.
  obtain ⟨v, sum, five⟩ := exists_vector_with_sum most (tableAt f.left.zone) X
  let 𝓑 : Pool π :=
    { Member := B, world := fun ω => worldOf σ ω.1.1, new := fun ω => ω.1.2, first := f.number
      matched := fun ω => univ.filter fun t => selectedEntries ω.1 t = v t
      reference := univ.image ref, reference_nonempty := references_nonempty ref }
  have matched (ω : B) (t) : t ∈ 𝓑.matched ω ↔ selectedEntries ω.1 t = v t := mem_filter.trans (and_iff_right (mem_univ _))
  have lists (ω : B) (J L) : 𝓑.Lists ω J L ↔ L ∈ reportedLines π σ ref J ω := by
    rw [(good ω ω.2).mem_reportedLines, (same ω).1]; rfl
  have consistent : 𝓑.Consistent := by
    refine ⟨fun J card => ?_, fun {J C ω ω' L} two one sub sub' listed => ?_⟩
    · obtain ⟨_, ⟨ω, mem, rfl⟩, agree⟩ := five J card
      exact ⟨⟨ω, mem⟩, fun t ht => (matched _ t).2 (agree t ht)⟩
    obtain ⟨lines, profiles⟩ := Prod.mk.inj <| reports J C two one _ ω.2 _ ω'.2 fun t ht =>
      ((matched ω t).1 (sub ht)).trans ((matched ω' t).1 (sub' ht)).symm
    rw [← lines, tabulate_eq_iff] at profiles
    refine ⟨(lists ω' J L).2 (lines ▸ (lists ω J L).1 listed), fun α mem => ?_⟩
    obtain ⟨reference, new⟩ := Prod.mk.inj (profiles α (mem_biUnion.2 ⟨L, (lists ω J L).1 listed, mem⟩))
    exact ⟨tabulate_eq_iff.1 reference, tabulate_eq_iff.1 new⟩
  obtain ⟨o, states⟩ := 𝓑.exists_loop f v ⟨ω₀, mem₀⟩ (fun ω => (isFirst ω).isPair)
    (fun ω => by rw [sum, ← (same ω).2, (same ω).1]; exact congrArg f.entry (renumbered_worldOf σ _))
    fun ω t ht => (congrFun₂ (renumbered_worldOf σ _) _ _).trans ((matched ω t).1 ht)
  -- The spliced assignment satisfies the first false line, and falsifies it.
  have stays (ω : B) := (good ω ω.2).staysFirst
  have satisfied : (π.line f.number).eval o.ξ = true := by
    refine o.ξ_satisfies consistent (fun initial => ?_) (fun ω c => ?_) _ le_rfl (consistent.listed_iff.2 (.inl rfl))
    · have h := isFirst ⟨ω₀, mem₀⟩
      exact (good ω₀ mem₀).regular.not_isFalse initial ⟨h.isLocal, _, _, h.isPair, h.covers, h.falsified⟩
    · rw [Pool.indices, image_singleton, union_comm, ← insert_eq]
      exact fun L lt => (stays ω).earlier c L ((same ω).1.symm ▸ lt)
  have falsified : (π.line f.number).eval o.ξ = false := by
    refine o.ξ_falsifies consistent (z := f.left.zone) (fun ω J _ _ => ?_) (fun ω c => ?_) fun ω => ?_
    · exact ((same ω).1 ▸ (stays ω).isLocal).of_subset (indices_subset _ _)
    · exact ((same ω).1 ▸ (stays ω).covers).of_subset (indices_subset _ _)
    · rw [Pool.Loop.pairAt, (states ω).1, (states ω).2]
      exact (isFirst ω).falsified
  exact Bool.noConfusion (satisfied.symm.trans falsified)

end Superquadratic
