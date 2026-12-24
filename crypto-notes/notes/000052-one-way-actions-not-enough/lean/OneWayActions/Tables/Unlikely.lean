import OneWayActions.Tables.Basic

/-!
# Events in the infinite table

Circuits and protocols are chosen after the oracle, so the oracle has to avoid infinitely many bad events. Each of them is
witnessed by finitely many entries, and for such events no measure theory is needed.
-/

noncomputable section
namespace OneWayActions
open Classical

variable {I : Type} [Entries I]

/-- Whenever `E` holds of a proper table, finitely many of its entries are the reason. -/
def FinitelyWitnessed (E : Table I → Prop) : Prop :=
  ∀ F : Table I, F.Proper → E F → ∃ K : Finset I, ∀ F' : Table I, F'.Proper → (∀ i ∈ K, F' i = F i) → E F'

/-- The probability that a random table is proper and `bad` is at most `p`. More precisely, `bad` implies a finitely
witnessed event, which has that probability once finitely many entries `V` have been drawn, whatever the others are. -/
def Unlikely (bad : Table I → Prop) (p : ℝ) : Prop :=
  ∃ (E : Table I → Prop) (V : Finset I), (∀ F : Table I, F.Proper → bad F → E F) ∧ FinitelyWitnessed E ∧ 0 ≤ p ∧
    ∀ F₀ : Table I, F₀.Proper → ((redraw V F₀).pr fun F => F.Proper ∧ E F) ≤ p

theorem Unlikely.mono {bad bad' : Table I → Prop} {p p' : ℝ} (h : Unlikely bad p)
    (imp : ∀ F : Table I, F.Proper → bad' F → bad F) (le : p ≤ p') : Unlikely bad' p' := by
  obtain ⟨E, V, sub, finite, nonneg, rare⟩ := h
  exact ⟨E, V, fun F hF h => sub F hF (imp F hF h), finite, nonneg.trans le, fun F hF => (rare F hF).trans le⟩

theorem unlikely_false : Unlikely (fun _ : Table I => False) 0 :=
  ⟨_, ∅, fun _ _ => id, fun _ _ => False.elim, le_rfl, fun _ _ => by simp⟩

/-- A bound for the entries `V` holds for any larger set of entries. -/
theorem pr_redraw_le_of_subset {E : Table I → Prop} {V U : Finset I} {p : ℝ} (nonneg : 0 ≤ p) (sub : V ⊆ U)
    (rare : ∀ F₀ : Table I, F₀.Proper → ((redraw V F₀).pr fun F => F.Proper ∧ E F) ≤ p) (F₀ : Table I) :
    ((redraw U F₀).pr fun F => F.Proper ∧ E F) ≤ p := by
  rw [← Finset.union_eq_left.2 sub, ← redraw_bind_redraw, Law.pr_bind]
  refine Law.ex_le_const _ fun F₁ => ?_
  by_cases h : ∃ F ∈ (redraw V F₁).support, F.Proper
  · obtain ⟨F, mem, proper⟩ := h
    exact redraw_congr (mem_support_redraw.1 mem).2 ▸ rare F proper
  · exact (Law.pr_eq_zero_iff.2 fun F mem hF => h ⟨F, mem, hF.1⟩).trans_le nonneg

/-- The union bound. -/
theorem Unlikely.sum {ι : Type*} (s : Finset ι) {bad : ι → Table I → Prop} {p : ι → ℝ}
    (h : ∀ i ∈ s, Unlikely (bad i) (p i)) : Unlikely (fun F => ∃ i ∈ s, bad i F) (∑ i ∈ s, p i) := by
  choose! E V sub finite nonneg rare using h
  refine ⟨fun F => ∃ i ∈ s, E i F, s.biUnion V, fun F hF ⟨i, mem, h⟩ => ⟨i, mem, sub i mem F hF h⟩, ?_, ?_, fun F₀ _ => ?_⟩
  · rintro F hF ⟨i, mem, h⟩
    exact (finite i mem F hF h).imp fun K hK F' hF' same => ⟨i, mem, hK F' hF' same⟩
  · exact Finset.sum_nonneg nonneg
  · calc _ ≤ (redraw (s.biUnion V) F₀).pr fun F => ∃ i ∈ s, F.Proper ∧ E i F :=
          Law.pr_mono _ fun F ⟨hF, i, mem, h⟩ => ⟨i, mem, hF, h⟩
      _ ≤ _ := (Law.pr_exists_mem_le _ _ _).trans <| Finset.sum_le_sum fun i mem =>
          pr_redraw_le_of_subset (nonneg i mem) (Finset.subset_biUnion_of_mem V mem) (rare i mem) F₀

theorem Unlikely.exists {ι : Type*} [Finite ι] {bad : ι → Table I → Prop} {p : ℝ} (h : ∀ i, Unlikely (bad i) p) :
    Unlikely (fun F => ∃ i, bad i F) (Nat.card ι * p) := by
  have := Fintype.ofFinite ι
  simpa using Unlikely.sum Finset.univ fun i _ => h i

theorem Unlikely.or {bad bad' : Table I → Prop} {p p' : ℝ} (h : Unlikely bad p) (h' : Unlikely bad' p') :
    Unlikely (fun F => bad F ∨ bad' F) (p + p') := by
  simpa [add_comm] using Unlikely.sum Finset.univ (bad := fun b => cond b bad' bad) (p := fun b => cond b p' p)
    fun | false, _ => h | true, _ => h'

end OneWayActions
