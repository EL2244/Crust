import SparseSearchToDecision.Covers.Closed

/-!
# Partial assignments and their covers (Definition 5.3)

A predictor reads a target tuple `a` and samples `z i`. A partial assignment on `S` consists of `a` and of the samples
`z i` with `i ∈ S`. It is represented by `a` and the whole of `z`, whose other samples are ignored.

Samples that all lie in covers form a closed family over the positions of the rest. So by Lemma 4.3, random samples are
unlikely to complete covers.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {ι : Type} {n k t L : ℕ} {S U I : Finset ι} {a : Tuple n k} {z z' : ι → Sample n k}

/-- The tuples that a predictor reads. The target has the index `none`. -/
def withTarget (a : Tuple n k) (z : ι → Sample n k) (i : Option ι) : Tuple n k := i.elim a fun i => (z i).1

@[simp] theorem withTarget_none : withTarget a z none = a := rfl

@[simp] theorem withTarget_some (i : ι) : withTarget a z (some i) = (z i).1 := rfl

/-- The partial assignment on `S` contains no cover. The paper writes `τ_S` for the indicator of this. -/
def CoverFree (t : ℕ) (S : Finset ι) (a : Tuple n k) (z : ι → Sample n k) : Prop :=
  ∀ Γ ⊆ insertNone S, ¬IsCover t (withTarget a z) Γ

/-- Every sample in `I` belongs to a cover within the partial assignment on `S`. -/
def Covered (t : ℕ) (S I : Finset ι) (a : Tuple n k) (z : ι → Sample n k) : Prop :=
  ∀ i ∈ I, ∃ Γ ⊆ insertNone S, some i ∈ Γ ∧ IsCover t (withTarget a z) Γ

theorem CoverFree.mono (h : CoverFree t S a z) (sub : U ⊆ S) : CoverFree t U a z :=
  fun Γ within => h Γ (within.trans (insertNone.monotone sub))

theorem coverFree_congr (same : ∀ i ∈ S, (z i).1 = (z' i).1) : CoverFree t S a z ↔ CoverFree t S a z' := by
  have tuples : ∀ i ∈ insertNone S, withTarget a z i = withTarget a z' i := forall_mem_insertNone.2 ⟨rfl, same⟩
  exact forall₂_congr fun Γ within => not_congr (isCover_congr fun i hi => tuples i (within hi))

theorem GirthAbove.coverFree (h : GirthAbove t (L + 1) (withTarget a z)) (small : #S ≤ L) : CoverFree t S a z := by
  intro Γ within cover
  have long := h Γ cover
  have short := (card_le_card within).trans_eq (card_insertNone S)
  omega

/-- Covered samples are closed over the positions of the rest: mark every entry that is marked in one of the covers. -/
theorem Covered.closedOver [DecidableEq ι] (h : Covered t S I a (I.piecewise z' z)) :
    ClosedOver t (positions (withTarget a z) (insertNone (S \ I))) (fun i => (z' i).1) I := by
  classical
  refine ⟨fun i => {e | ∃ Γ ⊆ insertNone S, ∃ marked, some i ∈ Γ ∧ e ∈ marked (some i) ∧
    ∀ v, Even (timesMarked (withTarget a (I.piecewise z' z)) Γ marked v)}, fun i hi => ?_, fun v outside => ?_⟩
  · obtain ⟨Γ, within, mem, -, marked, many, even⟩ := h i hi
    exact (many _ mem).trans (card_le_card fun e he => mem_filter.2 ⟨mem_univ e, Γ, within, marked, mem, he, even⟩)
  refine timesMarked_ne_one_iff.2 fun i hi e he holds => ?_
  obtain ⟨Γ, within, marked, mem, is_marked, even⟩ := (mem_filter.1 he).2
  -- The mark has a partner in its cover. The partner is in `I`, because `v` does not occur in the rest.
  have not_once : timesMarked (withTarget a (I.piecewise z' z)) Γ marked v ≠ 1 :=
    fun once => Nat.not_even_one (once ▸ even v)
  obtain ⟨_ | i', mem', e', is_marked', holds', other⟩ :=
    timesMarked_ne_one_iff.1 not_once _ mem e is_marked (by simpa [hi] using holds)
  · exact (outside (mem_positions.2 ⟨none, none_mem_insertNone, e', holds'⟩)).elim
  by_cases hi' : i' ∈ I
  · exact ⟨i', hi', e', mem_filter.2 ⟨mem_univ e', Γ, within, marked, mem', is_marked', even⟩,
      by simpa [hi'] using holds', by simpa using other⟩
  · have rest : i' ∈ S \ I := mem_sdiff.2 ⟨some_mem_insertNone.1 (within mem'), hi'⟩
    exact (outside (mem_positions.2 ⟨some i', some_mem_insertNone.2 rest, e', by simpa [hi'] using holds'⟩)).elim

/-- Whatever the rest of a small partial assignment is, the samples in `I` are all covered with probability at most
`q ^ #I`. -/
theorem ex_covered_mul_le [Fintype ι] [DecidableEq ι] [NeZero n] {model : Positions} {μ : Law (Sample n k)}
    (tuples : μ.map Prod.fst = model.tuple n k) (large : 2 * k ^ 2 ≤ n) (L_pos : 0 < L) (small : #S ≤ L) (sub : I ⊆ S)
    {g : (ι → Sample n k) → ℝ} (nonneg : ∀ z, 0 ≤ g z) (rest : DependsOn g ↑(S \ I)) :
    ((μ.iid ι).ex fun z => ind (Covered t S I a z) * g z) ≤ closedBound k t n (2 * k * L) ^ #I * (μ.iid ι).ex g := by
  rw [ex_resample μ I, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun z => ?_
  have unchanged (fresh : ι → Sample n k) : g (I.piecewise fresh z) = g z :=
    rest fun i hi => piecewise_eq_of_notMem _ _ _ (mem_sdiff.1 hi).2
  simp only [unchanged, Law.ex_mul_const, ex_ind]
  refine mul_le_mul_of_nonneg_right ?_ (nonneg z)
  let V := positions (withTarget a z) (insertNone (S \ I))
  have few : #V + k * #I ≤ 2 * k * L :=
    calc _ ≤ k * #(insertNone (S \ I)) + k * #I := Nat.add_le_add_right (card_positions_le _ _) _
      _ = k * (#S + 1) := by rw [card_insertNone, ← card_sdiff_add_card_eq_card sub]; ring
      _ ≤ k * (2 * L) := Nat.mul_le_mul_left k (by omega)
      _ = 2 * k * L := by ring
  calc _ ≤ (μ.iid ι).pr fun fresh => ClosedOver t V (fun i => (fresh i).1) I :=
        Law.pr_mono _ fun _ => Covered.closedOver
    _ = ((model.tuple n k).iid ι).pr fun A => ClosedOver t V A I := by
        simp only [← tuples, Law.iid, Law.pi_map, Law.pr_map]
    _ ≤ _ := pr_closedOver_le model large t few

end SparseSearchToDecision
