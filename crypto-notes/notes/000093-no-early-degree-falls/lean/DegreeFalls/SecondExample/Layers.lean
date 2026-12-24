import DegreeFalls.Regularity.Extension
import DegreeFalls.SecondExample.Reg

/-!
# Layers of marked monomials

The monomials with exactly `i` marked variables `x` and at most `t` marked variables `y` form a direct sum of copies of
`Λ_{0,t}`, one for each choice of the `i` variables. The same holds with `x` and `y` exchanged. By (Extension), such a
layer can be added to a ring on which the forms are regular. Lemma 10.2 and Lemma 11.1(b) both work in this way.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ

variable {F α γ ι : Type} {u μ U : Finset (α ⊕ γ)}

private theorem eq_of_degree_bidegree_le (h : μ ⊆ u) (le : degree bidegree u ≤ degree bidegree μ) : μ = u := by
  simp only [degree_bidegree, Prod.mk_le_mk] at le
  have := card_toLeft_add_card_toRight (u := u)
  have := card_toLeft_add_card_toRight (u := μ)
  exact eq_of_subset_of_card_le h (by omega)

theorem exists_between_bidegree {c : ℕ × ℕ} (h : μ ⊆ u) (above : degree bidegree μ ≤ c)
    (below : c ≤ degree bidegree u) : ∃ s, μ ⊆ s ∧ s ⊆ u ∧ degree bidegree s = c := by
  rw [degree_bidegree] at above below
  obtain ⟨X, hX⟩ := exists_subsuperset_card_eq (toLeft_subset_toLeft h) above.1 below.1
  obtain ⟨Y, hY⟩ := exists_subsuperset_card_eq (toRight_subset_toRight h) above.2 below.2
  exact ⟨X.disjSum Y, by simp [subset_disjSum, disjSum_subset, hX, hY]⟩

variable [DecidableEq α] [DecidableEq γ]

/-- The bidegree of the monomial `u` in the variables outside `U`. -/
def marks (U u : Finset (α ⊕ γ)) : ℕ × ℕ := degree bidegree (u \ U)

theorem mem_fewMarks {free : Finset (α ⊕ γ)} {s t : ℕ} : u ∈ fewMarks free U s t ↔ u ⊆ free ∧ marks U u ≤ (s, t) := by
  rw [marks, degree_bidegree]
  rfl

theorem marks_mono (h : μ ⊆ u) : marks U μ ≤ marks U u := degree_mono _ (sdiff_subset_sdiff h Subset.rfl)

theorem marks_le_degree : marks U u ≤ degree bidegree u := degree_mono _ sdiff_subset

theorem marks_of_disjoint (h : Disjoint μ U) : marks U μ = degree bidegree μ := by
  rw [marks, sdiff_eq_self_of_disjoint h]

theorem marks_union (h : Disjoint u μ) : marks U (u ∪ μ) = marks U u + marks U μ := by
  rw [marks, union_sdiff_distrib]
  exact degree_union _ (h.mono sdiff_subset sdiff_subset)

theorem marks_union_le : marks U (u ∪ μ) ≤ marks U u + marks U μ := by
  rw [marks, union_sdiff_distrib]
  exact degree_union_le ..

/-- Adding one layer. It consists of the multiples of the marked monomial `ρ` whose marked bidegree lies between `c` and
`c + m`, and it is the part of `Δ` that is not in `rest`. -/
theorem Regular.of_layer [CommRing F] [CharP F 2] {f : ι → Λ F (α ⊕ γ)} {δ : ι → ℕ × ℕ} {T : Set (ℕ × ℕ)} {S : Finset ι}
    {Δ rest : Set (Finset (α ⊕ γ))} {free : Finset (α ⊕ γ)} (h : Graded bidegree δ ⊥ f) (hΔ : IsLowerSet Δ)
    (ρ : Finset (α ⊕ γ)) (c m : ℕ × ℕ) (thin : (c.1 = 0 ∨ m.1 = 0) ∧ (c.2 = 0 ∨ m.2 = 0)) (marked : Disjoint ρ U)
    (small : degree bidegree ρ ≤ c) (layer : ∀ u, ρ ⊆ u → c ≤ marks U u → (u ∈ Δ ↔ u ⊆ free ∧ marks U u ≤ c + m))
    (hrest : ∀ u, u ∈ rest ↔ u ∈ Δ ∧ ¬ (ρ ⊆ u ∧ c ≤ marks U u))
    (submodule : Regular bidegree δ (shift T c) (outside F (fewMarks free U m.1 m.2)) f S)
    (quotient : Regular bidegree δ T (outside F rest) f S) : Regular bidegree δ T (outside F Δ) f S := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Finset (α ⊕ γ)),
      ∀ μ, μ ∈ A ↔ μ ⊆ free ∧ ρ ⊆ μ ∧ Disjoint μ U ∧ degree bidegree μ = c :=
    ⟨free.powerset.filter fun μ => ρ ⊆ μ ∧ Disjoint μ U ∧ degree bidegree μ = c,
      fun _ => by rw [mem_filter, mem_powerset]⟩
  have marks_eq {μ} (hμ : μ ∈ A) : marks U μ = c := (marks_of_disjoint ((hA μ).1 hμ).2.2.1).trans ((hA μ).1 hμ).2.2.2
  have above {μ u} (hμ : μ ∈ A) (sub : μ ⊆ u) : ρ ⊆ u ∧ c ≤ marks U u :=
    ⟨((hA μ).1 hμ).2.1.trans sub, marks_eq hμ ▸ marks_mono sub⟩
  have multiple {μ} (hμ : μ ∈ A) (u) := layer (u ∪ μ) (above hμ subset_union_right).1 (above hμ subset_union_right).2
  refine .of_monomials h hΔ A (fun μ hμ => ((hA μ).1 hμ).2.2.2) (fun μ hμ μ' hμ' mem => ?_) (fun μ hμ u => ?_)
    (fun u => (hrest u).trans (and_congr_right fun mem => ?_)) submodule quotient
  · have h₁ := ((multiple hμ' μ).1 mem).2
    have h₂ : marks U (μ ∪ μ') ≤ c + c := marks_union_le.trans_eq (by rw [marks_eq hμ, marks_eq hμ'])
    have le : marks U (μ ∪ μ') ≤ c := by
      simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at h₁ h₂ ⊢
      omega
    rw [hA] at hμ hμ'
    rw [marks_of_disjoint (disjoint_union_left.2 ⟨hμ.2.2.1, hμ'.2.2.1⟩)] at le
    exact (eq_of_degree_bidegree_le subset_union_left (le.trans hμ.2.2.2.ge)).trans
      (eq_of_degree_bidegree_le subset_union_right (le.trans hμ'.2.2.2.ge)).symm
  · obtain ⟨sub, -, marked, -⟩ := (hA μ).1 hμ
    rw [multiple hμ, mem_fewMarks, union_subset_iff, and_iff_left sub]
    by_cases disjoint : Disjoint u μ
    · rw [and_iff_right disjoint, marks_union disjoint, marks_eq hμ, add_comm, add_le_add_iff_left]
    · refine iff_of_false (fun few => ?_) fun both => disjoint both.1
      obtain ⟨v, hu, hv⟩ := not_disjoint_iff.1 disjoint
      have h₁ := (marks_mono (singleton_subset_iff.2 hu)).trans few.2
      have h₂ := (marks_mono (singleton_subset_iff.2 hv)).trans (marks_eq hμ).le
      rw [marks_of_disjoint (marked.mono_left (singleton_subset_iff.2 hv)), degree, sum_singleton] at h₁ h₂
      cases v <;> simp only [bidegree, Sum.elim_inl, Sum.elim_inr, Prod.le_def] at h₁ h₂ <;> omega
  · refine ⟨fun none μ hμ sub => none (above hμ sub), fun none ⟨sub, le⟩ => ?_⟩
    obtain ⟨μ, hρ, hμ, deg⟩ := exists_between_bidegree (subset_sdiff.2 ⟨sub, marked⟩) small le
    rw [subset_sdiff] at hμ
    exact none μ ((hA μ).2 ⟨hμ.1.trans ((layer u sub le).1 mem).1, hρ, hμ.2, deg⟩) hμ.1

end
end DegreeFalls
