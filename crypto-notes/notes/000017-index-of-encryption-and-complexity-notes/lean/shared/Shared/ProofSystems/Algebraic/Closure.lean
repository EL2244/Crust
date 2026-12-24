import Shared.ProofSystems.Expansion
/-!
# The closure of a set of variables in an expanding CNF

A clause with a variable of its own, outside a set `T`, can be satisfied without touching `T` or the other clauses, so it
says nothing about `T`. The closure of `T` collects the small sets of clauses from which none can be removed in this way.
In a boundary expander, the closure of a small set is small.
-/
noncomputable section
namespace ProofSystems.PolynomialCalculus
variable {V : Type} [DecidableEq V] {Φ : CNF V} {r c : ℝ} {S S' : Finset (Clause V)} {T U : Finset V}

/-- Every boundary variable of the clauses `S` lies in `T`. -/
def Enclosed (S : Finset (Clause V)) (T : Finset V) : Prop :=
  ∀ C ∈ S, ∀ v ∈ C.vars, v ∉ T → ∃ C' ∈ S, C' ≠ C ∧ v ∈ C'.vars

/-- `S` consists of at most `r` clauses of `Φ`. -/
structure Few (Φ : CNF V) (r : ℝ) (S : Finset (Clause V)) : Prop where
  mem : ∀ C ∈ S, C ∈ Φ
  card_le : (S.card : ℝ) ≤ r

open Classical in
/-- The union of all sets of at most `r` clauses whose boundary lies in `T`. -/
def closure (Φ : CNF V) (r : ℝ) (T : Finset V) : Finset (Clause V) :=
  Φ.toFinset.filter fun C => ∃ S, Few Φ r S ∧ Enclosed S T ∧ C ∈ S

theorem mem_closure {C : Clause V} : C ∈ closure Φ r T ↔ ∃ S, Few Φ r S ∧ Enclosed S T ∧ C ∈ S := by
  simp only [closure, Finset.mem_filter, List.mem_toFinset]
  exact and_iff_right_of_imp fun ⟨S, hS, _, hC⟩ => hS.mem C hC

theorem subset_closure (hS : Few Φ r S) (hT : Enclosed S T) : S ⊆ closure Φ r T :=
  fun _ hC => mem_closure.2 ⟨S, hS, hT, hC⟩

theorem closure_mono (h : U ⊆ T) : closure Φ r U ⊆ closure Φ r T := fun _ hC =>
  have ⟨_, hS, hU, hC⟩ := mem_closure.1 hC
  subset_closure hS (fun C hC v hv hvT => hU C hC v hv fun hvU => hvT (h hvU)) hC

theorem enclosed_closure : Enclosed (closure Φ r T) T := fun C hC v hv hvT =>
  have ⟨_, hS, hT, hC⟩ := mem_closure.1 hC
  have ⟨C', hC', h⟩ := hT C hC v hv hvT
  ⟨C', subset_closure hS hT hC', h⟩

theorem Enclosed.union (h : Enclosed S T) (h' : Enclosed S' T) : Enclosed (S ∪ S') T := by
  intro C hC v hv hvT
  rcases Finset.mem_union.1 hC with hC | hC
  · obtain ⟨C', hC', h⟩ := h C hC v hv hvT
    exact ⟨C', Finset.mem_union_left _ hC', h⟩
  · obtain ⟨C', hC', h⟩ := h' C hC v hv hvT
    exact ⟨C', Finset.mem_union_right _ hC', h⟩

omit [DecidableEq V] in
theorem Few.subset (h : Few Φ r S) (h' : S' ⊆ S) : Few Φ r S' :=
  ⟨fun C hC => h.mem C (h' hC), (Nat.cast_le.2 (Finset.card_le_card h')).trans h.card_le⟩

theorem Few.union (h : Few Φ (r / 2) S) (h' : Few Φ (r / 2) S') : Few Φ r (S ∪ S') where
  mem C hC := (Finset.mem_union.1 hC).elim (h.mem C) (h'.mem C)
  card_le := by
    have : ((S ∪ S').card : ℝ) ≤ S.card + S'.card := by exact_mod_cast Finset.card_union_le S S'
    linarith [h.card_le, h'.card_le]

theorem Few.of_half (h : Few Φ (r / 2) S) : Few Φ r S := by simpa using h.union h

/-- Expansion bounds a set of clauses by any set that contains its boundary. -/
theorem Enclosed.card_le (hΦ : Φ.BoundaryExpands r c) (hS : Few Φ r S) (hT : Enclosed S T) :
    c * S.card ≤ T.card := by
  obtain ⟨R, sublist, nodup, mem⟩ : ∃ R : CNF V, R.Sublist Φ ∧ R.Nodup ∧ ∀ C, C ∈ R ↔ C ∈ S :=
    ⟨Φ.dedup.filter (· ∈ S), List.filter_sublist.trans (List.dedup_sublist Φ), (List.nodup_dedup Φ).filter _,
      fun C => by simpa using hS.mem C⟩
  have length : R.length = S.card := by
    rw [← List.toFinset_card_of_nodup nodup]
    exact congrArg _ (Finset.ext fun C => List.mem_toFinset.trans (mem C))
  have boundary : R.boundary ⊆ T := by
    intro v hv
    by_contra hvT
    have one := (Finset.mem_filter.1 hv).2
    rw [List.countP_eq_length_filter, List.length_eq_one_iff] at one
    obtain ⟨C, hC⟩ := one
    have only (C' : Clause V) : C' ∈ S ∧ v ∈ C'.vars ↔ C' = C := by
      rw [← List.mem_singleton, ← hC, List.mem_filter, mem, decide_eq_true_iff]
    obtain ⟨C', h₁, hne, h₂⟩ := hT C ((only C).2 rfl).1 v ((only C).2 rfl).2 hvT
    exact hne ((only C').1 ⟨h₁, h₂⟩)
  rw [← length]
  exact (hΦ R sublist (length ▸ hS.card_le)).trans (Nat.cast_le.2 (Finset.card_le_card boundary))

variable (hΦ : Φ.BoundaryExpands r c) (hc : 0 < c)
include hΦ hc

theorem closure_empty : closure Φ r (∅ : Finset V) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
  obtain ⟨S, hS, hT, hC⟩ := mem_closure.1 hC
  have h₁ : c * S.card ≤ 0 := by simpa using hT.card_le hΦ hS
  have h₂ : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨C, hC⟩)
  linarith [mul_pos hc h₂]

/-- The closure of at most `c r / 2` variables has at most `r / 2` clauses. Each of the sets in the union is this small, so
the union of two of them is again one of them, and the largest contains them all. -/
theorem few_closure (hT : 2 * (T.card : ℝ) ≤ c * r) : Few Φ (r / 2) (closure Φ r T) := by
  classical
  have half {S} (hS : Few Φ r S) (h : Enclosed S T) : Few Φ (r / 2) S :=
    ⟨hS.mem, le_of_mul_le_mul_left (by linarith [h.card_le hΦ hS]) hc⟩
  have hr : 0 ≤ r := le_of_mul_le_mul_left (by linarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ _)]) hc
  let sets := Φ.toFinset.powerset.filter fun S => Few Φ r S ∧ Enclosed S T
  have mem_sets {S} : S ∈ sets ↔ Few Φ r S ∧ Enclosed S T := by
    simp only [sets, Finset.mem_filter, Finset.mem_powerset]
    exact and_iff_right_of_imp fun h C hC => List.mem_toFinset.2 (h.1.mem C hC)
  obtain ⟨S₀, h₀, largest⟩ := Finset.exists_max_image sets Finset.card
    ⟨∅, mem_sets.2 ⟨⟨by simp, by simpa using hr⟩, by simp [Enclosed]⟩⟩
  obtain ⟨few₀, enclosed₀⟩ := mem_sets.1 h₀
  refine (half few₀ enclosed₀).subset fun C hC => ?_
  obtain ⟨S, few, enclosed, hC⟩ := mem_closure.1 hC
  have := largest _ (mem_sets.2 ⟨(half few₀ enclosed₀).union (half few enclosed), enclosed₀.union enclosed⟩)
  rw [Finset.eq_of_subset_of_card_le Finset.subset_union_left this]
  exact Finset.mem_union_right _ hC

/-- Variables that already occur in the closure bring no further clauses. -/
theorem closure_subset (hT : 2 * (T.card : ℝ) ≤ c * r) (hU : 2 * (U.card : ℝ) ≤ c * r)
    (h : U ⊆ T ∪ (closure Φ r T).biUnion Clause.vars) : closure Φ r U ⊆ closure Φ r T := by
  refine Finset.subset_union_left.trans (subset_closure ((few_closure hΦ hc hU).union (few_closure hΦ hc hT)) ?_)
  intro C hC v hv hvT
  by_cases hCT : C ∈ closure Φ r T
  · obtain ⟨C', hC', h⟩ := enclosed_closure C hCT v hv hvT
    exact ⟨C', Finset.mem_union_right _ hC', h⟩
  by_cases hvU : v ∈ U
  · obtain ⟨C', hC', hv'⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 (h hvU)).resolve_left hvT)
    exact ⟨C', Finset.mem_union_right _ hC', fun e => hCT (e ▸ hC'), hv'⟩
  · obtain ⟨C', hC', h⟩ := enclosed_closure C ((Finset.mem_union.1 hC).resolve_right hCT) v hv hvU
    exact ⟨C', Finset.mem_union_left _ hC', h⟩

end ProofSystems.PolynomialCalculus
