import TractableCSP.Algorithm.Pseudodistributions
import TractableCSP.Deletion
import TractableCSP.StableFamilies

/-!
# What the algorithm leaves behind (Lemma 4.4)

The pieces of a solution are never deleted. Conversely, an accepting run ends with a stable family, and the rest of the
proof uses nothing else about the algorithm.
-/

noncomputable section
namespace TractableCSP
open Finset Classical

variable {D V Λ : Type} [Fintype D] [Fintype V] [DecidableEq V] [CommRing Λ] {Γ : ConstraintLanguage D}
  {I : Instance Γ V} {d k : ℕ} {Z Z' : Set (Partial V D)} {z : Partial V D}

theorem Extendable.mono (sub : Z ⊆ Z') : Extendable Λ k Z z → Extendable Λ k Z' z :=
  Exists.imp fun _ solves => { solves with support := fun y size outside => solves.support y size (mt (@sub y) outside) }

/-- A solution over the integers gives a solution over every ring. -/
theorem Extendable.of_int : Extendable ℤ k Z z → Extendable Λ k Z z := fun ⟨μ, marginal, support, one, others⟩ =>
  ⟨fun y => μ y, fun y v size free => by simp [← marginal y v size free],
    fun y size outside => by simp [support y size outside], by simp [one], fun y same other => by simp [others y same other]⟩

/-- **Lemma 4.4.** The algorithm accepts if and only if there is a nonempty family of partial solutions that all pass the
test against that family. So the order of the deletions does not matter. -/
theorem accepts_iff_exists_family : Accepts k d I ↔
    ∃ Z ⊆ partialSolutions k I, Z.Nonempty ∧ ∀ z ∈ Z, ∀ p, p.Prime → p ≤ d → Extendable (ZMod p) k Z z :=
  somethingSurvives_iff fun sub passes p prime small => (passes p prime small).mono sub

theorem cohomologicalAccepts_iff_exists_family : CohomologicalAccepts k I ↔
    ∃ Z ⊆ partialSolutions k I, Z.Nonempty ∧ ∀ z ∈ Z, Consistent k Z z ∧ Extendable ℤ k Z z :=
  somethingSurvives_iff fun sub ⟨⟨down, up⟩, extendable⟩ =>
    ⟨⟨fun U => sub (down U), fun size v free => (up size v free).imp fun _ mem => sub mem⟩, extendable.mono sub⟩

/-- Cohomological k-consistency deletes everything that the algorithm deletes. -/
theorem CohomologicalAccepts.accepts (h : CohomologicalAccepts k I) (d : ℕ) : Accepts k d I := by
  obtain ⟨Z, solutions, nonempty, passes⟩ := cohomologicalAccepts_iff_exists_family.1 h
  exact accepts_iff_exists_family.2 ⟨Z, solutions, nonempty, fun z mem _ _ _ => (passes z mem).2.of_int⟩

/-- A solution is a table with one row, so its pieces are never deleted, even over the integers. -/
theorem HasSolution.cohomologicalAccepts (h : HasSolution I) (k : ℕ) : CohomologicalAccepts k I := by
  obtain ⟨s, solves⟩ := h
  refine cohomologicalAccepts_iff_exists_family.2 ⟨{y | #(vars y) ≤ k ∧ Contains s y}, ?solutions,
    ⟨tupleOn ∅ s, by simp⟩, fun z ⟨size, piece⟩ => ⟨⟨fun U => ?down, fun room v _ => ?up⟩, ?extendable⟩⟩
  case solutions =>
    refine fun y ⟨size, piece⟩ => ⟨size, fun c mem t values => ?_⟩
    obtain rfl : t = fun j => s (c.2 j) := funext fun j => by simpa [values j] using piece (c.2 j)
    exact solves c mem
  case down =>
    refine ⟨(card_le_card fun v => by simp [restrict]).trans size, fun v => ?_⟩
    simpa +contextual [restrict] using fun _ : v ∈ U => piece v
  case up =>
    refine ⟨s v, card_vars_assign room _ _, fun u => ?_⟩
    by_cases h : u = v
    · simp [assign, h]
    · simpa [assign, h] using piece u
  case extendable =>
    refine ⟨fun y => if Contains s y then 1 else 0, fitTogether_single s 1,
      fun y size outside => ite_eq_right fun h => outside ⟨size, h⟩, ite_eq_left piece, fun y same other => ite_eq_right fun h => other ?_⟩
    rw [← contains_iff.1 h, same, contains_iff.1 piece]

theorem HasSolution.accepts (h : HasSolution I) (k d : ℕ) : Accepts k d I := (h.cohomologicalAccepts k).accepts d

/-- The family consists of partial solutions of I. -/
def Family.Solves (Z : Family fun _ : V => D) (I : Instance Γ V) : Prop :=
  ∀ T, ∀ z ∈ Z T, ∀ c ∈ I, (∀ j, c.2 j ∈ T) → (fun j => z (c.2 j)) ∈ Γ.rel c.1

/-- **The survivors of an accepting run form a stable family.** -/
theorem Accepts.exists_stable [Nonempty D] (accepts : Accepts k d I) (two_le : 2 ≤ d) :
    ∃ Z : Family fun _ : V => D, Stable d k Z ∧ Z.Solves I := by
  obtain ⟨survivors, solutions, ⟨y, survives⟩, passes⟩ := accepts_iff_exists_family.1 accepts
  refine ⟨fun T => {s | ∃ U, T ⊆ U ∧ tupleOn U s ∈ survivors},
    ⟨two_le, ?nonempty, fun sub s => Exists.imp fun U h => ⟨sub.trans h.1, h.2⟩, ?extendable⟩, ?solves⟩
  case nonempty =>
    obtain ⟨U, s, rfl⟩ := exists_tupleOn y
    exact ⟨s, U, empty_subset U, survives⟩
  case solves =>
    intro T s ⟨U, sub, survives⟩ c mem inside
    exact (solutions survives).2 c mem _ fun j => ite_eq_left (sub (inside j))
  case extendable =>
    intro T s ⟨U, sub, survives⟩ p prime small
    have : NeZero p := ⟨prime.ne_zero⟩
    have size := (solutions survives).1
    obtain ⟨m, row, total, cancel⟩ := (extendable_iff_table size).1 (passes _ survives p prime small)
    let ν : Table p fun _ : V => D := ⟨Fin m, row, by simpa using total⟩
    have counts (W : Finset V) (x : V → D) : ν.count W x = ∑ i, if Contains (row i) (tupleOn W x) then 1 else 0 :=
      sum_congr rfl fun i _ => if_congr contains_tupleOn.symm rfl rfl
    refine ⟨ν, .restrict (fun x nonzero => ⟨s, rfl, ?_⟩) sub, fun W size x nonzero => ⟨x, ⟨W, subset_rfl, ?_⟩, .rfl⟩⟩
    · by_contra other
      refine nonzero ((counts U x).trans (cancel _ (by simpa using size) (.inr ⟨by simp, fun same => other ?_⟩)))
      exact contains_tupleOn.1 (by simp [same])
    · by_contra deleted
      exact nonzero ((counts W x).trans (cancel _ (by simpa using size) (.inl deleted)))

/-- Conversely, a stable family of partial solutions makes the algorithm accept. -/
theorem Stable.accepts [Nonempty D] {Z : Family fun _ : V => D} (stable : Stable d k Z) (solves : Z.Solves I) :
    Accepts k d I := by
  refine accepts_iff_exists_family.2 ⟨{y | ∃ T, #T ≤ k ∧ ∃ s ∈ Z T, tupleOn T s = y}, ?solutions,
    ⟨_, ∅, by simp, _, stable.nonempty.some_mem, rfl⟩, ?extendable⟩
  case solutions =>
    rintro _ ⟨T, size, s, mem, rfl⟩
    refine ⟨by simpa using size, fun c hc t values => ?_⟩
    have inside (j) : c.2 j ∈ T := by rw [← vars_tupleOn (U := T) (s := s), mem_vars, values j]; simp
    obtain rfl : t = fun j => s (c.2 j) := funext fun j => Option.some.inj ((values j).symm.trans (ite_eq_left (inside j)))
    exact solves T s mem c hc inside
  case extendable =>
    rintro _ ⟨T, size, s, mem, rfl⟩ p prime small
    have : NeZero p := ⟨prime.ne_zero⟩
    obtain ⟨ν, fixes, supported⟩ := stable.extendable T s mem p prime small
    let number := (Fintype.equivFin ν.Row).symm
    refine (extendable_iff_table (by simpa using size)).2 ⟨_, fun i => ν.row (number i), ν.total, fun y size mistake => ?_⟩
    obtain ⟨U, x, rfl⟩ := exists_tupleOn y
    rw [vars_tupleOn] at size mistake
    have counts : ∑ i, (if Contains (ν.row (number i)) (tupleOn U x) then 1 else 0 : ZMod p) = ν.count U x :=
      (number.sum_comp fun i => if Contains (ν.row i) (tupleOn U x) then (1 : ZMod p) else 0).trans <|
        sum_congr rfl fun i _ => if_congr contains_tupleOn rfl rfl
    have same {x' : V → D} (agree : Agree U x' x) : tupleOn U x' = tupleOn U x := by
      simpa using contains_iff.1 (contains_tupleOn.2 agree)
    rw [counts]
    by_contra nonzero
    obtain outside | ⟨vars_eq, other⟩ := mistake
    · obtain ⟨x', mem', agree⟩ := supported U size x nonzero
      exact outside ⟨U, size, x', mem', same agree⟩
    · obtain rfl : U = T := by simpa using vars_eq
      obtain ⟨_, rfl, agree⟩ := fixes x nonzero
      exact other (same agree).symm

end TractableCSP
