import TractableCSP.Algorithm

/-!
# Distributions that fit together

For every set of at most k variables we are given a probability distribution, as a list of equally likely rows, and these
distributions fit together. Their supports form a k-consistent family, and their counts solve the equations (1.1). Two such
families whose numbers of rows are coprime combine into a solution over the integers.
-/

noncomputable section
namespace TractableCSP.LichterPago
open Finset Classical

/-- Every set U of variables has its own rows. On a subset W of U, they are the rows of W in some order. -/
structure LocalDistributions (k : ℕ) (V D : Type) where
  Row : Type
  [fintype : Fintype Row]
  row : Finset V → Row → V → D
  fit : ∀ {W U}, W ⊆ U → #U ≤ k → ∃ σ : Row ≃ Row, ∀ i, Agree W (row U (σ i)) (row W i)

attribute [instance] LocalDistributions.fintype

variable {k : ℕ} {V V' D D' : Type} [Fintype V]

theorem contains_congr {y : Partial V D} {s s' : V → D} (agree : Agree (vars y) s s') : Contains s y ↔ Contains s' y :=
  forall₂_congr fun v hv => by rw [agree v hv]

theorem card_placed_le (place : V ↪ V') {U : Finset V'} (size : #U ≤ k) : #{v | place v ∈ U} ≤ k :=
  (card_le_card_of_injOn place (fun v => by simp) place.injective.injOn).trans size

namespace LocalDistributions
variable (L : LocalDistributions k V D)

/-- Places the variables among some others, and applies f to every row. -/
def map (place : V ↪ V') (f : (V → D) → V' → D')
    (depends : ∀ U x y, (∀ v, place v ∈ U → x v = y v) → Agree U (f x) (f y)) : LocalDistributions k V' D' where
  Row := L.Row
  row U i := f (L.row {v | place v ∈ U} i)
  fit {W U} sub size := by
    obtain ⟨σ, agree⟩ := L.fit (W := {v | place v ∈ W}) (U := {v | place v ∈ U}) (fun v => by simpa using @sub _)
      (card_placed_le place size)
    exact ⟨σ, fun i => depends W _ _ fun v hv => agree i v (by simpa using hv)⟩

/-- The assignments that have a positive probability. -/
def support : Set (Partial V D) := {y | #(vars y) ≤ k ∧ ∃ i, Contains (L.row (vars y) i) y}

/-- The number of rows that contain y. -/
def count (y : Partial V D) : ℤ := ∑ i, if Contains (L.row (vars y) i) y then 1 else 0

theorem count_empty : L.count (fun _ => none) = Fintype.card L.Row := by simp [count, Contains]

theorem count_eq_zero {y : Partial V D} (size : #(vars y) ≤ k) (outside : y ∉ L.support) : L.count y = 0 :=
  sum_eq_zero fun i _ => ite_eq_right fun contains => outside ⟨size, i, contains⟩

theorem support_subset {Γ : ConstraintLanguage D} {I : Instance Γ V}
    (solves : ∀ U, #U ≤ k → ∀ i, ∀ c ∈ I, (∀ j, c.2 j ∈ U) → (fun j => L.row U i (c.2 j)) ∈ Γ.rel c.1) :
    L.support ⊆ partialSolutions k I := by
  refine fun y ⟨size, i, contains⟩ => ⟨size, fun c mem t values => ?_⟩
  obtain rfl : t = fun j => L.row (vars y) i (c.2 j) := funext fun j => by simpa [values j] using contains (c.2 j)
  exact solves _ size i c mem fun j => by simp [values j]

variable [DecidableEq V]

/-- The supports form a k-consistent family. -/
theorem consistent {Z : Set (Partial V D)} (inside : L.support ⊆ Z) {z : Partial V D} (mem : z ∈ L.support) :
    Consistent k Z z := by
  obtain ⟨size, i, contains⟩ := mem
  refine ⟨fun U => inside ?_, fun room v _ => ?_⟩
  · have sub : vars (restrict z U) ⊆ vars z := fun v => by simp [restrict]
    obtain ⟨σ, agree⟩ := L.fit sub size
    refine ⟨(card_le_card sub).trans size, σ.symm i, (contains_congr (agree _)).1 fun v => ?_⟩
    simpa +contextual [restrict] using fun _ : v ∈ U => contains v
  · have size : #(insert v (vars z)) ≤ k := (card_insert_le _ _).trans room
    obtain ⟨σ, agree⟩ := L.fit (subset_insert v (vars z)) size
    refine ⟨L.row (insert v (vars z)) (σ i) v, inside ⟨by rwa [vars_assign], σ i, ?_⟩⟩
    rw [vars_assign]
    intro u
    by_cases h : u = v
    · simp [assign, h]
    · simpa [assign, h] using (contains_congr (agree i)).2 contains u

variable [Fintype D]

/-- The counts solve the equations (1.1). -/
theorem fitTogether : FitTogether k L.count := by
  intro y v room free
  obtain ⟨σ, agree⟩ := L.fit (subset_insert v (vars y)) ((card_insert_le _ _).trans room)
  simp only [count, vars_assign]
  refine (FitTogether.sum (fun i => fitTogether_single (L.row (insert v (vars y)) i) (1 : ℤ)) y v room free).trans ?_
  exact (σ.sum_comp _).symm.trans (sum_congr rfl fun i _ => if_congr (contains_congr (agree i)) rfl rfl)

/-- If the two denominators are coprime, then some combination of the two distributions is an integer solution. -/
theorem extendable_of_coprime (L' : LocalDistributions k V D) (coprime : (Fintype.card L.Row).Coprime (Fintype.card L'.Row)) :
    Extendable ℤ k (L.support ∪ L'.support) fun _ => none := by
  obtain ⟨a, b, one⟩ := Nat.isCoprime_iff_coprime.2 coprime
  refine ⟨fun y => a * L.count y + b * L'.count y, fun y v room free => ?_, fun y size outside => ?_, ?_,
    fun y same other => (other (funext fun v => by simpa using congrArg (v ∈ ·) same)).elim⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, L.fitTogether y v room free, L'.fitTogether y v room free]
  · simp [L.count_eq_zero size (mt .inl outside), L'.count_eq_zero size (mt .inr outside)]
  · rwa [count_empty, count_empty]

/-- If the probabilities make sense in Λ, then every assignment on half as many variables passes the algorithm's test: the
distributions can be conditioned on it. -/
theorem extendable_of_isUnit [Nonempty D] (L : LocalDistributions (2 * k) V D) {Λ : Type} [CommRing Λ] [Finite Λ]
    {z : Partial V D} (size : #(vars z) ≤ k) (unit : IsUnit (L.count z : Λ)) :
    Extendable Λ k {y ∈ L.support | #(vars y) ≤ k} z := by
  have fit : FitTogether (2 * k) fun y => (L.count y : Λ) := fun y v room free => by
    simp only [← L.fitTogether y v room free, Int.cast_sum]
  obtain ⟨ν, counts⟩ := fit.exists_weights
  obtain ⟨c, inverse⟩ := unit.exists_left_inv
  -- Keep the full assignments that contain z, and divide by their weight.
  refine ⟨fun y => ∑ s, if Contains s y then (if Contains s z then c * ν s else 0) else 0,
    FitTogether.sum fun s => fitTogether_single s _, fun y small outside => ?_, ?_, fun y same other => ?_⟩
  · by_cases compatible : ∃ s, Contains s y ∧ Contains s z
    case neg => exact sum_eq_zero fun s _ => by simp only [← ite_and]; exact ite_eq_right fun both => compatible ⟨s, both⟩
    obtain ⟨s₀, has_y, has_z⟩ := compatible
    let both := tupleOn (vars y ∪ vars z) s₀
    have both_size : #(vars both) ≤ 2 * k := by
      rw [vars_tupleOn]
      exact (card_union_le _ _).trans (by omega)
    have contains (s) : Contains s both ↔ Contains s y ∧ Contains s z := by
      rw [contains_tupleOn, forall_mem_union]
      exact and_congr (forall₂_congr fun v hv => by simp [has_y v hv, eq_comm])
        (forall₂_congr fun v hv => by simp [has_z v hv, eq_comm])
    have deleted : both ∉ L.support := fun mem => outside ⟨?_, small⟩
    · have zero := counts both both_size
      rw [L.count_eq_zero both_size deleted, Int.cast_zero] at zero
      simpa only [← ite_and, ← contains, ← mul_ite_zero, ← mul_sum] using mul_eq_zero_of_right c zero
    · have part : restrict both (vars y) = y := by
        rw [← contains_iff.1 has_y]
        funext v
        by_cases hv : v ∈ vars y <;> simp [both, tupleOn, restrict, hv]
      exact part ▸ (L.consistent subset_rfl mem).1 (vars y)
  · rw [← inverse, ← counts z (by omega), mul_sum]
    exact sum_congr rfl fun s _ => by split_ifs <;> simp
  · refine sum_eq_zero fun s _ => ?_
    simp only [← ite_and]
    exact ite_eq_right fun ⟨has_y, has_z⟩ => other (by rw [← contains_iff.1 has_y, same, contains_iff.1 has_z])

end LocalDistributions
end TractableCSP.LichterPago
