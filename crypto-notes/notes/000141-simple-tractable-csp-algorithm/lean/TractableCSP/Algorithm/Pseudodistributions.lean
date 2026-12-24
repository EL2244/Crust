import TractableCSP.PartialAssignments

/-!
# Every solution of the linear system consists of the counts of a table (Lemma 4.2)

Choose a default value. Numbers that fit together are determined by their values on the assignments that avoid it, and
there are exactly as many of those as there are full assignments. So weights on the full assignments can give any counts
that fit together. The paper writes these weights down by Möbius inversion, while we count.
-/

noncomputable section
namespace TractableCSP
open Finset Classical

variable {D V Λ : Type} [Fintype V] [CommRing Λ] {k : ℕ} {s s' : V → D} {y z : Partial V D} {v : V} {U : Finset V}

/-! ## The pieces of a full assignment -/

/-- The full assignment s contains y. -/
def Contains (s : V → D) (y : Partial V D) : Prop := ∀ v ∈ vars y, y v = some (s v)

variable [DecidableEq V]

/-- The restriction of a full assignment to U. -/
def tupleOn (U : Finset V) (s : V → D) : Partial V D := restrict (fun v => some (s v)) U

@[simp] theorem vars_tupleOn : vars (tupleOn U s) = U := by ext; simp [tupleOn, restrict]

@[simp] theorem contains_tupleOn : Contains s' (tupleOn U s) ↔ ∀ v ∈ U, s' v = s v := by
  rw [Contains, vars_tupleOn]
  exact forall₂_congr fun v hv => by simp [tupleOn, restrict, hv, eq_comm]

theorem contains_iff : Contains s y ↔ tupleOn (vars y) s = y := by
  simp only [Contains, tupleOn, restrict, funext_iff, mem_vars]
  exact forall_congr' fun v => by grind

theorem exists_tupleOn [Nonempty D] (y : Partial V D) : ∃ U s, tupleOn U s = y :=
  ⟨vars y, fun v => (y v).getD (Classical.arbitrary D), contains_iff.1 fun v => by cases h : y v <;> simp [h]⟩

/-! ## Numbers that fit together -/

variable [Fintype D]

/-- The equations (1.1). -/
def FitTogether (k : ℕ) (μ : Partial V D → Λ) : Prop :=
  ∀ y v, #(vars y) < k → y v = none → ∑ a, μ (assign y v a) = μ y

/-- The counts of a single row, with the weight c, fit together. -/
theorem fitTogether_single (s : V → D) (c : Λ) : FitTogether k fun y => if Contains s y then c else 0 := by
  intro y v _ free
  have split (a : D) : Contains s (assign y v a) ↔ a = s v ∧ Contains s y := by
    simp only [Contains, assign, mem_vars, Function.update_apply]
    exact ⟨fun h => ⟨by simpa using h v, fun u hu => by have := h u; grind⟩, by grind⟩
  simp [split, ite_and]

theorem FitTogether.sum {ι : Type} [Fintype ι] {μ : ι → Partial V D → Λ} (fit : ∀ i, FitTogether k (μ i)) :
    FitTogether k fun y => ∑ i, μ i y :=
  fun y v size free => sum_comm.trans (sum_congr rfl fun i _ => fit i y v size free)

/-- Numbers that fit together are determined by their values on the assignments that avoid the value o. -/
theorem FitTogether.ext {μ μ' : Partial V D → Λ} (fit : FitTogether k μ) (fit' : FitTogether k μ') (o : D)
    (same : ∀ y, (∀ v, y v ≠ some o) → μ y = μ' y) (y : Partial V D) (size : #(vars y) ≤ k) : μ y = μ' y := by
  obtain ⟨W, inside⟩ : ∃ W : Finset V, ∀ v, y v = some o → v ∈ W := ⟨univ, by simp⟩
  induction W using Finset.induction_on generalizing y with
  | empty => exact same y (by simpa using inside)
  | insert v W _ ih =>
    by_cases value : y v = some o
    case neg => exact ih y size (by grind)
    -- The equation for v has only one term that we do not know yet.
    let x := Function.update y v none
    have vars_x : vars x = (vars y).erase v := by ext u; by_cases h : u = v <;> simp [x, h]
    have vars_assign (a : D) : vars (assign x v a) = vars y := by ext u; by_cases h : u = v <;> simp [x, assign, h, value]
    have smaller : #(vars x) < k := vars_x ▸ (card_erase_lt_of_mem (by simp [value])).trans_le size
    have equation : ∑ a, (μ (assign x v a) - μ' (assign x v a)) = 0 := by
      rw [sum_sub_distrib, fit x v smaller (by simp [x]), fit' x v smaller (by simp [x]), sub_eq_zero]
      exact ih x smaller.le (by simp only [x, Function.update_apply]; grind)
    rw [Fintype.sum_eq_single o fun a other => sub_eq_zero.2 <|
      ih _ (by rwa [vars_assign]) (by simp only [x, assign, Function.update_apply]; grind)] at equation
    simpa [x, assign, ← value, sub_eq_zero] using equation

/-- **Lemma 4.2.** Numbers that fit together are the counts of some weights on the full assignments. -/
theorem FitTogether.exists_weights [Nonempty D] [Finite Λ] {μ : Partial V D → Λ} (fit : FitTogether k μ) :
    ∃ ν : (V → D) → Λ, ∀ y, #(vars y) ≤ k → ∑ s, (if Contains s y then ν s else 0) = μ y := by
  obtain ⟨o⟩ := ‹Nonempty D›
  let counts (ν : (V → D) → Λ) (y : Partial V D) := ∑ s, if Contains s y then ν s else 0
  have counts_fit (k ν) : FitTogether k (counts ν) := .sum fun s => fitTogether_single s (ν s)
  -- The assignments that avoid o are the full ones with o erased.
  let erase (s : V → D) : Partial V D := fun v => if s v = o then none else some (s v)
  have erase_onto (y : Partial V D) (avoids : ∀ v, y v ≠ some o) : ∃ s, erase s = y :=
    ⟨fun v => (y v).getD o, funext fun v => by have := avoids v; cases h : y v <;> simp_all [erase]⟩
  -- The counts on these determine all the counts, and hence the weights. So they take all possible values.
  have injective : Function.Injective fun ν s => counts ν (erase s) := fun ν ν' same => funext fun s => by
    have := (counts_fit _ ν).ext (counts_fit _ ν') o
      (fun y avoids => by obtain ⟨s, rfl⟩ := erase_onto y avoids; exact congrFun same s) (tupleOn univ s) le_rfl
    simpa [counts, ← funext_iff] using this
  obtain ⟨ν, same⟩ := Finite.injective_iff_surjective.1 injective fun s => μ (erase s)
  exact ⟨ν, (counts_fit k ν).ext fit o fun y avoids => by obtain ⟨s, rfl⟩ := erase_onto y avoids; exact congrFun same s⟩

/-- Modulo p, a weight is a number of copies of a row. -/
theorem FitTogether.exists_rows [Nonempty D] {p : ℕ} [NeZero p] {μ : Partial V D → ZMod p} (fit : FitTogether k μ) :
    ∃ (m : ℕ) (row : Fin m → V → D), ∀ y, #(vars y) ≤ k → ∑ i, (if Contains (row i) y then 1 else 0) = μ y := by
  obtain ⟨ν, counts⟩ := fit.exists_weights
  let copy := (Fintype.equivFin (Σ s, Fin (ν s).val)).symm
  refine ⟨_, fun i => (copy i).1, fun y size => ?_⟩
  rw [← counts y size, copy.sum_comp fun c => if Contains c.1 y then (1 : ZMod p) else 0, Fintype.sum_sigma]
  exact sum_congr rfl fun s _ => by by_cases h : Contains s y <;> simp [h]

/-- If the other assignments to the variables of z cancel, then the count of z is the number of all rows. -/
theorem count_eq_total {m : ℕ} (row : Fin m → V → D)
    (others : ∀ y, vars y = vars z → y ≠ z → ∑ i, (if Contains (row i) y then 1 else 0 : Λ) = 0) :
    ∑ i, (if Contains (row i) z then 1 else 0 : Λ) = m := by
  calc _ = ∑ y with vars y = vars z, ∑ i, (if Contains (row i) y then 1 else 0 : Λ) :=
        (sum_eq_single_of_mem z (by simp) fun y mem => others y (mem_filter.1 mem).2).symm
    _ = ∑ y with vars y = vars z, ∑ i, (if tupleOn (vars z) (row i) = y then 1 else 0 : Λ) :=
        sum_congr rfl fun y mem => by simp only [contains_iff, (mem_filter.1 mem).2]
    _ = m := by rw [sum_comm]; simp

/-- **The system is solvable modulo p if and only if there is a table whose mistakes cancel.** -/
theorem extendable_iff_table [Nonempty D] {p : ℕ} [NeZero p] {Z : Set (Partial V D)} (size : #(vars z) ≤ k) :
    Extendable (ZMod p) k Z z ↔ ∃ (m : ℕ) (row : Fin m → V → D), (m : ZMod p) = 1 ∧
      ∀ y, #(vars y) ≤ k → y ∉ Z ∨ (vars y = vars z ∧ y ≠ z) → ∑ i, (if Contains (row i) y then 1 else 0 : ZMod p) = 0 := by
  constructor
  · intro ⟨μ, fit, support, one, others⟩
    obtain ⟨m, row, counts⟩ := FitTogether.exists_rows fit
    have total := count_eq_total row fun y same other => (counts y (same ▸ size)).trans (others y same other)
    exact ⟨m, row, by rw [← total, counts z size, one],
      fun y size mistake => (counts y size).trans (mistake.elim (support y size) fun h => others y h.1 h.2)⟩
  · intro ⟨m, row, total, cancel⟩
    have others (y) (same : vars y = vars z) (other : y ≠ z) := cancel y (same ▸ size) (.inr ⟨same, other⟩)
    exact ⟨fun y => ∑ i, if Contains (row i) y then 1 else 0, FitTogether.sum fun i => fitTogether_single (row i) 1,
      fun y size mistake => cancel y size (.inl mistake), (count_eq_total row others).trans total, others⟩

end TractableCSP
