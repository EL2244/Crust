import RigidMatrices.Claims.Runs

/-!
# Reductions to lists of claims

Everything is reduced to claims of two kinds. A *short claim* says that a computed matrix of series agrees with a matrix
of functions, to a precision only slightly above its level. A *vanishing claim* adds that the matrix of values is zero.
These correspond to the paper's basic claims and evaluation claims. A vanishing claim includes its promise.
-/

noncomputable section

namespace RigidMatrices.Claims

variable {K α : Type} [Field K] [Fintype K] {κ : Constants K} {P P' Q Q' R : Run κ α → Prop} {s s' v v' : ℕ}

/-- The matrix of series has the form that claims are about, and its matrix of values is `y`. -/
def Run.HasValue (r : Run κ α) (H : Square r.N (Series K r.n)) (y : Square r.N r.L) : Prop :=
  Represents r.jets κ.σ.level (κ.σ.level + κ.σ.slack) H y

/-- What a claim can be about. -/
abbrev Claimed (κ : Constants K) (α : Type) : Type 1 := {F : Quantity κ α // Computed F}

/-- The short claims about `shorts` and the vanishing claims about `zeros` are true. -/
def Run.Satisfies (r : Run κ α) (shorts zeros : List (Claimed κ α)) : Prop :=
  (∀ F ∈ shorts, ∃ y, r.HasValue (F.1 r) y) ∧ ∀ F ∈ zeros, r.HasValue (F.1 r) 0

theorem Run.satisfies_append (r : Run κ α) (S S' Z Z' : List (Claimed κ α)) :
    r.Satisfies (S ++ S') (Z ++ Z') ↔ r.Satisfies S Z ∧ r.Satisfies S' Z' := by
  simp only [Run.Satisfies, List.forall_mem_append]
  exact and_and_and_comm

/-- There are `s` short claims and `v` vanishing claims that follow from `P` in an honest run (completeness), and that
imply `Q` in any run whose errors are a small enough fraction of the order (soundness). -/
def Reduces (P Q : Run κ α → Prop) (s v : ℕ) : Prop :=
  ∃ shorts zeros C, shorts.length ≤ s ∧ zeros.length ≤ v ∧ ∀ r : Run κ α,
    (r.error = 0 → P r → r.Satisfies shorts zeros) ∧ (C * r.error < r.N → r.Satisfies shorts zeros → Q r)

/-- The usual case, in which the claims are equivalent to `P`. -/
abbrev Costs (P : Run κ α → Prop) (s v : ℕ) : Prop := Reduces P P s v

theorem Costs.lists (S Z : List (Claimed κ α)) : Costs (fun r => r.Satisfies S Z) S.length Z.length :=
  ⟨S, Z, 0, le_rfl, le_rfl, fun _ => ⟨fun _ => id, fun _ => id⟩⟩

namespace Reduces

/-- What is always true needs no claims. -/
theorem of_forall (h : ∀ r, Q r) : Reduces P Q s v := ⟨[], [], 0, by simp [Run.Satisfies, h]⟩

theorem mono (h : Reduces P Q s v) (hs : s ≤ s') (hv : v ≤ v') : Reduces P Q s' v' :=
  let ⟨S, Z, C, lS, lZ, h⟩ := h
  ⟨S, Z, C, lS.trans hs, lZ.trans hv, h⟩

/-- The two statements may be replaced, with the help of what is known about the errors. -/
theorem imp_of_small (h : Reduces P Q s v) (C : ℕ) (complete : ∀ r, r.error = 0 → P' r → P r)
    (sound : ∀ r, C * r.error < r.N → Q r → Q' r) : Reduces P' Q' s v := by
  obtain ⟨S, Z, D, lS, lZ, h⟩ := h
  refine ⟨S, Z, C + D, lS, lZ, fun r => ⟨fun exact p => (h r).1 exact (complete r exact p), fun small holds => ?_⟩⟩
  rw [add_mul] at small
  exact sound r (by omega) ((h r).2 (by omega) holds)

theorem imp (h : Reduces P Q s v) (complete : ∀ r, P' r → P r) (sound : ∀ r, Q r → Q' r) : Reduces P' Q' s v :=
  h.imp_of_small 0 (fun r _ => complete r) fun r _ => sound r

theorem of_iff (h : Costs P s v) (same : ∀ r, P' r ↔ P r) : Costs P' s v :=
  h.imp (fun r => (same r).1) fun r => (same r).2

theorem and (h : Reduces P Q s v) (h' : Reduces P' Q' s' v') :
    Reduces (fun r => P r ∧ P' r) (fun r => Q r ∧ Q' r) (s + s') (v + v') := by
  obtain ⟨S, Z, C, lS, lZ, h⟩ := h
  obtain ⟨S', Z', C', lS', lZ', h'⟩ := h'
  refine ⟨S ++ S', Z ++ Z', C + C', by rw [List.length_append]; omega, by rw [List.length_append]; omega, fun r => ?_⟩
  rw [Run.satisfies_append, add_mul]
  exact ⟨fun exact => .imp ((h r).1 exact) ((h' r).1 exact), fun _ => .imp ((h r).2 (by omega)) ((h' r).2 (by omega))⟩

theorem all_mem {ι : Type} {P Q : ι → Run κ α → Prop} (I : Finset ι) (h : ∀ i ∈ I, Reduces (P i) (Q i) s v) :
    Reduces (fun r => ∀ i ∈ I, P i r) (fun r => ∀ i ∈ I, Q i r) (I.card * s) (I.card * v) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨[], [], 0, by simp [Run.Satisfies]⟩
  | insert i I hi ih =>
    simpa only [Finset.forall_mem_insert, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm] using
      (h i (by simp)).and (ih fun i hi => h i (by simp [hi]))

theorem all {ι : Type} [Fintype ι] {P Q : ι → Run κ α → Prop} (h : ∀ i, Reduces (P i) (Q i) s v) :
    Reduces (fun r => ∀ i, P i r) (fun r => ∀ i, Q i r) (Fintype.card ι * s) (Fintype.card ι * v) := by
  simpa using all_mem Finset.univ fun i _ => h i

theorem all_lt {m : ℕ} {P Q : ℕ → Run κ α → Prop} (h : ∀ i < m, Reduces (P i) (Q i) s v) :
    Reduces (fun r => ∀ i < m, P i r) (fun r => ∀ i < m, Q i r) (m * s) (m * v) := by
  simpa using all_mem (Finset.range m) fun i hi => h i (Finset.mem_range.1 hi)

end Reduces

/-! ## Reductions under a promise -/

/-- If the promise `R` holds, then `v` vanishing claims follow from `P` and imply `Q`. -/
def ReducesUnder (R P Q : Run κ α → Prop) (v : ℕ) : Prop := Reduces (fun r => R r ∧ P r) (fun r => R r → Q r) 0 v

/-- If the promise `R` holds, then `v` vanishing claims are equivalent to `P`. -/
abbrev CostsUnder (R P : Run κ α → Prop) (v : ℕ) : Prop := ReducesUnder R P P v

namespace ReducesUnder

theorem imp (h : ReducesUnder R P Q v) (complete : ∀ r, R r → P' r → P r) (sound : ∀ r, R r → Q r → Q' r) :
    ReducesUnder R P' Q' v :=
  Reduces.imp h (fun r h => ⟨h.1, complete r h.1 h.2⟩) fun r h promise => sound r promise (h promise)

theorem and (h : ReducesUnder R P Q v) (h' : ReducesUnder R P' Q' v') :
    ReducesUnder R (fun r => P r ∧ P' r) (fun r => Q r ∧ Q' r) (v + v') :=
  (Reduces.and h h').imp (fun _ => and_and_left.1) fun _ => imp_and.2

theorem all {ι : Type} [Fintype ι] {P Q : ι → Run κ α → Prop} (h : ∀ i, ReducesUnder R (P i) (Q i) v) :
    ReducesUnder R (fun r => ∀ i, P i r) (fun r => ∀ i, Q i r) (Fintype.card ι * v) :=
  (Reduces.all h).imp (fun _ h i => ⟨h.1, h.2 i⟩) fun _ h promise i => h i promise

theorem all_lt {m : ℕ} {P Q : ℕ → Run κ α → Prop} (h : ∀ i < m, ReducesUnder R (P i) (Q i) v) :
    ReducesUnder R (fun r => ∀ i < m, P i r) (fun r => ∀ i < m, Q i r) (m * v) :=
  (Reduces.all_lt h).imp (fun _ h i lt => ⟨h.1, h.2 i lt⟩) fun _ h promise i lt => h i lt promise

/-- In the end the promise is claimed too. -/
theorem keep (h : ReducesUnder R P Q v) (promise : Costs R s v') (honest : ∀ r, P r → R r) : Reduces P Q s (v' + v) :=
  (promise.and h).imp (fun r p => ⟨honest r p, honest r p, p⟩) fun _ h => h.2 h.1

end ReducesUnder

/-! ## Single claims -/

/-- One short claim. -/
theorem Computed.short {F : Quantity κ α} (h : Computed F) : Costs (fun r => ∃ y, r.HasValue (F r) y) 1 0 :=
  (Costs.lists [⟨F, h⟩] []).of_iff fun r => by
    simp only [Run.Satisfies, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, and_true]

/-- One vanishing claim. -/
theorem Computed.vanishing {F : Quantity κ α} (h : Computed F) : Costs (fun r => r.HasValue (F r) 0) 0 1 :=
  (Costs.lists [] [⟨F, h⟩]).of_iff fun r => by
    simp only [Run.Satisfies, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, true_and]

end RigidMatrices.Claims
