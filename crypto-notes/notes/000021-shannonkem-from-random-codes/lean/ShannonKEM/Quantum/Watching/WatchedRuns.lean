import ShannonKEM.Quantum.Programs.Basic
import ShannonKEM.Quantum.Programs.Resources
import ShannonKEM.Quantum.Watching.Damping
/-!
# Watching a program's queries

A *watched run* looks at each classical query, and makes a weak measurement at each query in
superposition, to see whether it lies in a set `S`. The run ends at the first detection. This file
describes what happens in such a run. `Detector.lean` builds the program that makes it.
-/
noncomputable section
namespace ShannonKEM.KEM.Watching
open Classical Sum Shared.Quantum
variable {I : QuantumInterface} {W Q In Out : Type} {n : ℕ}

/-- The empty set of queries. -/
abbrev noQuery : I.QuerySet := fun _ _ => False

/-- The step is a query in `S`. -/
def Asks (S : I.QuerySet) (s : State W) : Step I.toInterface W → Prop
  | .ask k query _ => S k (s.wires ∘ query)
  | _ => False

@[simp] theorem not_asks_noQuery (s : State W) (step : Step I.toInterface W) :
    ¬ Asks noQuery s step := by cases step <;> exact id

theorem run_congr {O O' : I.Oracles} {S : I.QuerySet} (agree : ∀ k q, ¬ S k q → O k q = O' k q)
    {s : State W} {step : Step I.toInterface W} (h : ¬ Asks S s step) :
    step.run O s = step.run O' s := by
  cases step with
  | ask k query answer => simp only [Step.run, agree k _ h]
  | _ => rfl

/-- The number of queries in a layer that lie in `S`, on the basis state `y`. -/
def hits (S : Bits In → Prop) (registers : Fin n × (In ⊕ Out) → Q) (y : Bits Q) : ℕ :=
  (Finset.univ.filter fun i => S (queryInput registers y i)).card

/-- The amplitude with which the layer goes undetected. -/
def passing (z : ℝ) (S : Bits In → Prop) (registers : Fin n × (In ⊕ Out) → Q) (y : Bits Q) : ℝ :=
  z ^ hits S registers y

theorem passing_empty (z : ℝ) (registers : Fin n × (In ⊕ Out) → Q) :
    passing z (fun _ => False) registers = fun _ => 1 := by
  funext y; simp [passing, hits]

variable [Fintype Q] [DecidableEq Q]

@[simp] theorem damp_one {ι : Type} (ψ : Ket ι) : damp (fun _ => 1) ψ = ψ := by funext y; simp [damp]

@[simp] theorem detected_one (ψ : Ket (Bits Q)) : detected (fun _ => 1) ψ = 0 := by simp [detected]

theorem detected_nonneg {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) (S : Bits In → Prop)
    (registers : Fin n × (In ⊕ Out) → Q) (ψ : Ket (Bits Q)) : 0 ≤ detected (passing z S registers) ψ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (sub_nonneg.2 (pow_le_one₀ (pow_nonneg hz.1 _) (pow_le_one₀ hz.1 hz.2))) (sq_nonneg _)

/-- After a full measurement that detects nothing, the values of the oracle on `S` do not matter. -/
theorem applyQueries_damp_zero {H H' : Bits In → Bits Out} {S : Bits In → Prop}
    (agree : ∀ q, ¬ S q → H q = H' q) (registers : Fin n × (In ⊕ Out) ↪ Q) (ψ : Ket (Bits Q)) :
    applyQueries H registers (damp (passing 0 S registers) ψ) =
      applyQueries H' registers (damp (passing 0 S registers) ψ) := by
  funext y
  by_cases h : ∃ i, S (queryInput registers y i)
  · obtain ⟨i, hi⟩ := h
    have : hits S registers y ≠ 0 :=
      (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩).ne'
    have same (H) : hits S registers (answered H registers y) = hits S registers y := by
      simp only [hits, queryInput_answered]
    simp only [applyQueries_apply, damp, passing, same, zero_pow this, Complex.ofReal_zero, zero_mul]
  · simp only [applyQueries_apply, answered, agree _ fun hi => h ⟨_, hi⟩]

/-- The mean result of a run that watches `S` with the strength `z`. The result is `f` of the final
state if nothing is detected, `prize` if the first detection is of a query in `A`, and otherwise 0. -/
def watched (O : I.Oracles) (S A : I.QuerySet) (z prize : ℝ) (f : State W → ℝ) :
    List (Instruction I W Q) → State W → Ket (Bits Q) → ℝ
  | [], s, ψ => normSq ψ * f s
  | .classical step :: l, s, ψ =>
    if Asks S s step then (if Asks A s step then normSq ψ * prize else 0)
    else watched O S A z prize f l (step.run O s) ψ
  | .gates layer _ :: l, s, ψ => watched O S A z prize f l s (applyGates s.wires layer ψ)
  | .queries _ registers :: l, s, ψ => detected (passing z (A I.hash) registers) ψ * prize +
    watched O S A z prize f l s
      (applyQueries (O I.hash) registers (damp (passing z (S I.hash) registers) ψ))
  | .measure _ q outcomes :: l, s, ψ =>
    ∑ x, watched O S A z prize f l (s.write outcomes x) (collapse q x ψ)
  | .rename w a b :: l, s, ψ => watched O S A z prize f l s (applyRename (s.wires w) a b ψ)
  | .restart :: l, s, ψ => watched O S A z prize f l s (((‖ψ‖₂ : ℝ) : ℂ) • zeroState)

/-- The probability that the first detection in a run of `E` is of a query in `A`. -/
def caught (E : QuantumProgram I In Out) (z : ℝ) (O : I.Oracles) (S A : I.QuerySet) (x : Bits In) : ℝ :=
  watched O S A z 1 (fun _ => 0) E.instructions (.start x) zeroState

theorem normSq_restart (c : ℝ) : normSq ((c : ℂ) • (zeroState : Ket (Bits Q))) = c ^ 2 := by
  simp [normSq_smul, -Complex.coe_smul]

variable (O : I.Oracles) (S A : I.QuerySet) {z prize : ℝ} {f : State W → ℝ}
  (l : List (Instruction I W Q)) (s : State W) (ψ : Ket (Bits Q))

theorem watched_linear (a b : ℝ) : watched O S A z b (fun s => a * f s) l s ψ =
    a * watched O S A z 0 f l s ψ + b * watched O S A z 1 (fun _ => 0) l s ψ := by
  induction l generalizing s ψ with
  | nil => simp only [watched]; ring
  | cons i l ih =>
    cases i <;> simp only [watched, ih]
    · split_ifs <;> ring
    · ring
    · simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem watched_between (hz : 0 ≤ z ∧ z ≤ 1) {a b : ℝ} (hf : ∀ s, a ≤ f s ∧ f s ≤ b)
    (hp : a ≤ prize ∧ prize ≤ b) :
    normSq ψ * a ≤ watched O S S z prize f l s ψ ∧ watched O S S z prize f l s ψ ≤ normSq ψ * b := by
  have scale {u v : ℝ} (hu : 0 ≤ u) (h : a ≤ v ∧ v ≤ b) : u * a ≤ u * v ∧ u * v ≤ u * b :=
    ⟨mul_le_mul_of_nonneg_left h.1 hu, mul_le_mul_of_nonneg_left h.2 hu⟩
  induction l generalizing s ψ with
  | nil => exact scale (normSq_nonneg ψ) (hf s)
  | cons i l ih =>
    cases i with simp only [watched]
    | classical step => split_ifs; exacts [scale (normSq_nonneg ψ) hp, ih _ _]
    | gates layer _ => rw [← (actsUnitarily_applyGates s.wires layer).normSq_eq ψ]; exact ih _ _
    | queries n registers =>
      have next := ih s (applyQueries (O I.hash) registers (damp (passing z (S I.hash) registers) ψ))
      rw [(actsUnitarily_applyQueries _ _).normSq_eq, normSq_damp] at next
      have now := scale (detected_nonneg hz (S I.hash) registers ψ) hp
      exact ⟨by linarith [next.1, now.1], by linarith [next.2, now.2]⟩
    | measure n q outcomes =>
      rw [← sum_normSq_collapse q ψ, Finset.sum_mul, Finset.sum_mul]
      exact ⟨Finset.sum_le_sum fun _ _ => (ih _ _).1, Finset.sum_le_sum fun _ _ => (ih _ _).2⟩
    | rename w a b => rw [← (actsUnitarily_applyRename (s.wires w) a b).normSq_eq ψ]; exact ih _ _
    | restart => simpa only [normSq_restart, norm₂_sq] using ih s (((‖ψ‖₂ : ℝ) : ℂ) • zeroState)

/-- Watching nothing is an ordinary run. -/
theorem watched_noQuery : watched O noQuery noQuery z prize f l s ψ = mean O f l s ψ := by
  induction l generalizing s ψ with
  | nil => rfl
  | cons i l ih =>
    cases i <;> simp [watched, ih, passing_empty, noQuery, mean_classical, mean_gates, mean_queries,
      mean_measure, mean_rename, mean_restart, mean_smul, norm₂_sq, -Complex.coe_smul]

/-- Under full measurements, the values of the oracles on `S` do not matter. -/
theorem watched_zero_congr {O O' : I.Oracles} (agree : ∀ k q, ¬ S k q → O k q = O' k q) :
    watched O S A 0 prize f l s ψ = watched O' S A 0 prize f l s ψ := by
  induction l generalizing s ψ with
  | nil => rfl
  | cons i l ih =>
    cases i with simp only [watched, ih, applyQueries_damp_zero (agree I.hash)]
    | classical step =>
      by_cases h : Asks S s step
      · simp only [ite_eq_left h]
      · rw [run_congr agree h]

end ShannonKEM.KEM.Watching
