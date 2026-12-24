import EitherKEM.Definitions.Usage
import EitherKEM.Queries.Branches
import Shared.Probability.Basic
/-!
# The punctured run (Section 11.1)

Before each query, the run checks whether the query lies in a set `Y`, and if so it stops. For a query in superposition
this check is a measurement. Parallel queries are checked one after another. After a stop the query is measured too, so
the result of the run is either nothing or the query at which it stopped.
-/
noncomputable section
namespace EitherKEM
open Classical Sum ShannonKEM.KEM Shared.Quantum
open ShannonKEM (Bits)
variable {I : QuantumInterface} {W Q In Out α β : Type}

/-- A set of queries, of all kinds. -/
abbrev QuerySet (I : QuantumInterface) : Type := ∀ k, Bits (I.Query k) → Prop

/-- A query at which a run may stop. -/
structure Stop (I : QuantumInterface) where
  /-- Whether it is made in superposition. -/
  superposed : Bool
  kind : I.Kind
  input : Bits (I.Query kind)

/-- The query lies in the set. -/
abbrev QuerySet.Has (Y : QuerySet I) (q : Stop I) : Prop := Y q.kind q.input

namespace Punctured

/-! ## The membership checks -/

/-- The queries that an instruction makes when the qubits are in the basis state `z`. -/
def asked (s : State W) (z : Bits Q) : Instruction I W Q → List (Stop I)
  | .classical (.ask k query _) => [⟨false, k, s.wires ∘ query⟩]
  | .queries _ registers => List.ofFn fun j => ⟨true, I.hash, queryInput registers z j⟩
  | _ => []

section
variable (Y : Stop I → Prop) (s : State W) (i : Instruction I W Q) (ψ : Ket (Bits Q))

/-- The first of them that lies in `Y`. -/
def check (z : Bits Q) : Option (Stop I) := (asked s z i).find? fun q => Y q

/-- The part of the state that passes the checks. -/
def passed : Ket (Bits Q) := fun z => (check Y s i z).elim (ψ z) fun _ => 0

theorem check_cases (z : Bits Q) : (check Y s i z = none ∧ ∀ q ∈ asked s z i, ¬ Y q) ∨
    ∃ q ∈ asked s z i, Y q ∧ check Y s i z = some q := by
  cases h : check Y s i z with
  | none => exact .inl ⟨rfl, fun q mem => by simpa using List.find?_eq_none.1 h q mem⟩
  | some q => exact .inr ⟨q, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩

variable {Y s i} in
theorem check_congr {Y' : Stop I → Prop} {z : Bits Q} (same : ∀ q ∈ asked s z i, (Y q ↔ Y' q)) :
    check Y s i z = check Y' s i z := List.find?_congr fun q mem => decide_eq_decide.2 (same q mem)

variable {s i} in
theorem superposed_iff {z : Bits Q} {q : Stop I} (mem : q ∈ asked s z i) :
    q.superposed ↔ Count.superpositions i ≠ 0 := by
  rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _
  case classical.ask =>
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨nofun, fun h => (h rfl).elim⟩
  case queries =>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 mem
    exact ⟨fun _ => j.pos.ne', fun _ => rfl⟩
  all_goals exact (List.not_mem_nil mem).elim

variable {i} in
/-- Without queries in superposition, all of the state passes or none of it. -/
theorem passed_all_or_none (plain : Count.superpositions i = 0) : passed Y s i ψ = ψ ∨ passed Y s i ψ = 0 := by
  have same (z : Bits Q) : check Y s i z = check Y s i 0 := by
    rcases i with (_ | _ | _ | _) | _ | ⟨n, _⟩ | _ | _ | _
    case queries =>
      obtain rfl : n = 0 := plain
      simp only [check, asked, List.ofFn_zero]
    all_goals rfl
  cases h : check Y s i 0
  · exact .inl (funext fun z => by rw [passed, same, h]; rfl)
  · exact .inr (funext fun z => by rw [passed, same, h]; rfl)

end

/-! ## The run -/

variable [Fintype Q] [DecidableEq Q] (O : I.Oracles) (Y : Stop I → Prop) (f : State W → ℝ) (w : Stop I → ℝ)

/-- The probability of a stop at this instruction, where a stop at the query `q` has the weight `w q`. -/
def caught (s : State W) (i : Instruction I W Q) (ψ : Ket (Bits Q)) : ℝ := ∑ z, ‖ψ z‖ ^ 2 * (check Y s i z).elim 0 w

/-- The mean value of a punctured run, which is `w` at a stop and `f` at the end. -/
def punctured : List (Instruction I W Q) → State W → Ket (Bits Q) → ℝ
  | [], s, ψ => normSq ψ * f s
  | i :: l, s, ψ => caught Y w s i ψ + ∑ x, punctured l (nextState O s i x) (nextKet O s (passed Y s i ψ) i x)

/-- `Φ` is a weighted sum over finitely many points, with total weight `m`. -/
def Weighs (m : ℝ) (Φ : (α → ℝ) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (x : ι → α), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = m ∧ ∀ φ, Φ φ = ∑ i, p i * φ (x i)

theorem Weighs.zero : Weighs 0 fun _ : α → ℝ => 0 :=
  ⟨Fin 0, inferInstance, fun _ => 0, Fin.elim0, fun _ => le_rfl, by simp, by simp⟩

theorem Weighs.single {m : ℝ} (nonneg : 0 ≤ m) (a : α) : Weighs m fun φ => m * φ a :=
  ⟨Unit, inferInstance, fun _ => m, fun _ => a, fun _ => nonneg, by simp, by simp⟩

theorem Weighs.add {m m' : ℝ} {Φ Φ' : (α → ℝ) → ℝ} (h : Weighs m Φ) (h' : Weighs m' Φ') :
    Weighs (m + m') fun φ => Φ φ + Φ' φ := by
  obtain ⟨ι, _, p, x, nonneg, rfl, sum⟩ := h
  obtain ⟨ι', _, p', x', nonneg', rfl, sum'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, p ⧺ p', x ⧺ x', Sum.rec nonneg nonneg', Fintype.sum_sum_type _,
    fun φ => by simp only [Fintype.sum_sum_type, elim_inl, elim_inr, sum, sum']⟩

theorem Weighs.sum (t : Finset β) {m : β → ℝ} {Φ : β → (α → ℝ) → ℝ} (h : ∀ b, Weighs (m b) (Φ b)) :
    Weighs (∑ b ∈ t, m b) fun φ => ∑ b ∈ t, Φ b φ := by
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Weighs.zero
  | insert b t new ih => simpa only [Finset.sum_insert new] using (h b).add ih

variable (l : List (Instruction I W Q)) (s : State W) (ψ : Ket (Bits Q))

/-- The probabilities of the ends and of the stops add up to the squared length of the state. -/
theorem weighs_punctured :
    Weighs (normSq ψ) fun φ : State W ⊕ Stop I → ℝ => punctured O Y (φ ∘ inl) (φ ∘ inr) l s ψ := by
  induction l generalizing s ψ with
  | nil => exact .single (normSq_nonneg ψ) (inl s)
  | cons i l ih =>
    have stop (z) : Weighs (‖ψ z‖ ^ 2 - ‖passed Y s i ψ z‖ ^ 2)
        fun φ : State W ⊕ Stop I → ℝ => ‖ψ z‖ ^ 2 * (check Y s i z).elim 0 (φ ∘ inr) := by
      unfold passed
      cases check Y s i z with
      | none => simpa using Weighs.zero
      | some q => simpa using Weighs.single (sq_nonneg ‖ψ z‖) (inr q : State W ⊕ Stop I)
    have all := (Weighs.sum .univ stop).add
      (.sum .univ fun x => ih (nextState O s i x) (nextKet O s (passed Y s i ψ) i x))
    rwa [sum_normSq_nextKet, Finset.sum_sub_distrib, normSq, sub_add_cancel] at all

@[simp] theorem punctured_zero : punctured O Y f w l s 0 = 0 := by
  obtain ⟨ι, _, p, x, nonneg, total, sum⟩ := weighs_punctured O Y l s 0
  rw [normSq_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ => nonneg i] at total
  exact (sum (f ⧺ w)).trans (Finset.sum_eq_zero fun i mem => by rw [total i mem, zero_mul])

variable {f w} in
theorem punctured_nonneg (hf : ∀ s, 0 ≤ f s) (hw : ∀ q, 0 ≤ w q) : 0 ≤ punctured O Y f w l s ψ := by
  obtain ⟨ι, _, p, x, nonneg, -, sum⟩ := weighs_punctured O Y l s ψ
  refine le_of_le_of_eq (Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) ?_) (sum (f ⧺ w)).symm
  cases x i
  exacts [hf _, hw _]

variable {w} in
theorem caught_nonneg (hw : ∀ q, 0 ≤ w q) (i : Instruction I W Q) : 0 ≤ caught Y w s i ψ :=
  Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (by cases check Y s i z; exacts [le_rfl, hw _])

variable {O} in
/-- The punctured run never reads the oracles inside `Y`. -/
theorem punctured_congr {O' : I.Oracles} {Y : QuerySet I} (agree : ∀ k q, ¬ Y k q → O' k q = O k q) :
    punctured O' Y.Has f w l s ψ = punctured O Y.Has f w l s ψ := by
  induction l generalizing s ψ with
  | nil => rfl
  | cons i l ih =>
    simp only [punctured, ih]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rcases i with (_ | _ | _ | ⟨k, query, answer⟩) | _ | ⟨n, registers⟩ | _ | _ | _
    case classical.ask =>
      by_cases hit : Y k (s.wires ∘ query)
      · have none : passed Y.Has s (.classical (.ask k query answer)) ψ = 0 :=
          funext fun z => by simp [passed, check, asked, hit]
        simp only [nextKet, none, punctured_zero]
      · simp only [nextKet, nextState, Step.run, agree _ _ hit]
    case queries =>
      refine congrArg (punctured O Y.Has f w l s) (funext fun z => ?_)
      have same (H) : check Y.Has s (.queries n registers) (answered H registers z) =
          check Y.Has s (.queries n registers) z := by simp only [check, asked, queryInput_answered]
      simp only [nextKet, applyQueries_apply, passed, same]
      obtain ⟨-, outside⟩ | ⟨q, -, -, stop⟩ := check_cases Y.Has s (.queries n registers) z
      · simp only [answered, fun j => agree I.hash (queryInput registers z j) (outside _ (List.mem_ofFn.2 ⟨j, rfl⟩))]
      · rw [stop]
        rfl
    all_goals rfl

end Punctured

open Punctured
variable (E : QuantumProgram I In Out) (O : I.Oracles) (Y : QuerySet I) (x : Bits In)

/-- The distribution of the final state of the punctured run, or of its stop. -/
def Punctured.result : Law (State (In ⊕ E.Wire) ⊕ Stop I) where
  ex φ := punctured O Y.Has (φ ∘ inl) (φ ∘ inr) E.instructions (.start x) zeroState
  isAverage := by
    have weighs := weighs_punctured O Y.Has E.instructions (.start x) zeroState
    rwa [normSq_zeroState] at weighs

/-- **The punctured run** of the program `E` on the input `x`: the query at which it stops, if it does. -/
def puncturedRun : Law (Option (Stop I)) := (result E O Y x).map getRight?

/-- The probability that it stops at a query with the property `F`. -/
def stopsAt (F : Stop I → Prop) : ℝ := (puncturedRun E O Y x).pr fun stop => ∃ q ∈ stop, F q

theorem stopsAt_nonneg (F) : 0 ≤ stopsAt E O Y x F := Law.pr_nonneg ..

theorem stopsAt_eq (F : Stop I → Prop) [DecidablePred F] : stopsAt E O Y x F =
    punctured O Y.Has (fun _ => 0) (fun q => if F q then 1 else 0) E.instructions (.start x) zeroState := by
  refine congrArg₂ (fun f w => punctured O Y.Has f w E.instructions (.start x) zeroState)
    (funext fun s => ?_) (funext fun q => ?_)
  · simp
  · by_cases h : F q <;> simp [h]

/-- The run stops only inside `Y`. -/
theorem stopsAt_congr {F F' : Stop I → Prop} (same : ∀ q, Y.Has q → (F q ↔ F' q)) :
    stopsAt E O Y x F = stopsAt E O Y x F' := by
  rw [stopsAt_eq, stopsAt_eq]
  generalize State.start x = s, (zeroState : Ket (Bits E.Qubit)) = ψ
  induction E.instructions generalizing s ψ with
  | nil => rfl
  | cons i l ih =>
    simp only [punctured, ih]
    refine congrArg (· + _) (Finset.sum_congr rfl fun z _ => ?_)
    obtain ⟨stop, -⟩ | ⟨q, -, inside, stop⟩ := check_cases Y.Has s i z
    · simp only [stop, Option.elim_none]
    · simp only [stop, Option.elim_some, same q inside]

end EitherKEM
