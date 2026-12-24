import EitherKEM.Programs.PuncturingQubits
import EitherKEM.Queries.Punctured
/-!
# Puncturing a program that cannot stop early

A program has no jumps, so the test runs the attacker to her end in any case. It records the first check that fails on
two wires, its *status*, and ignores all later checks. What happens after that check changes neither the status nor the
total probability. So the final status has the distribution of the punctured run.
-/
noncomputable section
namespace EitherKEM.Puncturing
open Classical Sum Function ShannonKEM.KEM Shared.Quantum Punctured Reversible
open ShannonKEM (Bits)
variable {I I' : QuantumInterface} {W W' Q Q' : Type}

/-! ## Verdicts -/

/-- The result of a check. It is zero if the check passes. Otherwise its second bit says whether the stop counts. -/
abbrev Verdict : Type := Bits (Fin 2)

def verdict (stops counts : Prop) : Verdict := if stops then ![1, if counts then 1 else 0] else 0

/-- The earlier of two verdicts stands, unless it is zero. -/
def first (σ o : Verdict) : Verdict := if σ = 0 then o else σ

def weight (σ : Verdict) : ℝ := if σ 1 = 1 then 1 else 0

@[simp] theorem weight_zero : weight 0 = 0 := ite_eq_right (by decide)

/-- The verdict on several queries that are checked in turn. -/
def verdictOn (Y F : Stop I → Prop) (l : List (Stop I)) : Verdict := l.foldr (fun q => first (verdict (Y q) (F q))) 0

theorem verdictOn_spec (Y F : Stop I → Prop) (l : List (Stop I)) :
    (verdictOn Y F l = 0 ↔ l.find? (fun q => Y q) = none) ∧
      weight (verdictOn Y F l) = (l.find? fun q => Y q).elim 0 fun q => if F q then 1 else 0 := by
  have stopped (b) : (![1, b] : Verdict) ≠ 0 := fun same => one_ne_zero (congrFun same 0)
  induction l with
  | nil => exact ⟨by simp [verdictOn], weight_zero⟩
  | cons q l later =>
    rw [show verdictOn Y F (q :: l) = first (verdict (Y q) (F q)) (verdictOn Y F l) from rfl, verdict, first]
    by_cases inside : Y q
    · rw [ite_eq_left inside, ite_eq_right (stopped _), List.find?_cons_of_pos (by simpa)]
      exact ⟨iff_of_false (stopped _) nofun, by by_cases counts : F q <;> simp [weight, counts]⟩
    · rwa [ite_eq_right inside, ite_eq_left rfl, List.find?_cons_of_neg (by simpa)]

variable [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']

/-- The value of the rest of the run, given the status. It is `K` if the run has not stopped. -/
def resume (K : Ket (Bits Q) → ℝ) (σ : Verdict) (ψ : Ket (Bits Q)) : ℝ := if σ = 0 then K ψ else normSq ψ * weight σ

/-- The value of a run that begins by measuring the verdict `v`. -/
def checked (v : Bits Q → Verdict) (K : Ket (Bits Q) → ℝ) (ψ : Ket (Bits Q)) : ℝ :=
  ∑ z, ‖ψ z‖ ^ 2 * weight (v z) + K (part v 0 ψ)

theorem sum_normSq_part (v : Bits Q → Verdict) (g : Verdict → ℝ) (ψ : Ket (Bits Q)) :
    ∑ o, normSq (part v o ψ) * g o = ∑ z, ‖ψ z‖ ^ 2 * g (v z) := by
  simp only [normSq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (v z) (fun o _ other => by simp [part, other.symm]) (by simp), part, ite_eq_left rfl]

theorem sum_resume (v : Bits Q → Verdict) (K : Ket (Bits Q) → ℝ) (σ : Verdict) (ψ : Ket (Bits Q)) :
    ∑ o, resume K (first σ o) (part v o ψ) = resume (checked v K) σ ψ := by
  by_cases running : σ = 0
  · have split (o φ) : resume K o φ = normSq φ * weight o + if o = 0 then K φ else 0 := by
      by_cases passes : o = 0 <;> simp [resume, passes]
    rw [resume, ite_eq_left running]
    simp only [first, ite_eq_left running, split, Finset.sum_add_distrib, sum_normSq_part, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, checked]
  · simp only [first, resume, ite_eq_right running]
    rw [sum_normSq_part v fun _ => weight σ, normSq, Finset.sum_mul]

/-- Two checks in a row are one check. -/
theorem checked_checked (v v' : Bits Q → Verdict) (K : Ket (Bits Q) → ℝ) :
    checked v (checked v' K) = checked (fun z => first (v z) (v' z)) K := by
  funext ψ
  rw [checked, checked, checked, ← add_assoc, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + K ·) (Finset.sum_congr rfl fun z _ => ?_) (funext fun z => ?_) <;>
    by_cases passes : v z = 0 <;> simp [part, first, passes]

/-! ## The checks -/

/-- What is fixed during a run of the test: the place of the attacker, the test's oracles, its result as a function of
its final state, and what it means for the test to be in working order with a given status. -/
structure Setting (I' : QuantumInterface) (W W' Q Q' : Type) extends Placement W W' Q Q' where
  oracles : I'.Oracles
  result : State W' → ℝ
  Status : Verdict → State W' → Prop

namespace Setting
variable (R : Setting I' W W' Q Q')

/-- The value of some instructions, when the attacker's qubits are in the state `ψ` and the others are zero. -/
abbrev value (l : List (Instruction I' W' Q')) (s : State W') (ψ : Ket (Bits Q)) : ℝ :=
  mean R.oracles R.result l s (beside R.qubit (blank R.qubit) ψ)

/-- These instructions keep the verdict if the run has stopped, and otherwise have the value `K`. -/
def Continues (l : List (Instruction I' W' Q')) (K : State W → Ket (Bits Q) → ℝ) : Prop :=
  ∀ σ s ψ, R.Status σ s → R.value l s ψ = resume (K (R.pull s)) σ ψ

/-- These instructions measure the verdict `v` and record it. -/
def Checks (l : List (Instruction I' W' Q')) (v : State W → Bits Q → Verdict) : Prop :=
  ∀ rest K, R.Continues rest K → R.Continues (l ++ rest) fun s => checked (v s) (K s)

variable {R} {l l' : List (Instruction I' W' Q')}

/-- A check of a query in superposition. -/
theorem checks_of_measurement {v : Bits Q → Verdict} (h : ∀ σ s, R.Status σ s → ∃ next : Verdict → State W',
    (∀ o, R.Status (first σ o) (next o) ∧ R.pull (next o) = R.pull s) ∧
    ∀ rest ψ, R.value (l ++ rest) s ψ = ∑ o, R.value rest (next o) (part v o ψ)) : R.Checks l fun _ => v := by
  intro rest K later σ s ψ status
  obtain ⟨next, recorded, measures⟩ := h σ s status
  rw [measures, ← sum_resume]
  exact Finset.sum_congr rfl fun o _ => by rw [later _ _ _ (recorded o).1, (recorded o).2]

/-- A check of a classical query. -/
theorem checks_of_steps {v : State W → Verdict} (h : ∀ σ s, R.Status σ s → ∃ s',
    (R.Status (first σ (v (R.pull s))) s' ∧ R.pull s' = R.pull s) ∧
    ∀ rest ψ, R.value (l ++ rest) s ψ = R.value rest s' ψ) :
    R.Checks l fun s _ => v s := by
  intro rest K later σ s ψ status
  obtain ⟨s', ⟨recorded, same⟩, runs⟩ := h σ s status
  rw [runs, later _ _ _ recorded, same, ← sum_resume]
  refine ((Finset.sum_eq_single (v (R.pull s)) (fun o _ other => ?_) fun h => (h (Finset.mem_univ _)).elim).trans
    (congrArg (resume _ _) (funext fun _ => ite_eq_left rfl))).symm
  rw [show part (fun _ => v (R.pull s)) o ψ = 0 from funext fun _ => ite_eq_right other.symm]
  by_cases running : first σ o = 0
  · obtain rfl : σ = 0 := by_contra fun stopped => stopped ((ite_eq_right stopped).symm.trans running)
    rw [running, ← later 0 s 0 status]
    exact (congrArg _ (funext fun _ => zero_mul _)).trans (mean_zero ..)
  · simp [resume, running]

theorem checks_nil : R.Checks [] fun _ _ => 0 :=
  checks_of_steps fun σ s status => ⟨s, ⟨by by_cases running : σ = 0 <;> simp_all [first], rfl⟩, fun _ _ => rfl⟩

theorem Checks.append {v v' : State W → Bits Q → Verdict} (h : R.Checks l v) (h' : R.Checks l' v') :
    R.Checks (l ++ l') fun s z => first (v s z) (v' s z) := fun rest K later => by
  simpa only [List.append_assoc, checked_checked] using h _ _ (h' rest K later)

end Setting

/-! ## The attacker's instructions -/

/-- An instruction in its new place, unless it is a query. -/
def moved (p : Placement W W' Q Q') : Instruction I W Q → Option (Instruction I' W' Q')
  | .classical (.gate op a b c) => some (.classical (.gate op (p.wire a) (p.wire b) (p.wire c)))
  | .classical (.load m address word) => some (.classical (.load (p.memory m) (address.map p.wire) (p.wire ∘ word)))
  | .classical (.store m address word) => some (.classical (.store (p.memory m) (address.map p.wire) (word.map p.wire)))
  | .gates layer disjoint => some <| .gates (p.layer layer) <|
    List.pairwise_map.2 (disjoint.imp fun apart a b same => apart a b (p.qubit.injective same))
  | .measure n qubits outcomes => some (.measure n (p.qubit ∘ qubits) (p.wire ∘ outcomes))
  | .rename w a b => some (.rename (p.wire w) (p.qubit a) (p.qubit b))
  | .restart => some .restart
  | .classical (.ask ..) | .queries .. => none

namespace Setting
variable (R : Setting I' W W' Q Q') (l : List (Instruction I' W' Q')) (O : I.Oracles) (Y F : Stop I → Prop)

/-- These instructions have the branches of the attacker's instruction `i` with the oracles `O`, and keep the status. -/
def Performs (i : Instruction I W Q) : Prop :=
  ∀ σ rest (K : State W → Ket (Bits Q) → ℝ), (∀ s ψ, R.Status σ s → R.value rest s ψ = K (R.pull s) ψ) →
    ∀ s ψ, R.Status σ s → R.value (l ++ rest) s ψ = ∑ x, K (nextState O (R.pull s) i x) (nextKet O (R.pull s) ψ i x)

/-- These instructions simulate the run of `program` that is punctured at `Y`, and count its stops in `F`. -/
def Simulates (program : List (Instruction I W Q)) : Prop :=
  R.Continues l (punctured O Y (fun _ => 0) (fun q => if F q then 1 else 0) program)

variable {R l O Y F} {l' rest : List (Instruction I' W' Q')} {i : Instruction I W Q}

theorem performs_moved (stable : ∀ σ s s', R.Status σ s → R.SameOutside s s' → R.Status σ s')
    {i' : Instruction I' W' Q'} (same : moved R.toPlacement i = some i') : R.Performs [i'] O i := by
  intro σ rest K later s ψ status
  have outside := isOutside_blank R.qubit
  have write {ι : Type} (v : ι → W) (x : Bits ι) (ψ : Ket (Bits Q)) :=
    (later _ ψ (stable σ s _ status (R.sameOutside_write s v x))).trans (congrArg (K · ψ) (R.pull_write s v x))
  have single {a b : ℝ} (same : a = b) : a = ∑ _x : Bits (Fin 0), b := same.trans (sum_one_outcome b).symm
  cases i with
  | classical step =>
    refine single (b := K (step.run O (R.pull s)) ψ) ?_
    cases step <;> cases same
    case gate.refl op a b c => exact write (fun _ : Unit => c) _ ψ
    case load.refl m address _ word =>
      refine (write word _ ψ).trans ?_
      simp only [List.map_map]
      rfl
    case store.refl m address word =>
      refine (later ((Step.store (R.memory m) (address.map R.wire) (word.map R.wire)).run R.oracles s) ψ
        (stable σ s _ status ⟨fun _ _ => rfl, fun a other => ?_⟩)).trans
        (congrArg (K · ψ) (congrArg (State.mk _) (funext fun a => ?_)))
      · exact update_of_ne (fun same => other m (congrArg Prod.fst same).symm) ..
      · simp [Step.run, Placement.pull, update_apply, Prod.ext_iff]
  | gates layer =>
    cases same
    exact single (b := K (R.pull s) (applyGates (R.pull s).wires layer ψ))
      ((congrArg (mean R.oracles R.result rest s) (R.layer_beside outside s layer ψ)).trans (later s _ status))
  | queries => cases same
  | measure n qubits outcomes =>
    cases same
    exact Finset.sum_congr rfl fun x _ =>
      (congrArg (mean R.oracles R.result rest _) (collapse_beside qubits x ψ)).trans (write outcomes x _)
  | rename w a b =>
    cases same
    refine single (Eq.trans (congrArg (mean R.oracles R.result rest s) ?_)
      (later s (applyRename (s.wires (R.wire w)) a b ψ) status))
    by_cases lit : s.wires (R.wire w) = 1
    · exact (ite_eq_left lit).trans ((swap_beside outside a b ψ).trans (congrArg _ (ite_eq_left lit).symm))
    · exact (ite_eq_right lit).trans (congrArg _ (ite_eq_right lit).symm)
  | restart =>
    cases same
    refine single (Eq.trans ?_ (later s (((‖ψ‖₂ : ℝ) : ℂ) • zeroState) status))
    have scaled (c : ℂ) : beside R.qubit (blank R.qubit) (c • zeroState) = c • zeroState := by
      rw [← beside_zeroState R.qubit]
      exact funext fun _ => mul_assoc ..
    rw [value, value, scaled, mean_smul, norm_length_sq, ← normSq_beside R.qubit ψ]
    rfl

/-- At the end, the test reports its status. -/
theorem simulates_nil (reports : ∀ σ s, R.Status σ s → R.result s = weight σ) : R.Simulates [] O Y F [] := by
  intro σ s ψ status
  rw [value, mean_nil, normSq_beside, reports σ s status]
  by_cases running : σ = 0 <;> simp [resume, punctured, running]

/-- **One step of the test** checks the queries of an instruction, and then performs it whatever the verdict. -/
theorem Simulates.cons {program : List (Instruction I W Q)}
    (checks : R.Checks l fun s z => verdictOn Y F (asked s z i)) (performs : R.Performs l' O i)
    (later : R.Simulates rest O Y F program) : R.Simulates (l ++ (l' ++ rest)) O Y F (i :: program) := by
  have branches : R.Continues (l' ++ rest) fun s ψ =>
      ∑ x, punctured O Y (fun _ => 0) (fun q => if F q then 1 else 0) program
        (nextState O s i x) (nextKet O s ψ i x) := by
    intro σ s ψ status
    rw [performs σ rest (fun s => resume (punctured O Y _ _ program s) σ) (later σ) s ψ status]
    by_cases running : σ = 0
    · simp only [resume, ite_eq_left running]
    · simp only [resume, ite_eq_right running, ← Finset.sum_mul, sum_normSq_nextKet]
  refine fun σ s ψ status => (checks _ _ branches σ s ψ status).trans (congrArg (resume · σ ψ) (funext fun φ => ?_))
  have passes : part (fun z => verdictOn Y F (asked (R.pull s) z i)) 0 φ = passed Y (R.pull s) i φ := funext fun z => by
    simp only [part, passed, check, (verdictOn_spec ..).1]
    cases List.find? .. <;> simp
  simp only [checked, passes, (verdictOn_spec ..).2, punctured, caught, check]

end Setting
end EitherKEM.Puncturing
