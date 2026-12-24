import EKEX.Processor.Plays
import EKEX.Memory.Examples
import Shared.Quantum.Circuits.Phases

/-! # Cells that are out of reach are as good as overwritten

A session overwrites qubits, which may be entangled with the rest of the processor. With banks, those qubits stay where they are, but no address
leads to them any more. So their values label branches that never interfere, just as if they had been measured. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
open scoped Kronecker
variable {G : EKEX.GateSet} {n k : ℕ} {In S S' O B : Type} [Bits In] [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype O] [Fintype B]

/-- A measurement that does not see the branch acts on each branch by itself. -/
theorem measureThen_branches {emb : B → S → S'} {outcome : S → O} {outcome' : S' → O} {f : S → S} {f' : S' → S'} {next : O → Ket S → ℝ}
    {next' : O → Ket S' → ℝ} {ψ : B → Ket S} (same : ∀ b s, outcome' (emb b s) = outcome s ∧ f' (emb b s) = emb b (f s))
    (later : ∀ o (ψ : B → Ket S), next' o (∑ b, basisMap (emb b) *ᵥ ψ b) = ∑ b, next o (ψ b)) :
    measureThen outcome' f' (∑ b, basisMap (emb b) *ᵥ ψ b) next' = ∑ b, measureThen outcome f (ψ b) next := by
  unfold measureThen
  rw [Finset.sum_comm]
  simp only [← later, mulVec_sum, proj_push, push_push, same]

theorem first_branches {R : Type} [Fintype R] [DecidableEq R] (U : Op R) (emb : B → S → S') (ψ : B → Ket (R × S)) :
    (U ⊗ₖ (1 : Op S')) *ᵥ ∑ b, basisMap (Prod.map id (emb b)) *ᵥ ψ b = ∑ b, basisMap (Prod.map id (emb b)) *ᵥ (U ⊗ₖ (1 : Op S)) *ᵥ ψ b := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun b _ => on_basis (fun ⟨z, s⟩ => by simp only [basisMap_mulVec_ket, Prod.map_apply, first_ket, push_push, id]) _

variable (E : QuantumProcessor G k In) (addressing : Addressing) (H : Hash) (present : Fin n × Fin E.cells → Bool)

/-- The processor, with its sessions in banks. -/
def banked (time : ℕ) (starts : Starts n k) (Ψ : Ket (E.Registers × Store k (Fin n × Fin E.cells))) : ℝ :=
  match time with
  | 0 => outcomeProb Ψ (·.1 E.output)
  | t + 1 => measureThen (masked E.scratch ·.1) (Prod.map (masked (!E.scratch ·)) id) ((E.step.op ⊗ₖ 1) *ᵥ Ψ) fun z Ψ =>
    let finish (starts : Starts n k) (Ψ : Ket (E.Registers × Store k (Fin n × Fin E.cells))) :=
      banked (E.timeLeft t z) starts (if E.queries t z then (onWires E.hash (xorOracle H) ⊗ₖ 1) *ᵥ Ψ else Ψ)
    if z E.session then finish (enter starts (z ∘ E.start)) Ψ
    else measureThen (fun s => addressing.outcome (addressOf E.port s.1)) (accessVia E.port (home present starts)) Ψ fun _ => finish starts
termination_by time
decreasing_by all_goals exact Nat.lt_succ_of_le Processor.timeLeft_le

theorem eq_extend {A X : Type} {place : A → X} (inj : Injective place) {m : A → Cell} {rest store : X → Cell} (inside : store ∘ place = m)
    (outside : ∀ x, (∀ a, place a ≠ x) → store x = rest x) : store = extend place m rest := funext fun x => by
  by_cases h : ∃ a, place a = x
  · obtain ⟨a, rfl⟩ := h
    rw [inj.extend_apply, ← inside]; rfl
  · rw [extend_apply' _ _ _ h, outside x (not_exists.1 h)]

section
variable {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] {place place' : Address k → X} {rest : B → X → Cell}

/-- Branch `b` has the state `ψ b`. The address `a` has its cell at `place a`, and the cells that are out of reach hold `rest b`. -/
def branches (place : Address k → X) (rest : B → X → Cell) (ψ : B → Ket (R × Memory k)) : Ket (R × (X → Cell)) :=
  ∑ b, basisMap (Prod.map id (extend place · (rest b))) *ᵥ ψ b

/-- Those cells tell the branches apart. -/
def Apart (place : Address k → X) (rest : B → X → Cell) : Prop := ∀ b b', (∀ x, (∀ a, place a ≠ x) → rest b x = rest b' x) → b = b'

theorem extend_outside {A X : Type} {place : A → X} (m : A → Cell) (rest : X → Cell) (x : X) (h : ∀ a, place a ≠ x) : extend place m rest x = rest x :=
  extend_apply' _ _ _ (not_exists.2 h)

theorem Apart.outcomeProb_eq (apart : Apart place rest) (inj : Injective place) (ψ : B → Ket (R × Memory k)) (F : R → Prop) :
    outcomeProb (branches place rest ψ) (F ·.1) = ∑ b, outcomeProb (ψ b) (F ·.1) := by
  have := RAM.outcomeProb_renamed (fun y : B × R × Memory k => Prod.map id (extend place · (rest y.1)) y.2) (fun y => ψ y.1 y.2)
    (fun ⟨b, z, m⟩ ⟨b', z', m'⟩ _ _ e => by
      obtain ⟨rfl, same⟩ : z = z' ∧ extend place m (rest b) = extend place m' (rest b') := Prod.ext_iff.1 e
      rw [apart b b' fun x h => by simpa only [extend_outside _ _ x h] using congrFun same x,
        show m = m' by simpa only [extend_comp inj] using congrArg (· ∘ place) same]) (F ·.1)
  rw [Fintype.sum_prod_type, outcomeProb_eq_sum_fst (ι := B)] at this
  simp only [branches, RAM.basisMap_mulVec_eq]
  exact this

/-- **Writing a session.** The addresses that are written move to cells that hold the new values. Each branch splits by the old values. -/
theorem Apart.split (apart : Apart place rest) (inj : Injective place) (inj' : Injective place') (new : Address k → Option Cell)
    (moves : ∀ b a, new a = none ∧ place' a = place a ∨ new a = some (rest b (place' a)) ∧ ∀ a', place a' ≠ place' a) (ψ : B → Ket (R × Memory k)) :
    ∃ rest' : B × ({a // (new a).isSome} → Cell) → X → Cell, Apart place' rest' ∧ (∀ b x, (∀ a, place a ≠ x) → rest' b x = rest b.1 x) ∧
      branches place rest ψ = branches place' rest' fun b => basisMap (Prod.map id fun m a => (new a).getD (m a)) *ᵥ
        proj (fun state : R × Memory k => (fun a : {a // (new a).isSome} => state.2 a) = b.2) *ᵥ ψ b.1 := by
  refine ⟨fun b => extend place (extend Subtype.val b.2 default) (rest b.1), fun ⟨b, o⟩ ⟨b', o'⟩ agree => ?_, fun _ => extend_outside _ _, ?_⟩
  · refine Prod.ext (apart _ _ fun x h => ?_) (funext fun a => ?_)
    · by_cases reached : ∃ a, place' a = x
      · obtain ⟨a, rfl⟩ := reached
        have value (b) := ((moves b a).resolve_left fun e => h a e.2.symm).1
        exact Option.some_injective _ ((value b).symm.trans (value b'))
      · simpa only [extend_outside _ _ x h] using agree x (not_exists.1 reached)
    · have := agree (place a) fun a' e => (moves b a').elim (fun h => by cases inj (h.2.symm.trans e); simpa [h.1] using a.2) fun h => h.2 a e.symm
      simpa only [inj.extend_apply, Subtype.val_injective.extend_apply] using this
  rw [branches, branches, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [push_push]
  simp only [RAM.basisMap_mulVec_eq]
  rw [Finset.sum_comm]
  simp only [proj_mulVec, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun ⟨y, m⟩ _ => congrArg (fun store => ψ b (y, m) • ket (y, store)) (eq_extend inj' (funext fun a => ?_) fun x h => ?_)
  · rcases moves b a with ⟨e, same⟩ | ⟨e, outside⟩
    · simp [e, same, inj.extend_apply]
    · simp [e, extend_outside _ _ _ outside]
  by_cases used : ∃ a, place a = x
  · obtain ⟨a, rfl⟩ := used
    simp only [inj.extend_apply]
    exact (Subtype.val_injective.extend_apply (fun a : {a // (new a).isSome} => m a) default
      ⟨a, by rw [((moves b a).resolve_left fun e => h a e.2).1]; rfl⟩).symm
  · simp only [extend_apply' _ _ _ used]

end

/-- **The banks change nothing.** -/
theorem banked_eq (deliver : ℕ → Bool → Delivery E.cells) (time asked : ℕ) (starts : Starts n k) (rest : B → Store k (Fin n × Fin E.cells))
    (ready : ∀ b, Ready deliver present time asked starts (rest b)) (apart : Apart (home present starts) rest) (ψ : B → E.State) :
    banked E addressing H present time starts (branches (home present starts) rest ψ) = ∑ b, E.run addressing H deliver time asked (ψ b) := by
  induction time using Nat.strong_induction_on generalizing B asked starts with | _ time ih => ?_
  rcases time with _ | t <;> rw [banked] <;> simp only [QuantumProcessor.run, QuantumProcessor.compute, onRegisters_eq]
  · exact apart.outcomeProb_eq home_injective ψ (· E.output)
  generalize onWires E.hash (xorOracle H) = query
  have finish {B : Type} [Fintype B] (z : E.Registers) {asked starts} {rest : B → Store k (Fin n × Fin E.cells)}
      (ready : ∀ b, Ready deliver present t asked starts (rest b)) (apart : Apart (home present starts) rest) (ψ : B → E.State) :
      banked E addressing H present (E.timeLeft t z) starts
          (if E.queries t z then (query ⊗ₖ 1) *ᵥ branches (home present starts) rest ψ else branches (home present starts) rest ψ) =
        ∑ b, E.run addressing H deliver (E.timeLeft t z) asked (if E.queries t z then (query ⊗ₖ 1) *ᵥ ψ b else ψ b) := by
    rw [← ih _ (Nat.lt_succ_of_le Processor.timeLeft_le) asked starts rest (fun b => (ready b).mono Processor.timeLeft_le) apart]
    cases E.queries t z <;> simp only [Bool.false_eq_true, ite_false, ite_true, branches, first_branches]
  rw [branches, first_branches]
  refine measureThen_branches (fun _ _ => ⟨rfl, rfl⟩) fun z ψ => ?_
  cases z E.session <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · unfold QuantumProcessor.access
    refine measureThen_branches (fun b ⟨y, m⟩ => ⟨rfl, ?_⟩) fun _ => finish z (fun b => (ready b).mono t.le_succ) apart
    have view := accessAt_comp E.port y (home_injective (present := present) (starts := starts)) (extend (home present starts) m (rest b))
    rw [extend_comp home_injective] at view
    rw [view]
    exact Prod.ext rfl (eq_extend home_injective rfl fun x h => (accessVia_elsewhere _ _ _ x h).trans (extend_outside _ _ x h))
  · obtain ⟨rest', apart', kept, same⟩ := apart.split home_injective home_injective _ (fun b => (ready b).moves (z E.alice) (z ∘ E.start)) ψ
    rw [← branches, same, finish z (fun b => ((ready b.1).congr (kept b)).next _) apart', Fintype.sum_prod_type]
    unfold QuantumProcessor.receive measureThen Delivery.write
    with_reducible rfl

/-! ## No probability is lost -/

/-- If no two basis states with the same outcome are merged, the outcomes add up to what one would see without measuring. -/
theorem measureThen_outcomeProb {outcome : S → O} {f : S → S} (ψ : Ket S) (F : S → Prop)
    (apart : ∀ s s', outcome s = outcome s' → f s = f s' → s = s') :
    (measureThen outcome f ψ fun _ φ => outcomeProb φ F) = outcomeProb ψ fun s => F (f s) := by
  classical
  have each (o) : outcomeProb (basisMap f *ᵥ proj (outcome · = o) *ᵥ ψ) F = outcomeProb (proj (fun s => F (f s)) *ᵥ ψ) (outcome · = o) := by
    rw [RAM.basisMap_mulVec_eq, RAM.outcomeProb_renamed _ _ fun s s' h h' => apart s s' ?_]
    · simp only [outcomeProb_eq_normSq, mulVec_mulVec, proj_mul_proj, and_comm]
    rw [proj_mulVec, Ne, ite_eq_right_iff, Classical.not_imp] at h h'
    exact h.1.trans h'.1.symm
  simp only [measureThen, each, sum_outcomeProb]
  exact (outcomeProb_eq_normSq _ _).symm

theorem compute_outcomeProb (ψ : E.State) (F : E.Registers × Memory k → Prop) :
    (E.compute ψ fun _ φ => outcomeProb φ F) = outcomeProb (onRegisters E.step.op ψ) fun s => F (masked (!E.scratch ·) s.1, s.2) := by
  refine measureThen_outcomeProb _ F fun s s' e e' => Prod.ext (funext fun w => ?_) (Prod.ext_iff.1 e').2
  have both := And.intro (congrFun e w) (congrFun (congrArg Prod.fst e') w)
  cases h : E.scratch w <;> simpa [masked, h] using both

theorem receive_outcomeProb (d : Delivery E.cells) (start : Address k) (ψ : E.State) (F : E.Registers × Memory k → Prop) :
    E.receive d start ψ (outcomeProb · F) = outcomeProb ψ fun s => F (s.1, d.write start s.2) := by
  unfold QuantumProcessor.receive
  refine measureThen_outcomeProb ψ F fun s s' e e' => Prod.ext (Prod.ext_iff.1 e').1 (funext fun a => ?_)
  cases h : d.cell start a
  · simpa [Delivery.write, h] using congrFun (congrArg Prod.snd e') a
  · exact congrFun e ⟨a, by rw [h]; rfl⟩

theorem access_outcomeProb (ψ : E.State) (F : E.Registers × Memory k → Prop) :
    E.access addressing ψ (outcomeProb · F) = outcomeProb ψ fun s => F (accessAt E.port s) := by
  unfold QuantumProcessor.access
  exact measureThen_outcomeProb ψ F fun _ _ _ e => (accessAt_involutive _).injective e

/-- The processor's result is a probability. -/
theorem run_mem (deliver : ℕ → Bool → Delivery E.cells) (time asked : ℕ) (ψ : Ket (E.Registers × Memory k)) :
    0 ≤ E.run addressing H deliver time asked ψ ∧ E.run addressing H deliver time asked ψ ≤ normSq ψ := by
  have measured {O : Type} [Fintype O] {outcome : E.Registers × Memory k → O} {f} {next : O → _ → ℝ} {ψ}
      (total : (measureThen outcome f ψ fun _ φ => outcomeProb φ fun _ => True) = outcomeProb ψ fun _ => True)
      (later : ∀ o ψ, 0 ≤ next o ψ ∧ next o ψ ≤ normSq ψ) : 0 ≤ measureThen outcome f ψ next ∧ measureThen outcome f ψ next ≤ normSq ψ := by
    simp only [outcomeProb_true] at total
    exact ⟨Finset.sum_nonneg fun _ _ => (later _ _).1, (Finset.sum_le_sum fun o _ => (later _ _).2).trans_eq total⟩
  have keeps {U : Op E.Registers} (h : IsUnitary U) (ψ : Ket (E.Registers × Memory k)) : normSq (onRegisters U ψ) = normSq ψ := by
    rw [normSq_eq_sum_snd, normSq_eq_sum_snd]; exact Finset.sum_congr rfl fun m _ => h.normSq_mulVec fun z => ψ (z, m)
  induction time using Nat.strong_induction_on generalizing asked ψ with | _ time ih => ?_
  rcases time with _ | t <;> rw [QuantumProcessor.run]
  · exact ⟨outcomeProb_nonneg _ _, outcomeProb_le_normSq _ _⟩
  have query := keeps (IsIsometry.onWires (isUnitary_xorOracle H) E.hash)
  generalize onWires E.hash (xorOracle H) = U at query ⊢
  have finish (z asked ψ) := ih (E.timeLeft t z) (Nat.lt_succ_of_le Processor.timeLeft_le) asked (if E.queries t z then onRegisters U ψ else ψ)
  simp only [apply_ite normSq, query, ite_self] at finish
  rw [← keeps (QCircuit.isUnitary_op (fun _ h => (G.small h).2) E.step)]
  refine measured (compute_outcomeProb E ψ _) fun z ψ => ?_
  dsimp only
  by_cases new : z E.session
  · rw [ite_eq_left new]
    exact measured (receive_outcomeProb E _ _ ψ _) fun _ => finish _ _
  · rw [ite_eq_right new]
    exact measured (access_outcomeProb E addressing ψ _) fun _ => finish _ _

theorem run_zero (deliver : ℕ → Bool → Delivery E.cells) (time asked : ℕ) : E.run addressing H deliver time asked 0 = 0 :=
  le_antisymm ((run_mem E addressing H deliver time asked 0).2.trans (by simp [normSq])) (run_mem ..).1

/-- In the last step only the circuit matters, if the output is neither a scratch qubit nor in the data register. -/
theorem run_last (deliver : ℕ → Bool → Delivery E.cells) (asked : ℕ) (kept : E.scratch E.output = false) (data : ∀ i, E.port (.inr (.inr i)) ≠ E.output)
    (ψ : E.State) : E.run addressing H deliver 1 asked ψ = outcomeProb (onRegisters E.step.op ψ) (·.1 E.output) := by
  have ended (z asked) : E.run addressing H deliver (E.timeLeft 0 z) asked = (outcomeProb · (·.1 E.output)) :=
    funext fun _ => by rw [Nat.le_zero.1 Processor.timeLeft_le, QuantumProcessor.run]
  have same (s) : (accessAt E.port s).1 E.output = s.1 E.output := extend_apply' _ _ _ (not_exists.2 data)
  rw [QuantumProcessor.run]
  simp only [ended, show ∀ z, E.queries 0 z = false from fun _ => Bool.and_false _, Bool.false_eq_true, ite_false, receive_outcomeProb,
    access_outcomeProb, same, ite_self, compute_outcomeProb, masked, kept, Bool.not_false, Bool.true_and]

end EKEX.Unrolling
