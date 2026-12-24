import ShannonKEM.Definitions.QuantumPrograms
/-!
# Running one program inside another

A program can be given some of the wires, memories and qubits of a larger one, and each of its
queries can be replaced by a subroutine. If the subroutines do what the queries did, the program does
not notice (`Translation.mean_eq`).
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum Function Shared.Quantum
variable {I I' : QuantumInterface} {W W' Q Q' ι γ In Out : Type}

theorem extend_comp_embedding (e : Q ↪ Q') (v : ι → Q) (x : ι → γ) (z : Q' → γ) :
    extend (e ∘ v) x z ∘ e = extend v x (z ∘ e) := by
  funext a
  have same (p q : ι → Prop) (h : p = q) :
      @dite _ (∃ i, p i) (propDecidable _) (fun h => x (Classical.choose h)) (fun _ => z (e a)) =
      @dite _ (∃ i, q i) (propDecidable _) (fun h => x (Classical.choose h)) (fun _ => z (e a)) := by
    subst h; rfl
  exact same (fun i => e (v i) = e a) (fun i => v i = a)
    (funext fun i => propext (e.apply_eq_iff_eq _ _))

theorem extend_outside {v : ι → Q} (x : ι → γ) (z : Q → γ) {q : Q} (h : ∀ i, v i ≠ q) :
    extend v x z q = z q := extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi

/-! ## More qubits -/

/-- The state `ψ` on the qubits `e`, beside the state `α` of the others. -/
def beside (e : Q ↪ Q') (α : Ket (Bits Q')) (ψ : Ket (Bits Q)) : Ket (Bits Q') :=
  fun z => ψ (z ∘ e) * α z

/-- `α` is a state of the qubits outside `e`. -/
def IsOutside (e : Q ↪ Q') (α : Ket (Bits Q')) : Prop :=
  ∀ z z' : Bits Q', (∀ q, (∀ a, e a ≠ q) → z q = z' q) → α z = α z'

/-- The qubits outside `e` are in the state |0⟩. -/
def blank (e : Q ↪ Q') : Ket (Bits Q') := fun z => if ∀ q, (∀ a, e a ≠ q) → z q = 0 then 1 else 0

theorem isOutside_blank (e : Q ↪ Q') : IsOutside e (blank e) := fun _ _ h =>
  if_congr (forall_congr' fun q => forall_congr' fun hq => by rw [h q hq]) rfl rfl

theorem beside_zeroState (e : Q ↪ Q') : beside e (blank e) zeroState = zeroState := by
  funext z
  have split : z = 0 ↔ z ∘ e = 0 ∧ ∀ q, (∀ a, e a ≠ q) → z q = 0 := by
    refine ⟨fun h => h ▸ ⟨rfl, fun _ _ => rfl⟩, fun h => funext fun q => ?_⟩
    by_cases hq : ∃ a, e a = q
    · obtain ⟨a, rfl⟩ := hq
      exact congrFun h.1 a
    · exact h.2 q fun a ha => hq ⟨a, ha⟩
  unfold beside blank zeroState
  split_ifs <;> first | (exfalso; tauto) | simp

theorem normSq_beside [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] (e : Q ↪ Q')
    (ψ : Ket (Bits Q)) : normSq (beside e (blank e) ψ) = normSq ψ := by
  refine (Fintype.sum_of_injective (fun x : Bits Q => extend e x 0) (extend_injective e.injective _)
    _ _ (fun z hz => ?_) fun x => ?_).symm
  · have : blank e z = 0 := ite_eq_right fun h => hz ⟨z ∘ e, funext fun q => by
      by_cases hq : ∃ a, e a = q
      · obtain ⟨a, rfl⟩ := hq
        exact e.injective.extend_apply _ _ a
      · exact (extend_apply' _ _ _ hq).trans (h q fun a ha => hq ⟨a, ha⟩).symm⟩
    simp [beside, this]
  · have : blank e (extend e x 0) = 1 := ite_eq_left fun q hq => extend_outside _ _ hq
    simp only [beside, this, mul_one, extend_comp e.injective]

def Gate.map (e : Q ↪ Q') (g : Gate Q) : Gate Q' := { g with qubits := g.qubits.trans e }

section
variable {e : Q ↪ Q'} {α : Ket (Bits Q')}

theorem Gate.apply_beside (h : IsOutside e α) (g : Gate Q) (ψ : Ket (Bits Q)) :
    (g.map e).apply (beside e α ψ) = beside e α (g.apply ψ) := by
  funext z
  show ∑ x, g.matrix (z ∘ e ∘ g.qubits) x *
      (ψ (extend (e ∘ g.qubits) x z ∘ e) * α (extend (e ∘ g.qubits) x z)) =
    (∑ x, g.matrix (z ∘ e ∘ g.qubits) x * ψ (extend g.qubits x (z ∘ e))) * α z
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [extend_comp_embedding, h (extend (e ∘ g.qubits) x z) z fun q hq =>
    extend_outside _ _ fun _ => hq _, mul_assoc]

theorem applyQueries_beside (h : IsOutside e α) (H : Bits In → Bits Out)
    (registers : ι × (In ⊕ Out) → Q) (ψ : Ket (Bits Q)) :
    applyQueries H (e ∘ registers) (beside e α ψ) = beside e α (applyQueries H registers ψ) := by
  funext z
  have key (x : Bits (ι × (In ⊕ Out))) : beside e α ψ (z + extend (e ∘ registers) x 0) =
      ψ (z ∘ e + extend registers x 0) * α z := by
    refine congrArg₂ (fun a b => ψ (z ∘ e + a) * b) (extend_comp_embedding e registers x 0)
      (h _ _ fun q hq => ?_)
    rw [Pi.add_apply, extend_outside (v := e ∘ registers) _ _ fun _ => hq _]
    exact add_zero _
  exact key _

theorem collapse_beside (qubits : ι → Q) (x : Bits ι) (ψ : Ket (Bits Q)) :
    collapse (e ∘ qubits) x (beside e α ψ) = beside e α (collapse qubits x ψ) := by
  funext z
  by_cases hx : z ∘ e ∘ qubits = x
  · exact (ite_eq_left hx).trans (congrArg (· * α z) (ite_eq_left hx).symm)
  · exact (ite_eq_right hx).trans ((congrArg (· * α z) (ite_eq_right hx)).trans (zero_mul _)).symm

theorem swap_beside [DecidableEq Q] [DecidableEq Q'] (h : IsOutside e α) (a b : Q)
    (ψ : Ket (Bits Q)) : (fun z => beside e α ψ (z ∘ Equiv.swap (e a) (e b))) =
      beside e α fun z => ψ (z ∘ Equiv.swap a b) :=
  funext fun z => congrArg₂ (fun x y => ψ x * y)
    (funext fun q => congrArg z (e.injective.swap_apply a b q))
    (h _ _ fun _ hq => congrArg z (Equiv.swap_apply_of_ne_of_ne (hq a).symm (hq b).symm))

end

/-! ## More wires and memories -/

/-- Where a program lives inside a larger one. -/
structure Placement (W W' Q Q' : Type) where
  wire : W ↪ W'
  memory : List ℕ ↪ List ℕ := Embedding.refl _
  qubit : Q ↪ Q'

namespace Placement
variable (p : Placement W W' Q Q')

/-- The program's part of a classical state. -/
def pull (s : State W') : State W := ⟨s.wires ∘ p.wire, fun a => s.memory (p.memory a.1, a.2)⟩

/-- Two states differ only in the program's part. -/
def SameOutside (s s' : State W') : Prop :=
  (∀ w, (∀ a, p.wire a ≠ w) → s'.wires w = s.wires w) ∧
    ∀ a, (∀ m, p.memory m ≠ a.1) → s'.memory a = s.memory a

theorem pull_write (s : State W') (v : ι → W) (x : Bits ι) :
    p.pull (s.write (p.wire ∘ v) x) = (p.pull s).write v x :=
  congrArg (State.mk · _) (extend_comp_embedding p.wire v x s.wires)

theorem sameOutside_write (s : State W') (v : ι → W) (x : Bits ι) :
    p.SameOutside s (s.write (p.wire ∘ v) x) :=
  ⟨fun _ hw => extend_outside (v := p.wire ∘ v) _ _ fun _ => hw _, fun _ _ => rfl⟩

/-- A layer of gates, in its new place. -/
def layer (gates : List (List W × Gate Q)) : List (List W' × Gate Q') :=
  gates.map fun g => (g.1.map p.wire, g.2.map p.qubit)

theorem layer_beside {α : Ket (Bits Q')} (h : IsOutside p.qubit α) (s : State W')
    (gates : List (List W × Gate Q)) (ψ : Ket (Bits Q)) :
    (p.layer gates).foldl (fun ψ g => if ∀ w ∈ g.1, s.wires w = 1 then g.2.apply ψ else ψ)
        (beside p.qubit α ψ) =
      beside p.qubit α (gates.foldl
        (fun ψ g => if ∀ w ∈ g.1, (p.pull s).wires w = 1 then g.2.apply ψ else ψ) ψ) := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gates ih =>
    rw [List.foldl_cons, ← ih]
    simp only [layer, List.map_cons, List.foldl_cons]
    congr 1
    by_cases lit : ∀ w ∈ g.1, (p.pull s).wires w = 1
    · rw [ite_eq_left lit, ite_eq_left (List.forall_mem_map.2 lit), Gate.apply_beside h]
    · rw [ite_eq_right lit, ite_eq_right fun h => lit (List.forall_mem_map.1 h)]

end Placement

/-! ## Subroutines in place of queries -/

/-- A placement, and subroutines for the classical queries and for the layers of queries. -/
structure Translation (I I' : QuantumInterface) (W W' Q Q' : Type) extends Placement W W' Q Q' where
  ask : ∀ k, (I.Query k → W) → (I.Answer k ↪ W) → List (Instruction I' W' Q')
  queries : ∀ n, (Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) → List (Instruction I' W' Q')

theorem mean_steps [Fintype Q] [DecidableEq Q] (O : I.Oracles) (f : State W → ℝ)
    (steps : List (Step I.toInterface W)) (rest : List (Instruction I W Q)) (s : State W)
    (ψ : Ket (Bits Q)) :
    mean O f (steps.map .classical ++ rest) s ψ = mean O f rest (steps.foldl (Step.run O) s) ψ := by
  induction steps generalizing s with
  | nil => rfl
  | cons step steps ih => exact ih _

namespace Translation
variable (T : Translation I I' W W' Q Q')

/-- The translation of one instruction. Empty layers are dropped. -/
def instruction : Instruction I W Q → List (Instruction I' W' Q')
  | .classical (.gate op a b c) => [.classical (.gate op (T.wire a) (T.wire b) (T.wire c))]
  | .classical (.load m address word) =>
    [.classical (.load (T.memory m) (address.map T.wire) (T.wire ∘ word))]
  | .classical (.store m address word) =>
    [.classical (.store (T.memory m) (address.map T.wire) (word.map T.wire))]
  | .classical (.ask k query answer) => T.ask k query answer
  | .gates gates disjoint => if gates.length = 0 then [] else
    [.gates (T.layer gates) (List.pairwise_map.2
      (disjoint.imp fun h a b same => h a b (T.qubit.injective same)))]
  | .queries n registers => T.queries n registers
  | .measure n qubits outcomes =>
    if n = 0 then [] else [.measure n (T.qubit ∘ qubits) (T.wire ∘ outcomes)]
  | .rename w a b => [.rename (T.wire w) (T.qubit a) (T.qubit b)]
  | .restart => [.restart]

/-- The translated program behaves like the original. The subroutines and the instructions `tail`
that follow it may rely on a property `Ready` of the rest of the classical state. -/
theorem mean_eq [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] {O : I.Oracles}
    {O' : I'.Oracles} {f : State W → ℝ} {f' : State W' → ℝ} (Ready : State W' → Prop)
    (l : List (Instruction I W Q)) (tail : List (Instruction I' W' Q'))
    (stable : ∀ s s', Ready s → T.SameOutside s s' → Ready s')
    (ask : ∀ k query answer s ψ rest, Ready s → ∃ s', Ready s' ∧
      T.pull s' = (Step.ask k query answer).run O (T.pull s) ∧
      mean O' f' (T.ask k query answer ++ rest) s ψ = mean O' f' rest s' ψ)
    (queries : ∀ n registers, .queries n registers ∈ l → ∀ s ψ rest, Ready s →
      mean O' f' (T.queries n registers ++ rest) s (beside T.qubit (blank T.qubit) ψ) =
        mean O' f' rest s (beside T.qubit (blank T.qubit) (applyQueries (O I.hash) registers ψ)))
    (last : ∀ s ψ, Ready s → mean O' f' tail s ψ = normSq ψ * f (T.pull s))
    (s : State W') (ψ : Ket (Bits Q)) (ready : Ready s) :
    mean O' f' (l.flatMap T.instruction ++ tail) s (beside T.qubit (blank T.qubit) ψ) =
      mean O f l (T.pull s) ψ := by
  have outside := isOutside_blank T.qubit
  induction l generalizing s ψ with
  | nil => exact (last s _ ready).trans (by rw [normSq_beside]; rfl)
  | cons i l ih =>
    have ih := ih fun n registers h => queries n registers (List.mem_cons_of_mem _ h)
    have write {ι : Type} (v : ι → W) (x : Bits ι) (ψ : Ket (Bits Q)) :=
      (ih _ ψ (stable s _ ready (T.sameOutside_write s v x))).trans
        (congrArg (mean O f l · ψ) (T.pull_write s v x))
    rw [List.flatMap_cons, List.append_assoc]
    generalize l.flatMap T.instruction ++ tail = rest at ih write
    cases i with
    | classical step =>
      cases step with
      | gate op a b c => exact write (fun _ : Unit => c) _ ψ
      | load m address word =>
        refine (write word _ ψ).trans ?_
        simp only [List.map_map]; rfl
      | store m address word =>
        refine (ih ((Step.store (T.memory m) (address.map T.wire) (word.map T.wire)).run O' s) ψ
          (stable s _ ready ⟨fun _ _ => rfl, fun a ha => ?_⟩)).trans
          (congrArg (mean O f l · ψ) (congrArg (State.mk _) (funext fun a => ?_)))
        · exact update_of_ne (fun h => ha m (congrArg Prod.fst h).symm) ..
        · simp [Step.run, Placement.pull, update_apply, Prod.ext_iff]
      | ask k query answer =>
        obtain ⟨s', ready', pull, same⟩ := ask k query answer s (beside _ _ ψ) rest ready
        exact same.trans ((ih s' ψ ready').trans (congrArg (mean O f l · ψ) pull))
    | gates gates disjoint =>
      cases gates with
      | nil => exact ih s ψ ready
      | cons g gates =>
        exact (congrArg (mean O' f' rest s) (T.layer_beside outside s (g :: gates) ψ)).trans
          (ih s _ ready)
    | queries n registers =>
      exact (queries n registers List.mem_cons_self s ψ rest ready).trans (ih s _ ready)
    | measure n qubits outcomes =>
      cases n with
      | zero =>
        have whole (x : Bits (Fin 0)) : collapse qubits x ψ = ψ :=
          funext fun z => ite_eq_left (Subsingleton.elim _ _)
        refine (ih s ψ ready).trans ?_
        simp [mean, whole, State.write, extend_of_isEmpty]
      | succ n =>
        exact Finset.sum_congr rfl fun x _ =>
          (congrArg (mean O' f' rest _) (collapse_beside qubits x ψ)).trans (write outcomes x _)
    | rename w a b =>
      refine Eq.trans (congrArg (mean O' f' rest s) ?_) (ih s _ ready)
      by_cases lit : s.wires (T.wire w) = 1
      · exact (ite_eq_left lit).trans ((swap_beside outside a b ψ).trans (congrArg _ (ite_eq_left lit).symm))
      · exact (ite_eq_right lit).trans (congrArg _ (ite_eq_right lit).symm)
    | restart =>
      exact congrArg₂ (· * ·) (normSq_beside T.qubit ψ)
        ((congrArg (mean O' f' rest s) (beside_zeroState T.qubit).symm).trans (ih s _ ready))

end Translation

/-! ## Costs -/

theorem sum_flatMap_le {α β : Type} {T : α → List β} {w : α → ℕ} {w' : β → ℕ} {l : List α}
    (h : ∀ i ∈ l, ((T i).map w').sum ≤ w i) : ((l.flatMap T).map w').sum ≤ (l.map w).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

variable {w : Instruction I W Q → ℕ} {l : List (Instruction I W Q)}

theorem longestPhase_cons {i : Instruction I W Q} (h : i ≠ .restart) (d : ℕ) :
    longestPhase w d (i :: l) = longestPhase w (d + w i) l := by
  cases i <;> first | rfl | exact absurd rfl h

theorem longestPhase_append (h : .restart ∉ l) (rest : List (Instruction I W Q)) (d : ℕ) :
    longestPhase w d (l ++ rest) = longestPhase w (d + (l.map w).sum) rest := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.cons_append, longestPhase_cons (Ne.symm h.1), ih h.2, List.map_cons, List.sum_cons,
      Nat.add_assoc]

theorem longestPhase_append_restart (rest : List (Instruction I W Q)) (d : ℕ) :
    longestPhase w d (l ++ .restart :: rest) = max (longestPhase w d l) (longestPhase w 0 rest) := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i = .restart
    · subst h
      exact (congrArg (max d) (ih 0)).trans (Nat.max_assoc ..).symm
    · rw [List.cons_append, longestPhase_cons h, longestPhase_cons h, ih]

theorem longestPhase_le_sum (d : ℕ) : longestPhase w d l ≤ d + (l.map w).sum := by
  induction l generalizing d with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases h : i = .restart
    · subst h
      have := ih 0
      show max d (longestPhase w 0 l) ≤ _
      omega
    · rw [longestPhase_cons h, ← Nat.add_assoc]
      exact ih _

/-- If each instruction becomes at most `b / a` times as heavy, so does each phase. -/
theorem longestPhase_flatMap_le {T : Instruction I W Q → List (Instruction I' W' Q')}
    {w' : Instruction I' W' Q' → ℕ} {a b d d' : ℕ} (restart : T .restart = [.restart])
    (h : ∀ i ∈ l, i ≠ .restart → .restart ∉ T i ∧ a * ((T i).map w').sum ≤ b * w i)
    (start : a * d' ≤ b * d) : a * longestPhase w' d' (l.flatMap T) ≤ b * longestPhase w d l := by
  induction l generalizing d d' with
  | nil => exact start
  | cons i l ih =>
    have rest := fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [List.flatMap_cons]
    by_cases hi : i = .restart
    · rw [hi, restart]
      show a * max d' (longestPhase w' 0 (l.flatMap T)) ≤ b * max d (longestPhase w 0 l)
      rw [← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left]
      exact max_le_max start (ih rest (by simp))
    · obtain ⟨coherent, light⟩ := h i List.mem_cons_self hi
      rw [longestPhase_append coherent, longestPhase_cons hi]
      exact ih rest (by rw [Nat.mul_add, Nat.mul_add]; omega)

end ShannonKEM.KEM
