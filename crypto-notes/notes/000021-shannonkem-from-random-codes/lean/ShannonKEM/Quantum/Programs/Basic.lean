import ShannonKEM.Definitions.QuantumPrograms
import Shared.Quantum.Operators
/-!
# A quantum program defines a probability distribution

Gates, queries and renaming are unitary, and a measurement splits a state into orthogonal parts. So
`mean` is a positive linear functional whose total mass is the squared length of the state.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum Shared.Quantum

/-- `U` is linear and preserves inner products. -/
structure ActsUnitarily {ι : Type} [Fintype ι] (U : Ket ι → Ket ι) : Prop where
  map_add : ∀ φ ψ, U (φ + ψ) = U φ + U ψ
  map_smul : ∀ (c : ℂ) ψ, U (c • ψ) = c • U ψ
  braket_eq : ∀ φ ψ, braket (U φ) (U ψ) = braket φ ψ

namespace ActsUnitarily
variable {ι α : Type} [Fintype ι] {U V : Ket ι → Ket ι}

theorem map_zero (h : ActsUnitarily U) : U 0 = 0 := by simpa using h.map_smul 0 0

theorem map_sub (h : ActsUnitarily U) (φ ψ : Ket ι) : U (φ - ψ) = U φ - U ψ :=
  eq_sub_of_add_eq (by rw [← h.map_add, sub_add_cancel])

theorem map_sum (h : ActsUnitarily U) (s : Finset α) (ψ : α → Ket ι) :
    U (∑ a ∈ s, ψ a) = ∑ a ∈ s, U (ψ a) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.map_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.map_add, ih]

theorem normSq_eq (h : ActsUnitarily U) (ψ : Ket ι) : normSq (U ψ) = normSq ψ := by
  rw [normSq_eq_re, normSq_eq_re, h.braket_eq]

theorem norm₂_eq (h : ActsUnitarily U) (ψ : Ket ι) : ‖U ψ‖₂ = ‖ψ‖₂ := by
  rw [norm₂_eq_sqrt, norm₂_eq_sqrt, h.normSq_eq]

protected theorem id : ActsUnitarily fun ψ : Ket ι => ψ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem comp (hV : ActsUnitarily V) (hU : ActsUnitarily U) : ActsUnitarily fun ψ => V (U ψ) :=
  ⟨fun _ _ => by rw [hU.map_add, hV.map_add], fun _ _ => by rw [hU.map_smul, hV.map_smul],
    fun _ _ => by rw [hV.braket_eq, hU.braket_eq]⟩

protected theorem ite (h : ActsUnitarily U) (c : Prop) [Decidable c] :
    ActsUnitarily fun ψ => if c then U ψ else ψ := by
  by_cases hc : c
  · simpa only [ite_eq_left hc] using h
  · simpa only [ite_eq_right hc] using ActsUnitarily.id

/-- A permutation of the basis that is its own inverse. -/
theorem of_involutive {f : ι → ι} (h : ∀ z, f (f z) = z) :
    ActsUnitarily fun (ψ : Ket ι) z => ψ (f z) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl,
    fun φ ψ => Equiv.sum_comp (⟨f, f, h, h⟩ : ι ≃ ι) fun z => star (φ z) * ψ z⟩

end ActsUnitarily

variable {I : QuantumInterface} {W Q ι In Out : Type}

/-! ## Gates -/

theorem extend_extend (q : ι → Q) (x y : Bits ι) (z : Bits Q) :
    Function.extend q x (Function.extend q y z) = Function.extend q x z := by
  funext b
  simp only [Function.extend_def]
  split_ifs <;> rfl

theorem extend_comp_self (q : ι → Q) (z : Bits Q) : Function.extend q (z ∘ q) z = z := by
  funext b
  rw [Function.extend_def]
  split_ifs with h
  exacts [congrArg z (Classical.choose_spec h), rfl]

/-- What a layer of gates does, given the values on the wires. -/
def applyGates (wires : Bits W) (layer : List (List W × Gate Q)) (ψ : Ket (Bits Q)) : Ket (Bits Q) :=
  layer.foldl (fun ψ g => if ∀ w ∈ g.1, wires w = 1 then g.2.apply ψ else ψ) ψ

/-- What a renaming does, given the value on its wire. -/
def applyRename [DecidableEq Q] (c : Bit) (a b : Q) (ψ : Ket (Bits Q)) : Ket (Bits Q) :=
  if c = 1 then fun z => ψ (z ∘ Equiv.swap a b) else ψ

/-! ## Queries -/

/-- The input of query `i` in the basis state `z`. -/
def queryInput (registers : ι × (In ⊕ Out) → Q) (z : Bits Q) (i : ι) : Bits In :=
  fun a => z (registers (i, inl a))

/-- The basis state `z`, with the answers added. -/
def answered (H : Bits In → Bits Out) (registers : ι × (In ⊕ Out) → Q) (z : Bits Q) : Bits Q :=
  z + Function.extend registers (fun p => ((0 : Bits In) ⧺ H (queryInput registers z p.1)) p.2) 0

theorem applyQueries_apply (H : Bits In → Bits Out) (registers : ι × (In ⊕ Out) → Q)
    (ψ : Ket (Bits Q)) (z : Bits Q) : applyQueries H registers ψ z = ψ (answered H registers z) := rfl

@[simp] theorem queryInput_answered (H : Bits In → Bits Out) (registers : ι × (In ⊕ Out) ↪ Q)
    (z : Bits Q) : queryInput registers (answered H registers z) = queryInput registers z := by
  funext i a
  show z _ + Function.extend registers _ 0 (registers (i, inl a)) = _
  rw [registers.injective.extend_apply]
  exact add_zero _

theorem answered_answered (H : Bits In → Bits Out) (registers : ι × (In ⊕ Out) ↪ Q) (z : Bits Q) :
    answered H registers (answered H registers z) = z := by
  rw [answered, queryInput_answered, answered, add_assoc, ZModModule.add_self, add_zero]

/-- A layer of queries is its own inverse. -/
theorem applyQueries_applyQueries (H : Bits In → Bits Out) (registers : ι × (In ⊕ Out) ↪ Q)
    (ψ : Ket (Bits Q)) : applyQueries H registers (applyQueries H registers ψ) = ψ :=
  funext fun z => congrArg ψ (answered_answered H registers z)

variable [Fintype Q] [DecidableEq Q]

/-- Summing once more over some of the qubits only multiplies a sum. -/
theorem sum_sum_extend {n : ℕ} (q : Fin n ↪ Q) (f : Bits Q → ℂ) :
    ∑ z : Bits Q, ∑ x : Bits (Fin n), f (Function.extend q x z) =
      Fintype.card (Bits (Fin n)) * ∑ z, f z := by
  let e (p : Bits Q × Bits (Fin n)) : Bits Q × Bits (Fin n) := (Function.extend q p.2 p.1, p.1 ∘ q)
  have he (p) : e (e p) = p := by
    simp only [e, extend_extend, extend_comp_self, Function.extend_comp q.injective]
  have := Equiv.sum_comp (⟨e, e, he, he⟩ : _ ≃ _) fun p => f p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  refine this.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

theorem Gate.actsUnitarily (g : Gate Q) : ActsUnitarily g.apply where
  map_add φ ψ := by
    funext z
    simp only [Gate.apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul c ψ := by
    funext z
    simp only [Gate.apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  braket_eq φ ψ := by
    have card : (Fintype.card (Bits (Fin g.arity)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine mul_left_cancel₀ card ?_
    rw [braket_def, braket_def, ← sum_sum_extend g.qubits, ← sum_sum_extend g.qubits]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Gate.apply, extend_extend, Function.extend_comp g.qubits.injective]
    exact IsIsometry.braket_mulVec g.unitary (fun x => φ (Function.extend g.qubits x z))
      fun x => ψ (Function.extend g.qubits x z)

theorem actsUnitarily_applyGates (wires : Bits W) (layer : List (List W × Gate Q)) :
    ActsUnitarily (applyGates wires layer) := by
  induction layer with
  | nil => exact .id
  | cons g layer ih => exact ih.comp (g.2.actsUnitarily.ite (∀ w ∈ g.1, wires w = 1))

theorem actsUnitarily_applyRename (c : Bit) (a b : Q) : ActsUnitarily (applyRename c a b) :=
  (ActsUnitarily.of_involutive (f := fun z : Bits Q => z ∘ Equiv.swap a b) fun z =>
    funext fun q => congrArg z (Equiv.swap_apply_self a b q)).ite (c = 1)

theorem actsUnitarily_applyQueries (H : Bits In → Bits Out) (registers : ι × (In ⊕ Out) ↪ Q) :
    ActsUnitarily (applyQueries H registers) :=
  .of_involutive (answered_answered H registers)

/-! ## Measurements -/

omit [Fintype Q] [DecidableEq Q] in
theorem collapse_add (q : ι → Q) (x : Bits ι) (φ ψ : Ket (Bits Q)) :
    collapse q x (φ + ψ) = collapse q x φ + collapse q x ψ := by
  funext z
  by_cases h : z ∘ q = x <;> simp [collapse, h]

omit [Fintype Q] [DecidableEq Q] in
theorem collapse_sub (q : ι → Q) (x : Bits ι) (φ ψ : Ket (Bits Q)) :
    collapse q x (φ - ψ) = collapse q x φ - collapse q x ψ := by
  funext z
  by_cases h : z ∘ q = x <;> simp [collapse, h]

omit [Fintype Q] [DecidableEq Q] in
theorem collapse_smul (q : ι → Q) (x : Bits ι) (c : ℂ) (ψ : Ket (Bits Q)) :
    collapse q x (c • ψ) = c • collapse q x ψ := by
  funext z
  by_cases h : z ∘ q = x <;> simp [collapse, h]

theorem sum_braket_collapse {n : ℕ} (q : Fin n → Q) (φ ψ : Ket (Bits Q)) :
    ∑ x, braket (collapse q x φ) (collapse q x ψ) = braket φ ψ := by
  simp only [braket_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (z ∘ q) (fun x _ h => by simp [collapse, h.symm]) (by simp)]
  simp [collapse]

theorem sum_normSq_collapse {n : ℕ} (q : Fin n → Q) (ψ : Ket (Bits Q)) :
    ∑ x, normSq (collapse q x ψ) = normSq ψ := by
  have := sum_braket_collapse q ψ ψ
  simp only [braket_self] at this
  exact_mod_cast this

@[simp] theorem normSq_zeroState : normSq (zeroState : Ket (Bits Q)) = 1 := by
  rw [normSq, Finset.sum_eq_single 0 (fun z _ h => by simp [zeroState, h]) (by simp)]
  simp [zeroState]

/-! ## The mean -/

section
variable (O : I.Oracles) (f g : State W → ℝ) (l : List (Instruction I W Q)) (s : State W)
  (ψ : Ket (Bits Q))

theorem mean_nil : mean O f [] s ψ = normSq ψ * f s := rfl

theorem mean_classical (step) :
    mean O f (.classical step :: l) s ψ = mean O f l (step.run O s) ψ := rfl

theorem mean_gates (layer h) :
    mean O f (.gates layer h :: l) s ψ = mean O f l s (applyGates s.wires layer ψ) := rfl

theorem mean_queries (n registers) : mean O f (.queries n registers :: l) s ψ =
    mean O f l s (applyQueries (O I.hash) registers ψ) := rfl

theorem mean_measure (n q outcomes) : mean O f (.measure n q outcomes :: l) s ψ =
    ∑ x, mean O f l (s.write outcomes x) (collapse q x ψ) := rfl

theorem mean_rename (w a b) :
    mean O f (.rename w a b :: l) s ψ = mean O f l s (applyRename (s.wires w) a b ψ) := rfl

theorem mean_restart : mean O f (.restart :: l) s ψ = normSq ψ * mean O f l s zeroState := rfl

theorem mean_const (c : ℝ) : mean O (fun _ => c) l s ψ = normSq ψ * c := by
  induction l generalizing s ψ with
  | nil => rfl
  | cons i l ih =>
    cases i with
    | classical => exact ih _ _
    | gates => rw [mean_gates, ih, (actsUnitarily_applyGates _ _).normSq_eq]
    | queries => rw [mean_queries, ih, (actsUnitarily_applyQueries _ _).normSq_eq]
    | measure => simp only [mean_measure, ih, ← Finset.sum_mul, sum_normSq_collapse]
    | rename => rw [mean_rename, ih, (actsUnitarily_applyRename _ _ _).normSq_eq]
    | restart => rw [mean_restart, ih, normSq_zeroState, one_mul]

theorem mean_add : mean O (fun s => f s + g s) l s ψ = mean O f l s ψ + mean O g l s ψ := by
  induction l generalizing s ψ with
  | nil => exact mul_add ..
  | cons i l ih => cases i <;> simp only [mean, ih, mul_add, Finset.sum_add_distrib]

theorem mean_const_mul (c : ℝ) : mean O (fun s => c * f s) l s ψ = c * mean O f l s ψ := by
  induction l generalizing s ψ with
  | nil => exact mul_left_comm ..
  | cons i l ih => cases i <;> simp only [mean, ih, Finset.mul_sum, mul_left_comm]

theorem mean_sum {α : Type} (t : Finset α) (f : α → State W → ℝ) :
    mean O (fun s => ∑ a ∈ t, f a s) l s ψ = ∑ a ∈ t, mean O (f a) l s ψ := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mean_const, mul_zero]
  | insert a t ha ih => simp only [Finset.sum_insert ha, mean_add, ih]

variable {f g} in
theorem mean_mono (h : ∀ s, f s ≤ g s) : mean O f l s ψ ≤ mean O g l s ψ := by
  induction l generalizing s ψ with
  | nil => exact mul_le_mul_of_nonneg_left (h s) (normSq_nonneg ψ)
  | cons i l ih =>
    cases i with
    | measure => exact Finset.sum_le_sum fun _ _ => ih _ _
    | restart => exact mul_le_mul_of_nonneg_left (ih _ _) (normSq_nonneg ψ)
    | _ => exact ih _ _

variable {f} in
theorem mean_nonneg (h : ∀ s, 0 ≤ f s) : 0 ≤ mean O f l s ψ := by
  simpa only [mean_const, mul_zero] using mean_mono O l s ψ h

/-- The mean is quadratic in the state. -/
theorem mean_smul (c : ℂ) : mean O f l s (c • ψ) = ‖c‖ ^ 2 * mean O f l s ψ := by
  induction l generalizing s ψ with
  | nil => simp only [mean_nil, normSq_smul, mul_assoc]
  | cons i l ih =>
    cases i with
    | classical => exact ih _ _
    | gates => simp only [mean_gates, (actsUnitarily_applyGates _ _).map_smul, ih]
    | queries => simp only [mean_queries, (actsUnitarily_applyQueries _ _).map_smul, ih]
    | measure => simp only [mean_measure, collapse_smul, ih, Finset.mul_sum]
    | rename => simp only [mean_rename, (actsUnitarily_applyRename _ _ _).map_smul, ih]
    | restart => simp only [mean_restart, normSq_smul, mul_assoc]

theorem mean_zero : mean O f l s 0 = 0 := by simpa using mean_smul O f l s 0 0

end

namespace QuantumProgram

theorem prob_nonneg (M : QuantumProgram I In Out) (O x y) : 0 ≤ M.prob O x y :=
  mean_nonneg _ _ _ _ fun _ => by split_ifs <;> norm_num

theorem prob_le_one (M : QuantumProgram I In Out) (O x y) : M.prob O x y ≤ 1 :=
  (mean_mono (g := fun _ => 1) _ _ _ _ fun _ => by split_ifs <;> norm_num).trans
    (by rw [mean_const, normSq_zeroState, one_mul])

/-- The probabilities of the outputs add up to 1. -/
theorem sum_prob [Fintype (Bits Out)] (M : QuantumProgram I In Out) (O x) :
    ∑ y, M.prob O x y = 1 := by
  refine (mean_sum O _ _ _ _ _).symm.trans (Eq.trans ?_
    ((mean_const O M.instructions (.start x) zeroState 1).trans (by simp)))
  congr 1
  funext s
  refine (Finset.sum_eq_single (s.wires ∘ M.output) (fun _ _ h => ?_) (by simp)).trans ?_
  · exact ite_eq_right h.symm
  · exact ite_eq_left rfl

theorem accepts_nonneg (E : QuantumProgram I In Unit) (O x) : 0 ≤ E.accepts O x := E.prob_nonneg ..

theorem accepts_le_one (E : QuantumProgram I In Unit) (O x) : E.accepts O x ≤ 1 := E.prob_le_one ..

end QuantumProgram
end ShannonKEM.KEM
