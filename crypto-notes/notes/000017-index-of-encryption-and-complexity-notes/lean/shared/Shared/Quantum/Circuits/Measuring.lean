import Shared.Quantum.Circuits.Reversible
import Shared.Quantum.Circuits.Parallel
import Shared.Quantum.Definitions.Adversaries
import Shared.Quantum.Queries.Basic
import Shared.Probability.Basic

/-! # Circuits with a classical input and output

Such circuits can be composed although they measure only at the end: to copy a qubit into a fresh one, and never touch the
original again, has the same effect as to measure it. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
open Complexity (HasCirc)
variable {ι κ In Out Out' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype In] [DecidableEq In]
  {G G' : Set QGate} {advice : Advice} {s t : ℕ}

/-! ## Preliminaries -/

omit [Fintype ι] [Fintype κ] in
theorem ket_apply_congr {i j : ι} {k l : κ} (h : j = i ↔ l = k) : ket i j = ket k l := by simp only [ket_apply, h]

/-- Renaming the positions of a string. -/
def renameBits (e : κ ≃ ι) : (ι → Bool) ≃ (κ → Bool) := e.symm.arrowCongr (.refl Bool)

theorem onWires_equiv_mulVec (e : κ ≃ ι) (U : Op (κ → Bool)) (φ : Ket (κ → Bool)) :
    (onWires e.toEmbedding U *ᵥ fun y => φ (y ∘ e)) = fun y => (U *ᵥ φ) (y ∘ e) := by
  simpa only [mul_one, Equiv.coe_toEmbedding] using onWires_mulVec_mul e.toEmbedding U φ (χ := fun _ => 1) fun _ _ => rfl

open Classical in
/-- The vector `φ` on the qubits `w`, while the other qubits hold the bits of `b`. -/
def embedKet (w : κ ↪ ι) (b : ι → Bool) (φ : Ket (κ → Bool)) : Ket (ι → Bool) :=
  fun y => @ite _ (∀ i, i ∉ Set.range w → y i = b i) (propDecidable _) (φ (y ∘ w)) 0

theorem onWires_mulVec_embedKet (w : κ ↪ ι) (b : ι → Bool) (U : Op (κ → Bool)) (φ : Ket (κ → Bool)) :
    onWires w U *ᵥ embedKet w b φ = embedKet w b (U *ᵥ φ) := by
  ext y
  have agree (v : κ → Bool) : (∀ i, i ∉ Set.range w → overwrite w v y i = b i) ↔ ∀ i, i ∉ Set.range w → y i = b i :=
    forall₂_congr fun i hi => by rw [overwrite_of_notMem w v y hi]
  rw [onWires_mulVec]
  by_cases h : ∀ i, i ∉ Set.range w → y i = b i
  · have slice (v : κ → Bool) : embedKet w b φ (overwrite w v y) = φ v :=
      (ite_eq_left ((agree v).2 h)).trans (congrArg φ (overwrite_comp w v y))
    rw [funext slice]; exact (ite_eq_left h).symm
  · have slice : (fun v => embedKet w b φ (overwrite w v y)) = 0 := funext fun v => ite_eq_right (mt (agree v).1 h)
    rw [slice, mulVec_zero]; exact (ite_eq_right h).symm

theorem outcomeProb_embedKet (w : κ ↪ ι) (b : ι → Bool) (φ : Ket (κ → Bool)) (E : (κ → Bool) → Prop) :
    outcomeProb (embedKet w b φ) (fun y => E (y ∘ w)) = outcomeProb φ E := by
  classical
  have term (y : ι → Bool) : (if E (y ∘ w) then ‖embedKet w b φ y‖ ^ 2 else 0) =
      ∑ v, if y = overwrite w v b then (if E v then ‖φ v‖ ^ 2 else 0) else 0 := by
    by_cases h : ∀ i, i ∉ Set.range w → y i = b i
    · have iff (v : κ → Bool) : y = overwrite w v b ↔ y ∘ w = v := (eq_overwrite_iff w v y b).trans (and_iff_right h)
      simp [show embedKet w b φ y = φ (y ∘ w) from ite_eq_left h, iff]
    · have ne (v : κ → Bool) : y ≠ overwrite w v b := fun e => h ((eq_overwrite_iff w v y b).1 e).1
      simp [show embedKet w b φ y = 0 from ite_eq_right h, ne]
  rw [outcomeProb_eq, outcomeProb_eq, sum_congr rfl fun y _ => term y, sum_comm]
  simp

/-- The probability of an event, if the vector of the second register depends on the value of the first. -/
theorem outcomeProb_dependent (ψ : Ket (ι → Bool)) (χ : (ι → Bool) → Ket (κ → Bool)) (E : (ι ⊕ κ → Bool) → Prop) :
    outcomeProb (fun z => ψ (z ∘ Sum.inl) * χ (z ∘ Sum.inl) (z ∘ Sum.inr)) E =
      ∑ y, ‖ψ y‖ ^ 2 * outcomeProb (χ y) fun v => E (Sum.elim y v) := by
  unfold outcomeProb
  rw [sum_sumElim]
  simp [mul_sum, mul_pow]

theorem outcomeProb_sideBySide_left (ψ : Ket (ι → Bool)) {χ : Ket (κ → Bool)} (hχ : IsState χ) (E : (ι → Bool) → Prop) :
    outcomeProb (sideBySide ψ χ) (fun z => E (z ∘ Sum.inl)) = outcomeProb ψ E :=
  (outcomeProb_dependent ψ (fun _ => χ) _).trans (sum_congr rfl fun y _ => by by_cases h : E y <;> simp [h, hχ.normSq_eq])

theorem outcomeProb_sideBySide_right {ψ : Ket (ι → Bool)} (hψ : IsState ψ) (χ : Ket (κ → Bool)) (E : (κ → Bool) → Prop) :
    outcomeProb (sideBySide ψ χ) (fun z => E (z ∘ Sum.inr)) = outcomeProb χ E :=
  (outcomeProb_dependent ψ (fun _ => χ) _).trans
    ((sum_mul _ _ (outcomeProb χ E)).symm.trans ((congrArg (· * _) hψ.normSq_eq).trans (one_mul _)))

omit [DecidableEq ι] in
theorem ex_eq_of_pr_eq_outcomeProb {μ : Law Out} {ψ : Ket ι} {o : ι → Out} (h : ∀ E, μ.pr E = outcomeProb ψ fun z => E (o z))
    (φ : Out → ℝ) : μ.ex φ = ∑ z, ‖ψ z‖ ^ 2 * φ (o z) := by
  have hψ : IsState ψ := by simpa [IsState] using (h fun _ => True).symm
  rw [show μ = hψ.law.map o from Law.ext_pr fun b => by rw [h, Law.pr_map, hψ.pr_law]]; rfl

/-- `Advice.Allows`, for ancillas with any names. -/
def Advice.Permits (advice : Advice) (σ : Ket (κ → Bool)) : Prop := IsState σ ∧ (advice = .classical → σ = zeros)

theorem Advice.allows_iff {a : ℕ} {σ : Ket (Fin a → Bool)} : advice.Allows σ ↔ advice.Permits σ := by
  cases advice
  · exact ⟨fun h : σ = zeros => ⟨h ▸ isState_zeros, fun _ => h⟩, fun h => h.2 rfl⟩
  · exact ⟨fun h => ⟨h, nofun⟩, And.left⟩

theorem Advice.permits_zeros : advice.Permits (zeros : Ket (κ → Bool)) := ⟨isState_zeros, fun _ => rfl⟩

protected theorem Advice.Permits.sideBySide {σ : Ket (ι → Bool)} {τ : Ket (κ → Bool)} (hσ : advice.Permits σ)
    (hτ : advice.Permits τ) : advice.Permits (sideBySide σ τ) :=
  ⟨hσ.1.sideBySide hτ.1, fun h => by rw [hσ.2 h, hτ.2 h, sideBySide_zeros]⟩

/-! ## The output distribution of a circuit -/

namespace CircuitAlgorithm
variable (A : CircuitAlgorithm G In Out) (hG : UnitaryGates G) {σ : Ket (Fin A.ancillas → Bool)}

/-- The distribution of the output, if the ancillas start in the state `σ`. -/
def lawWithAdvice (hσ : IsState σ) (x : In → Bool) : Law (Out → Bool) :=
  ((A.circuit.isUnitary_op hG).isState_mulVec ((isState_ket x).sideBySide hσ)).law.map (· ∘ A.output)

/-- The distribution of the output. -/
def law (x : In → Bool) : Law (Out → Bool) := A.lawWithAdvice hG isState_zeros x

@[simp] theorem pr_lawWithAdvice (hσ : IsState σ) (x : In → Bool) (E : (Out → Bool) → Prop) :
    (A.lawWithAdvice hG hσ x).pr E = A.probWithAdvice σ x E := (Law.pr_map ..).trans (IsState.pr_law ..)

@[simp] theorem pr_law (x : In → Bool) (E : (Out → Bool) → Prop) : (A.law hG x).pr E = A.prob x E := A.pr_lawWithAdvice ..

theorem hasQCircuit_lawWithAdvice (hσ : advice.Permits σ) : HasQCircuit G advice (A.lawWithAdvice hG hσ.1) A.size :=
  ⟨A, σ, le_rfl, Advice.allows_iff.2 hσ, A.pr_lawWithAdvice hG hσ.1⟩

theorem hasQCircuit_law : HasQCircuit G advice (A.law hG) A.size := A.hasQCircuit_lawWithAdvice hG Advice.permits_zeros

end CircuitAlgorithm

/-! ## Randomized functions with small circuits -/

variable {f : (In → Bool) → Law (Out → Bool)}

/-- The qubits may have any names. -/
theorem HasQCircuit.of_circuit (e : In ⊕ κ ≃ ι) (C : QCircuit G ι) (out : Out ↪ ι) {σ : Ket (κ → Bool)}
    (hσ : advice.Permits σ) (size : C.length + Fintype.card κ ≤ s) (start : (In → Bool) → Ket (ι → Bool))
    (hstart : ∀ x z, start x z = inputState x σ (z ∘ e))
    (h : ∀ x E, (f x).pr E = outcomeProb (C.op *ᵥ start x) fun z => E (z ∘ out)) : HasQCircuit G advice f s := by
  let r := Fintype.equivFin κ
  let u : ι ≃ In ⊕ Fin (Fintype.card κ) := e.symm.trans (Equiv.sumCongr (Equiv.refl In) r)
  refine ⟨⟨Fintype.card κ, C.relabel u.toEmbedding, out.trans u.toEmbedding⟩, fun v => σ (v ∘ r),
    by simpa [CircuitAlgorithm.size] using size,
    Advice.allows_iff.2 ⟨(normSq_comp_equiv σ (renameBits r)).trans hσ.1, fun h => ?_⟩, fun x E => ?_⟩
  · rw [hσ.2 h]; exact funext (zeros_comp_equiv r)
  · have renamed : inputState x (fun v => σ (v ∘ r)) = fun y => start x (y ∘ u) := by
      ext y; simp [hstart, inputState, u, comp_def]
    change _ = outcomeProb ((C.relabel u.toEmbedding).op *ᵥ inputState x fun v => σ (v ∘ r)) _
    rw [QCircuit.op_relabel, renamed, onWires_equiv_mulVec, h]
    exact (outcomeProb_comp_equiv _ _ (renameBits u)).symm

/-- Applying an operator that has a small circuit to the input and the state `σ`, and measuring. -/
theorem Implementable.hasQCircuit {U : Op (In ⊕ κ → Bool)} {a d : ℕ} (hU : Implementable G U s a d) {σ : Ket (κ → Bool)}
    (hσ : advice.Permits σ) (out : Out ↪ In ⊕ κ)
    (h : ∀ x E, (f x).pr E = outcomeProb (U *ᵥ inputState x σ) fun z => E (z ∘ out)) (size : s + Fintype.card κ + a ≤ t) :
    HasQCircuit G advice f t := by
  obtain ⟨C, length, -, hC⟩ := hU
  refine .of_circuit (Equiv.sumAssoc In κ (Fin a)).symm C (out.trans Embedding.inl) (hσ.sideBySide Advice.permits_zeros)
    (by simp; omega) (fun x => sideBySide (inputState x σ) zeros) (fun x z => mul_assoc _ _ _) fun x E => ?_
  rw [h, hC.mulVec_eq]
  exact (outcomeProb_sideBySide_left _ isState_zeros _).symm

theorem hasQCircuit_id : HasQCircuit G advice (Law.pure : (In → Bool) → _) s := by
  classical
  refine (Implementable.one (ι := In ⊕ Fin 0) (s := 0) (a := 0) (d := 0)).hasQCircuit Advice.permits_zeros Embedding.inl
    (fun x E => ?_) (by simp)
  rw [one_mulVec, inputState_zeros, outcomeProb_ket, Law.pr_pure]; rfl

/-- A Boolean circuit is a quantum circuit. -/
theorem hasQCircuit_pure (hG : toffoliHadamard ⊆ G) {g : (In → Bool) → κ → Bool} (h : HasCirc g s) :
    HasQCircuit G advice (fun x => Law.pure (g x)) (9 * s + 2 * Fintype.card κ) := by
  classical
  refine (implementable_xorOracle hG h).hasQCircuit Advice.permits_zeros Embedding.inr (fun x E => ?_) (by omega)
  rw [inputState_zeros, xorOracle, basisMap_mulVec_ket, outcomeProb_ket, Law.pr_pure]
  exact if_congr (iff_of_eq (congrArg E (funext fun k => (Bool.false_xor _).symm))) rfl rfl

/-- Fair coins. -/
theorem hasQCircuit_coins (hG : toffoliHadamard ⊆ G) :
    HasQCircuit G advice (fun _ : In → Bool => unif (κ → Bool)) (2 * Fintype.card κ) := by
  classical
  refine ((implementable_hadamardTransform (ι := κ) hG).onWires Embedding.inr).hasQCircuit Advice.permits_zeros Embedding.inr
    (fun x E => ?_) (by omega)
  rw [inputState_eq, onWires_inr_sideBySide, hadamardTransform_mulVec_zeros, pr_unif, ← outcomeProb_uniformKet]
  exact (outcomeProb_sideBySide_right (isState_ket x) _ E).symm

/-- CNOT gates copy some qubits of one register into the blank input of another. -/
theorem exists_copy_circuit (sel : In → ι) : ∃ C : QCircuit reversibleGates (ι ⊕ In ⊕ κ), C.length ≤ Fintype.card In ∧
    ∀ ψ σ, C.op *ᵥ sideBySide ψ (sideBySide zeros σ) =
      fun z => ψ (z ∘ Sum.inl) * inputState ((z ∘ Sum.inl) ∘ sel) σ (z ∘ Sum.inr) := by
  let p (z : ι ⊕ In ⊕ κ → Bool) : ι ⊕ In ⊕ κ → Bool :=
    Sum.elim (z ∘ Sum.inl) (Sum.elim (fun i => xor (z (.inr (.inl i))) (z (.inl (sel i)))) fun k => z (.inr (.inr k)))
  have copy : ReversiblyTakes (fun z => z) p (Fintype.card In) := by
    refine (ReversiblyTakes.copy (f := fun z : ι ⊕ In ⊕ κ → Bool => z) (Embedding.inl.trans Embedding.inr)
      (fun z i => z (.inl (sel i))) fun i => Or.inr ⟨.inl (sel i), fun ⟨_, e⟩ => Sum.inr_ne_inl e, fun _ => rfl⟩).congr
      (fun _ => rfl) fun z => ((eq_overwrite_iff _ _ (p z) _).2 ⟨?_, rfl⟩).symm
    rintro (_ | i | _) hi
    exacts [rfl, (hi ⟨i, rfl⟩).elim, rfl]
  obtain ⟨C, size, hC⟩ := copy
  have twice : Involutive p := fun z => by ext (_ | _ | _) <;> simp [p]
  refine ⟨C, size, fun ψ σ => ?_⟩
  rw [show C.op = basisMap p from ext_ket fun z => by rw [hC, basisMap_mulVec_ket], basisMap_mulVec_of_involutive twice]
  ext z
  exact congrArg (fun c => ψ _ * (c * σ _)) (ket_apply_congr (by simp [p, funext_iff]))

namespace HasQCircuit

theorem mono : HasQCircuit G advice f s → s ≤ t → HasQCircuit G advice f t
  | ⟨A, σ, size, rest⟩, le => ⟨A, σ, size.trans le, rest⟩

theorem of_subset : HasQCircuit G advice f s → G ⊆ G' → HasQCircuit G' advice f s
  | ⟨A, σ, size, hσ, h⟩, sub => ⟨⟨A.ancillas, A.circuit.ofSubset sub, A.output⟩, σ,
      by simpa [CircuitAlgorithm.size] using size, hσ, by simpa [CircuitAlgorithm.probWithAdvice] using h⟩

theorem of_classical : HasQCircuit G .classical f s → HasQCircuit G advice f s
  | ⟨A, σ, size, (hσ : σ = zeros), h⟩ => ⟨A, σ, size, Advice.allows_iff.2 (hσ ▸ Advice.permits_zeros), h⟩

/-- Output bits can be dropped or reordered at no cost. -/
theorem select (u : Out' ↪ Out) : HasQCircuit G advice f s → HasQCircuit G advice (fun x => (f x).map (· ∘ u)) s
  | ⟨A, σ, size, hσ, h⟩ => ⟨⟨A.ancillas, A.circuit, u.trans A.output⟩, σ, size, hσ, fun x _ => (Law.pr_map ..).trans (h x _)⟩

/-- Input bits that the circuit ignores cost nothing. -/
theorem restrict (u : In ↪ ι) (hf : HasQCircuit G advice f s) : HasQCircuit G advice (fun x => f (x ∘ u)) s := by
  obtain ⟨⟨a, A, out⟩, σ, size, hσ, h⟩ := hf
  let w := u.sumMap (Embedding.refl (Fin a))
  refine ⟨⟨a, A.relabel w, out.trans w⟩, σ, by simpa [CircuitAlgorithm.size] using size, hσ, fun x E => (h _ E).trans ?_⟩
  have start : inputState x σ = embedKet w (Sum.elim x fun _ => false) (inputState (x ∘ u) σ) := by
    ext z
    have coe : ⇑w = Sum.map u id := rfl
    have agree : (∀ i, i ∉ Set.range w → z i = Sum.elim x (fun _ => false) i) ↔
        ∀ i, i ∉ Set.range u → (z ∘ Sum.inl) i = x i := by simp [coe]
    have same := eq_overwrite_iff u (x ∘ u) (z ∘ Sum.inl) x
    rw [overwrite_self, ← agree] at same
    by_cases hz : ∀ i, i ∉ Set.range w → z i = Sum.elim x (fun _ => false) i
    · refine Eq.trans ?_ (ite_eq_left hz).symm
      exact congrArg (· * σ _) (ket_apply_congr (same.trans (and_iff_right hz)))
    · refine Eq.trans ?_ (ite_eq_right hz).symm
      exact mul_eq_zero_of_left (ket_of_ne fun e => hz (same.1 e).1) _
  change _ = outcomeProb ((A.relabel w).op *ᵥ inputState x σ) _
  rw [QCircuit.op_relabel, start, onWires_mulVec_embedKet]
  exact (outcomeProb_embedKet w _ _ _).symm

/-- The principle of deferred measurement: run one circuit, run a second on some of its output bits, and return both outputs. -/
theorem extend (hG : toffoliHadamard ⊆ G) {g : (ι → Bool) → Law (Out' → Bool)} (hf : HasQCircuit G advice f s)
    (hg : HasQCircuit G advice g t) (sel : ι → Out) :
    HasQCircuit G advice (fun x => (f x).bind fun m => (g (m ∘ sel)).map (Sum.elim m)) (s + t + 2 * Fintype.card ι) := by
  obtain ⟨⟨a, A, outA⟩, σ, sizeA : A.length + a ≤ s, hσ, hA⟩ := hf
  obtain ⟨⟨b, B, outB⟩, τ, sizeB : B.length + b ≤ t, hτ, hB⟩ := hg
  obtain ⟨C, sizeC, hC⟩ := exists_copy_circuit (κ := Fin b) (outA ∘ sel)
  have sub : reversibleGates ⊆ G := fun _ h => hG (reversibleGates_subset h)
  refine of_circuit (Equiv.sumAssoc In (Fin a) (ι ⊕ Fin b)).symm
    (A.relabel Embedding.inl ++ C.ofSubset sub ++ B.relabel Embedding.inr)
    (outA.sumMap outB)
    ((Advice.allows_iff.1 hσ).sideBySide (Advice.permits_zeros.sideBySide (Advice.allows_iff.1 hτ))) (by simp; omega)
    (fun x => sideBySide (inputState x σ) (sideBySide zeros τ)) (fun x z => mul_assoc _ _ _) fun x E => ?_
  have second (ψ : Ket (In ⊕ Fin a → Bool)) (χ : (In ⊕ Fin a → Bool) → Ket (ι ⊕ Fin b → Bool)) :
      (onWires Embedding.inr B.op *ᵥ fun z => ψ (z ∘ Sum.inl) * χ (z ∘ Sum.inl) (z ∘ Sum.inr)) =
        fun z => ψ (z ∘ Sum.inl) * (B.op *ᵥ χ (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
    ext z
    rw [onWires_mulVec]
    simp only [overwrite_inr]
    exact congrFun (mulVec_smul B.op (ψ (z ∘ Sum.inl)) (χ (z ∘ Sum.inl))) (z ∘ Sum.inr)
  simp only [QCircuit.op_append, QCircuit.op_relabel, QCircuit.op_ofSubset, ← mulVec_mulVec]
  rw [onWires_inl_sideBySide, hC, second _ fun y => inputState (y ∘ outA ∘ sel) τ,
    outcomeProb_dependent _ fun y => B.op *ᵥ inputState (y ∘ outA ∘ sel) τ, Law.pr_bind,
    ex_eq_of_pr_eq_outcomeProb (ψ := A.op *ᵥ inputState x σ) (o := (· ∘ outA)) (hA x)]
  refine sum_congr rfl fun y _ => congrArg _ (((Law.pr_map ..).trans (hB _ _)).trans (outcomeProb_congr _ fun v _ => ?_))
  exact iff_of_eq (congrArg E (by ext (_ | _) <;> rfl))

end HasQCircuit

end Shared.Quantum
