import EKEX.Processor.Examples

/-! # Quantum processors query and read in superposition

A Hadamard gate splits the state into two branches. A query or an access acts on both, and a second Hadamard gate joins them. If both
branches got the same answer, they interfere and the qubit returns to 0. Otherwise it is a fair coin. So one query or access tells
something about two places at once, unless the address is measured. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {S O W In : Type} [Fintype S] [DecidableEq S] [Fintype O] [Fintype W] [DecidableEq W] [Bits In] {k : ℕ} (a b : ℂ)

/-! ## Two branches -/

/-- The state a |s⟩ + b |s'⟩. -/
def twoBranches (s s' : S) : Ket S := a • ket s + b • ket s'

/-- The amplitude 1 / √2. -/
def evenly : ℂ := ((√2)⁻¹ : ℝ)

theorem norm_evenly : ‖evenly‖ ^ 2 = 1 / 2 := by rw [← norm_pow, sq, evenly, invSqrtTwo_mul_self]; simp

theorem push_twoBranches (f : S → S) (s s' : S) : basisMap f *ᵥ twoBranches a b s s' = twoBranches a b (f s) (f s') := by
  simp only [twoBranches, mulVec_add, mulVec_smul, basisMap_mulVec_ket]

theorem proj_twoBranches (F : S → Prop) (s s' : S) [Decidable (F s)] [Decidable (F s')] :
    proj F *ᵥ twoBranches a b s s' = twoBranches (if F s then a else 0) (if F s' then b else 0) s s' := by
  simp only [twoBranches, mulVec_add, mulVec_smul, proj_ket, ite_smul, smul_ite, smul_zero, zero_smul]

theorem normSq_twoBranches (s s' : S) : normSq (twoBranches a b s s') = if s = s' then ‖a + b‖ ^ 2 else ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  split_ifs with same
  · rw [twoBranches, same, ← add_smul, normSq_smul, normSq_ket, mul_one]
  · rw [← outcomeProb_add_not _ (· = s)]
    simp only [outcomeProb_eq_normSq, proj_twoBranches]
    simp [twoBranches, Ne.symm same, normSq_smul]

/-- A measurement keeps the branches together if it cannot tell them apart. -/
theorem measureThen_together {outcome : S → O} {s s' : S} (same : outcome s' = outcome s) (f : S → S) (next : O → Ket S → ℝ)
    (zero : ∀ o, next o 0 = 0) :
    measureThen outcome f (twoBranches a b s s') next = next (outcome s) (twoBranches a b (f s) (f s')) := by
  classical
  simp only [measureThen, proj_twoBranches, push_twoBranches, same]
  exact (Fintype.sum_eq_single (outcome s) fun o ne => by simp [twoBranches, ne.symm, zero]).trans (by simp)

theorem measureThen_apart {outcome : S → O} {s s' : S} (ne : outcome s ≠ outcome s') (f : S → S) (next : Ket S → ℝ) (zero : next 0 = 0) :
    (measureThen outcome f (twoBranches a b s s') fun _ => next) = next (twoBranches a 0 (f s) (f s')) + next (twoBranches 0 b (f s) (f s')) := by
  classical
  have each (o) : next (twoBranches (if outcome s = o then a else 0) (if outcome s' = o then b else 0) (f s) (f s')) =
      (if outcome s = o then next (twoBranches a 0 (f s) (f s')) else 0) + if outcome s' = o then next (twoBranches 0 b (f s) (f s')) else 0 := by
    split_ifs with first second
    exacts [(ne (first.trans second.symm)).elim, (add_zero _).symm, (zero_add _).symm, by simp [twoBranches, zero]]
  simp only [measureThen, proj_twoBranches, push_twoBranches, each, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem onRegisters_basisMap (f : (W → Bool) → W → Bool) (ψ : Ket ((W → Bool) × Memory k)) :
    onRegisters (basisMap f) ψ = basisMap (fun s => (f s.1, s.2)) *ᵥ ψ := by
  rw [onRegisters_eq]; congr 1; ext y s
  by_cases h : y.2 = s.2 <;> simp [basisMap_apply, Prod.ext_iff, Matrix.one_apply, h]

theorem hadamard_ket (w : W) (s : (W → Bool) × Memory k) :
    onRegisters (hadamardOn w) (ket s) = twoBranches evenly (if s.1 w then -evenly else evenly) (update s.1 w false, s.2) (update s.1 w true, s.2) := by
  have write (v : Bool) : overwrite (wire₁ w) (fun _ => v) s.1 = update s.1 w v :=
    Eq.symm ((eq_overwrite_iff ..).2 ⟨fun j outside => update_of_ne (fun e => outside ⟨0, e.symm⟩) _ _,
      funext fun _ => show update s.1 w v w = v from update_self ..⟩)
  rw [onRegisters_eq, first_ket, hadamardOn, onWires_ket, push_push, RAM.basisMap_mulVec_eq,
    show (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} by decide, Finset.sum_pair (by decide), write, write]
  cases h : s.1 w <;> simp [twoBranches, evenly, mulVec_ket, oneQubit, show wire₁ w 0 = w from rfl, h]

/-- A Hadamard gate joins two branches that differ in its qubit. They interfere if they differ in nothing else. -/
theorem hadamard_joins (w : W) {s s' : (W → Bool) × Memory k} (zero : s.1 w = false) (one : s'.1 w = true) :
    outcomeProb (onRegisters (hadamardOn w) (twoBranches a b s s')) (·.1 w) =
      (if (update s.1 w true, s.2) = s' then ‖a - b‖ ^ 2 else ‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have seen : proj (·.1 w) *ᵥ onRegisters (hadamardOn w) (twoBranches a b s s') = evenly • twoBranches a (-b) (update s.1 w true, s.2) s' := by
    rw [onRegisters_eq, twoBranches]
    simp only [mulVec_add, mulVec_smul]
    simp only [← onRegisters_eq, hadamard_ket, proj_twoBranches, show update s'.1 w true = s'.1 from one ▸ update_eq_self ..]
    simp [twoBranches, zero, one, smul_smul, mul_comm]
  rw [outcomeProb_eq_normSq, seen, normSq_smul, norm_evenly, normSq_twoBranches, norm_neg, sub_eq_add_neg, one_div, inv_mul_eq_div]

/-! ## The processor -/

/-- Its circuit sets the one scratch qubit, `flag`, and applies a Hadamard gate to the output qubit. -/
@[reducible] def interferometer (G : EKEX.GateSet) (E : Processor k In) (flag : Fin E.wires) : QuantumProcessor G k In where
  toProcessor := E
  step := [⟨.not, G.permutation 1 (by decide) ⟨fun x => ![!x 0], fun x => ![!x 0], by decide, by decide⟩, wire₁ flag⟩,
    ⟨.hadamard, G.hadamard, wire₁ E.output⟩]
  small := by simp
  scratch w := w = flag

section
variable (G : EKEX.GateSet) (E : Processor k In) {flag : Fin E.wires} (addressing : Addressing) (H : Hash) (deliver : ℕ → Bool → Delivery E.cells)

theorem interferometer_step (ψ : Ket (E.Registers × Memory k)) : onRegisters (interferometer G E flag).step.op ψ =
    onRegisters (hadamardOn E.output) (basisMap (fun s => (update s.1 flag (!s.1 flag), s.2)) *ᵥ ψ) := by
  have flips : onWires (wire₁ flag) QGate.not.matrix = basisMap fun z => update z flag (!z flag) := onWires_not _
  rw [← onRegisters_basisMap fun z => update z flag (!z flag), ← flips]
  simp only [onRegisters_eq, mulVec_mulVec, ← mul_kronecker_mul, QCircuit.op, PlacedGate.op, Matrix.one_mul, hadamardOn]

/-- The first step splits the state. -/
theorem interferometer_splits (output : E.output ≠ flag) (session : E.session ≠ flag) (t : ℕ) (m : Memory k) :
    (interferometer G E flag).run addressing H deliver (t + 1) 0 (ket (fun _ => false, m)) =
      (interferometer G E flag).access addressing (twoBranches evenly evenly (fun _ => false, m) ((· = E.output), m)) fun ψ =>
        (interferometer G E flag).run addressing H deliver (E.timeLeft t (· = flag)) 0
          (if E.queries t (· = flag) then onRegisters (onWires E.hash (xorOracle H)) ψ else ψ) := by
  have seen (v) : masked (· = flag) (update (update (fun _ => false) flag true) E.output v) = fun w => decide (w = flag) :=
    funext fun w => by simp only [masked, update_apply]; grind
  have left (v) : masked (fun w => !decide (w = flag)) (update (update (fun _ => false) flag true) E.output v) = fun w => v && decide (w = E.output) :=
    funext fun w => by simp only [masked, update_apply]; grind
  rw [QuantumProcessor.run, QuantumProcessor.compute, interferometer_step, basisMap_mulVec_ket, hadamard_ket, measureThen_together]
  · simp only [Prod.map_apply, Bool.not_false, seen, left, decide_eq_true_eq, session, ite_false, update_of_ne output, Bool.false_eq_true,
      Bool.false_and, Bool.true_and, id]
  · exact (seen _).trans (seen _).symm
  · intro o
    simp only [QuantumProcessor.receive, QuantumProcessor.access, measureThen, mulVec_zero, onRegisters_eq, ite_self, run_zero, Finset.sum_const_zero]

/-- The last step joins the branches. -/
theorem interferometer_joins (output : E.output ≠ flag) (data : ∀ i, E.port (.inr (.inr i)) ≠ E.output) {s s' : E.Registers × Memory k}
    (zero : s.1 E.output = false) (one : s'.1 E.output = true) : (interferometer G E flag).run addressing H deliver 1 0 (twoBranches a b s s') =
      (if (∀ w, w ≠ E.output → s.1 w = s'.1 w) ∧ s.2 = s'.2 then ‖a - b‖ ^ 2 else ‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  rw [run_last _ _ _ _ _ (decide_eq_false output) data, interferometer_step, push_twoBranches,
    hadamard_joins _ _ _ ((update_of_ne output ..).trans zero) ((update_of_ne output ..).trans one)]
  refine congrArg (· / 2) (if_congr (Prod.ext_iff.trans (and_congr_left' (funext_iff.trans (forall_congr' fun w => ?_)))) rfl rfl)
  simp only [update_apply]; split_ifs <;> simp_all

end

/-- **One query compares two hash values.** The processor never outputs 1 if they are equal, and does so half of the time if they are not. -/
theorem queries_in_superposition (G : EKEX.GateSet) : ∃ E : QuantumProcessor G 260 Bool, ∀ addressing H shown,
    E.strategy addressing 1025 0 H shown = if H (fun _ => false) = H (· = 0) then 0 else 1 / 2 := by
  obtain ⟨N, few, ⟨e⟩⟩ := exists_wires le_rfl
  refine ⟨interferometer G (demo e few (.inr (.inl (.inl 0)))) (e (.inr (.inr 2))), fun addressing H shown => ?_⟩
  -- The access reads the empty cell at address 0, and changes nothing.
  have idle (z : Fin N → Bool) (reads : z (e (.inl (.inr (.inl ())))) = false) :
      accessAt (Embedding.inl.trans e) (z, fun _ _ => false) = (z, fun _ _ => false) := by
    simp [accessAt_eq, accessVia, work, exchanges, reads, show ∀ v, addCells v (fun _ => false) = v from fun _ => funext fun _ => Bool.xor_false _]
  rw [QuantumProcessor.strategy, interferometer_splits _ _ _ _ _ (by simp) (by simp) 1024, QuantumProcessor.access,
    measureThen_together _ _ (by simp) _ _ fun _ => by simp only [onRegisters_eq, mulVec_zero, ite_self, run_zero], idle _ rfl, idle _ (by simp),
    ite_eq_left (by simp [Processor.queries]), show Processor.timeLeft _ 1024 _ = 1 by simp [Processor.timeLeft], xorOracle, onWires_basisMap,
    onRegisters_basisMap, push_twoBranches]
  have written (v z i) : overwrite (Embedding.inl.trans (Embedding.inr.trans e)) v z (e (.inr (.inl i))) = v i := overwrite_apply _ v z i
  rw [interferometer_joins _ _ _ _ _ _ _ (by simp) (by simp) (by simp [written]) (by simp [written]), sub_self, norm_evenly, apply_ite (· / (2 : ℝ))]
  refine if_congr ⟨fun same => funext fun i => ?_, fun same => ⟨fun w other => ?_, rfl⟩⟩ (by simp) (by norm_num)
  · simpa [written, comp_def] using same.1 (e (.inr (.inl (.inr i)))) (by simp)
  by_cases used : w ∈ Set.range (Embedding.inl.trans (Embedding.inr.trans e))
  · obtain ⟨i | i, rfl⟩ := used
    · simpa [written] using other
    · simp [written, comp_def, same]
  · simpa [overwrite_of_notMem _ _ _ used] using other

/-- **One access compares two cells if its address may be in superposition.** The same processor with classical addresses learns nothing. -/
theorem reads_in_superposition (G : EKEX.GateSet) (table : Memory 130) : ∃ E : QuantumProcessor G 130 Bool, E.table = table ∧ ∀ H shown,
    E.strategy .quantum 2 0 H shown = (if table (fun _ => false) = table (· = 0) then 0 else 1 / 2) ∧ E.strategy .classical 2 0 H shown = 1 / 2 := by
  obtain ⟨N, few, ⟨e⟩⟩ := exists_wires (k := 130) (by decide)
  refine ⟨interferometer G { demo e few (.inl (.inl 0)) with table } (e (.inr (.inr 3))), rfl, fun H shown => ?_⟩
  have reads (z : Fin N → Bool) (zero : ∀ i, z (e (.inl (.inr i))) = false) :
      accessAt (Embedding.inl.trans e) (z, table) = (setData (Embedding.inl.trans e) z (table fun i => z (e (.inl (.inl i)))), table) := by
    simp [accessAt, Memory.access, zero]; rfl
  have address (z v i) : setData (Embedding.inl.trans e) z v (e (.inl (.inl i))) = z (e (.inl (.inl i))) := congrFun (addressOf_setData _ z v) i
  have data (z v i) : setData (Embedding.inl.trans e) z v (e (.inl (.inr (.inr i)))) = v i := congrFun (dataOf_setData _ z v) i
  constructor <;> rw [QuantumProcessor.strategy, interferometer_splits _ _ _ _ _ (by simp) (by simp) 1, QuantumProcessor.access,
    show Processor.queries _ 1 _ = false from Bool.and_false _, show Processor.timeLeft _ 1 _ = 1 by simp [Processor.timeLeft]] <;>
    simp only [Bool.false_eq_true, ite_false]
  · rw [measureThen_together _ _ (by rfl) _ _ (by simp only [run_zero, implies_true]), reads _ (by simp), reads _ (by simp),
      interferometer_joins _ _ _ _ _ _ _ (by simp) (by simp) (by simp [address]) (by simp [address]), sub_self, norm_evenly, apply_ite (· / (2 : ℝ))]
    refine if_congr ⟨fun same => funext fun i => ?_, fun same => ⟨fun w other => ?_, rfl⟩⟩ (by simp) (by norm_num)
    · simpa [data] using same.1 (e (.inl (.inr (.inr i)))) (by simp)
    by_cases used : w ∈ Set.range (dataWires (Embedding.inl.trans e))
    · obtain ⟨i, rfl⟩ := used
      simp [setData, same]
    · simpa [setData, overwrite_of_notMem _ _ _ used] using other
  · rw [measureThen_apart _ _ (by exact fun same => by simpa [Addressing.outcome] using congrFun same 0) _ _ (by rw [run_zero]),
      reads _ (by simp), reads _ (by simp)]
    iterate 2 rw [interferometer_joins _ _ _ _ _ _ _ (by simp) (by simp) (by simp [address]) (by simp [address])]
    simp [norm_evenly]

end EKEX.Unrolling
