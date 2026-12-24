import OneInstance.Cost.Quantum

/-!
# Two small programs

They show that memory accesses, quantum gates and measurements do what they should.
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography Matrix Shared.Quantum

/-- Storing a word at the address `a` and loading from `b` gives the word back if `b = a`, and zeros otherwise. -/
theorem hasProgram_store_load (k w : ℕ) :
    HasProgram (fun ((a, word, b) : Str k × Str w × Str k) => if b = a then word else 0) (2 * (1 + k + w)) := by
  refine Reaches.mono (.step (.store 0 (List.ofFn fun i x => x.1 i) (List.ofFn fun i x => x.2.1 i) ?_)
    (.step (.load 0 (List.ofFn fun i x => x.2.2 i) w ?_) (.stop (c := 0) ?_))) (by simp only [List.length_ofFn]; omega)
  · simp only [List.mem_append, List.mem_ofFn]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [.inl ⟨.inl ⟨i, ()⟩, rfl⟩, .inl ⟨.inr (.inl ⟨i, ()⟩), rfl⟩]
  · simp only [List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact .inl ⟨.inr (.inr ⟨i, ()⟩), rfl⟩
  · rintro ⟨i, _⟩
    refine .inr ⟨i, funext fun (a, word, b) => ?_⟩
    show _ = (if b = a then word else 0) i
    by_cases same : b = a <;> simp [State.start, Function.comp_def, List.ofFn_inj, same]

/-- A Hadamard gate and a measurement toss a fair coin. -/
theorem hasQuantumProgram_coin (price : ℕ) :
    HasQuantumProgram toffoliHadamard price (fun _ : Unit => unif Bool) (price + price) := by
  let H : PlacedGate toffoliHadamard (Fin 1) := ⟨.hadamard, hadamard_mem_toffoliHadamard, .refl _⟩
  have even : H.op *ᵥ zeros = fun _ => (((√2)⁻¹ : ℝ) : ℂ) := by
    rw [show H.op = QGate.hadamard.matrix from onWires_refl _, zeros, mulVec_ket]
    funext z
    simp [oneQubit]
  have half (b : Bool) : normSq (proj (· 0 = b) *ᵥ H.op *ᵥ zeros) = 1 / 2 := by
    rw [even, ← outcomeProb_eq_normSq, outcomeProb, Finset.sum_eq_single_of_mem (fun _ => b) (Finset.mem_univ _)]
    · simp
    · exact fun z _ other => ite_eq_right fun same => other (funext fun i => Subsingleton.elim 0 i ▸ same)
  have runs := QuantumReaches.gate (price := price) (s := .start Unit) (ψ := fun _ => zeros) H (const_mem_inputs 1)
    (.measure 0 (.stop (c := 0) (f := Prod.snd) fun _ => .inl rfl))
  refine ⟨1, ?_⟩
  simp only [ite_true, half, Nat.add_zero] at runs
  convert runs using 3 with _ b
  cases b <;> simp [mass_unif]

end OneInstance
