import Shared.Quantum.Circuits.Uniform
import Shared.Quantum.Circuits.Attackers
import Shared.Quantum.Circuits.Phases
import Shared.Probability.Bernoulli

/-! # Tests of the amplitudes that circuits produce

This file tests `toffoliHadamard`, `standardGates`, `QSamplable`, `HasQCirc` and `Advice`. Circuits of NOT, CNOT, Toffoli and
Hadamard are real, so they do not perform every operation on a given state. With the standard gates every amplitude is an
algebraic integer divided by a power of two, so no event has probability 1/3. Since output laws have to be exact, a
uniform element of a set of three is not sampled. Quantum advice lifts this limit. -/

noncomputable section
namespace Shared.Quantum.Sanity.QuantumAmplitudes
open Matrix Function Complexity Cryptography
variable {G : Set QGate} {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : Subring ℂ}

/-! ## Entries in a subring -/

private theorem onWires_mem {U : Op (κ → Bool)} (h : ∀ y x, U y x ∈ R) (w : κ ↪ ι) (y x) : onWires w U y x ∈ R := by
  simp only [onWires, of_apply]
  split_ifs
  exacts [h _ _, R.zero_mem]

private theorem one_mem {α : Type} [DecidableEq α] (y x : α) : (1 : Op α) y x ∈ R := by
  rw [one_apply]
  split_ifs
  exacts [R.one_mem, R.zero_mem]

private theorem mul_mem {α : Type} [Fintype α] {U V : Op α} (hU : ∀ y x, U y x ∈ R) (hV : ∀ y x, V y x ∈ R) (y x) :
    (U * V) y x ∈ R := R.sum_mem fun _ _ => R.mul_mem (hU _ _) (hV _ _)

private theorem toffoliHadamard_mem (half : (((√2)⁻¹ : ℝ) : ℂ) ∈ R) :
    ∀ g ∈ toffoliHadamard, ∀ y x, g.matrix y x ∈ R := by
  have basis {α : Type} [DecidableEq α] (f : α → α) (y x : α) : basisMap f y x ∈ R := by
    rw [basisMap_apply]
    split_ifs
    exacts [R.one_mem, R.zero_mem]
  rintro g (rfl | rfl | rfl | rfl) y x
  exacts [basis _ y x, basis _ y x, basis _ y x, R.mul_mem half (by
    simp only [oneQubit, of_apply]
    split_ifs
    exacts [R.neg_mem R.one_mem, R.one_mem, R.one_mem, R.one_mem])]

private theorem op_mem (hG : ∀ g ∈ G, ∀ y x, g.matrix y x ∈ R) : ∀ (C : QCircuit G ι) y x, C.op y x ∈ R
  | [] => one_mem
  | g :: C => mul_mem (op_mem hG C) (onWires_mem (hG _ g.mem) _)

/-! ## Real gates -/

/-- A circuit of NOT, CNOT, Toffoli and Hadamard gates has real entries. -/
theorem toffoliHadamard_is_real (C : QCircuit toffoliHadamard ι) (y x : ι → Bool) : star (C.op y x) = C.op y x := by
  obtain ⟨r, hr⟩ := op_mem (R := Complex.ofRealHom.range) (toffoliHadamard_mem ⟨_, rfl⟩) C y x
  rw [← hr]; exact Complex.conj_ofReal r

/-- Such a circuit cannot tell a state from its complex conjugate, for example |0⟩ + i|1⟩ from the orthogonal |0⟩ − i|1⟩. So
these gates do not perform every operation on a given state. -/
theorem toffoliHadamard_misses_conjugation (C : QCircuit toffoliHadamard ι) (ψ : Ket (ι → Bool)) (E : (ι → Bool) → Prop) :
    outcomeProb (C.op *ᵥ star ψ) E = outcomeProb (C.op *ᵥ ψ) E := by
  have conj (y : ι → Bool) : (C.op *ᵥ star ψ) y = star ((C.op *ᵥ ψ) y) := by
    simp only [mulVec, dotProduct, star_sum, star_mul', toffoliHadamard_is_real, Pi.star_apply]
  simp only [outcomeProb, conj, norm_star]

/-- No such circuit implements the gate diag(1, i), with any number of ancillas. -/
theorem toffoliHadamard_misses_phase [Fintype κ] [DecidableEq κ] (C : QCircuit toffoliHadamard (Fin 1 ⊕ κ)) :
    ¬Implements C.op (QGate.phase (Real.pi / 2)).matrix := fun h => by
  have entry := implements_iff.1 h (fun _ => true) (fun _ => false) fun _ => true
  have real := toffoliHadamard_is_real C (Sum.elim (fun _ => true) fun _ => false) (Sum.elim (fun _ => true) fun _ => false)
  rw [entry] at real
  simp [oneQubit, zeros, Complex.exp_pi_div_two_mul_I, Complex.ext_iff] at real
  norm_num at real

/-! ## Exact probabilities -/

/-- The numbers that become algebraic integers when multiplied by a power of two. -/
private def dyadic : Subring ℂ where
  carrier := {z | ∃ k : ℕ, IsIntegral ℤ (2 ^ k * z)}
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  neg_mem' := fun ⟨k, h⟩ => ⟨k, by simpa using h.neg⟩
  mul_mem' := fun {a b} ⟨k, h⟩ ⟨l, h'⟩ => ⟨k + l, by
    rw [show 2 ^ (k + l) * (a * b) = 2 ^ k * a * (2 ^ l * b) by ring]; exact h.mul h'⟩
  add_mem' := fun {a b} ⟨k, h⟩ ⟨l, h'⟩ => ⟨k + l, by
    have two (n : ℕ) : IsIntegral ℤ ((2 : ℂ) ^ n) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 2)).pow n
    rw [show 2 ^ (k + l) * (a + b) = 2 ^ l * (2 ^ k * a) + 2 ^ k * (2 ^ l * b) by ring]
    exact ((two l).mul h).add ((two k).mul h')⟩

private theorem star_mem_dyadic {z : ℂ} : z ∈ dyadic → star z ∈ dyadic := fun ⟨k, h⟩ =>
  ⟨k, by simpa [map_ofNat] using h.map (starRingEnd ℂ).toIntAlgHom⟩

private theorem third_notMem_dyadic : (1 / 3 : ℂ) ∉ dyadic := fun ⟨k, h⟩ => by
  have rational : IsIntegral ℤ (2 ^ k * (1 / 3) : ℚ) := by
    rw [← isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.castHom ℂ).injective]; simpa using h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 rational
  have : (3 * n : ℤ) = 2 ^ k := by
    have : (3 * n : ℚ) = 2 ^ k := by rw [show (n : ℚ) = _ from hn]; ring
    exact_mod_cast this
  exact absurd (Int.prime_three.dvd_of_dvd_pow ⟨n, this.symm⟩) (by decide)

private theorem standardGates_mem : ∀ g ∈ standardGates, ∀ y x, g.matrix y x ∈ dyadic := by
  rintro g (hg | ⟨k, rfl⟩)
  · refine toffoliHadamard_mem (R := dyadic) (Exists.intro 1 (IsIntegral.of_pow two_pos ?_)) g hg
    have : ((2 : ℂ) ^ 1 * ((√2)⁻¹ : ℝ)) ^ 2 = algebraMap ℤ ℂ 2 := by
      rw [mul_pow, sq (((√2)⁻¹ : ℝ) : ℂ), invSqrtTwo_mul_self]; norm_num
    rw [this]; exact isIntegral_algebraMap
  · intro y x
    simp only [oneQubit, of_apply]
    split_ifs
    · refine ⟨0, IsIntegral.of_pow (n := 8) (by norm_num) ?_⟩
      have : ((2 : ℂ) ^ 0 * Complex.exp ((((k : ℕ) : ℝ) * Real.pi / 4 : ℝ) * Complex.I)) ^ 8 = 1 := by
        rw [pow_zero, one_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I k]
        congr 1; push_cast; ring
      rw [this]; exact isIntegral_one
    exacts [dyadic.zero_mem, dyadic.zero_mem, dyadic.one_mem]

private theorem outcomeProb_mem {α : Type} [Fintype α] {ψ : Ket α} (h : ∀ i, ψ i ∈ dyadic) (E : α → Prop) :
    (outcomeProb ψ E : ℂ) ∈ dyadic := by
  rw [outcomeProb, Complex.ofReal_sum]
  refine dyadic.sum_mem fun i _ => ?_
  split_ifs
  · rw [Complex.ofReal_pow, ← Complex.mul_conj']
    exact dyadic.mul_mem (h i) (star_mem_dyadic (h i))
  · exact dyadic.zero_mem

/-- No algorithm of standard gates has an event of probability 1/3. -/
theorem prob_ne_third {α : Type} {Y : α → Type} (P : QProgram Empty α Y) (a : α) (E : Y a → Prop) :
    P.prob Empty.elim a E ≠ 1 / 3 := fun h => by
  have code : ∀ (c : List ((ℕ ⊕ Empty) × List ℕ)) y x, codeOp (Sum.elim numberedGate Empty.elim) (P.qubits a) c y x ∈ dyadic := by
    intro c
    induction c with
    | nil => exact one_mem
    | cons c rest ih =>
      refine mul_mem ih ?_
      obtain ⟨k | ⟨⟨⟩⟩, l⟩ := c
      obtain e | ⟨w, e⟩ := gateAt_cases (P.qubits a) (numberedGate k) l
      exacts [e ▸ one_mem, e ▸ onWires_mem (standardGates_mem _ (numberedGate_mem k)) w]
  have := outcomeProb_mem (ψ := codeOp (Sum.elim numberedGate Empty.elim) (P.qubits a) (P.code a) *ᵥ zeros)
    (fun i => by rw [zeros, mulVec_ket]; exact code ..) fun z => E (P.output a (List.ofFn z))
  rw [← QProgram.prob, h] at this
  exact third_notMem_dyadic (by simpa using this)

/-- A uniform element of a set of three is not `QSamplable`, since the output law has to be exact. -/
theorem not_qSamplable_unif_three : ¬QSamplable fun _ : ℕ => unif (Fin 3) := fun ⟨P, _, h⟩ =>
  prob_ne_third P 0 (· = 0) ((h 0 _).symm.trans ((mass_unif (0 : Fin 3)).trans (by simp)))

/-- No circuit of standard gates with classical advice, of any size, outputs a uniform element of a set of three. -/
theorem not_hasQCirc_unif_three {X : Type} [Bits X] [Nonempty X] (s : ℕ) :
    ¬HasQCirc standardGates .classical (fun _ : X => unif (Fin 3)) s := fun h => by
  classical
  obtain ⟨g, ⟨A, σ, -, rfl, prob⟩, e⟩ := hasQCirc_iff.1 h
  obtain ⟨x⟩ := ‹Nonempty X›
  let low : Idx (Fin 3) := (⟨0, by decide⟩ : Fin (Nat.clog 2 3))
  have third : (g (toBools x)).pr (· low = true) = 1 / 3 := by
    have same : ∀ y : Fin 3, toBools y low = true ↔ y = 1 := by decide
    rw [e, Law.pr_map, Law.pr_congr _ same]
    exact (mass_unif (1 : Fin 3)).trans (by simp)
  have := outcomeProb_mem (ψ := A.circuit.op *ᵥ inputState (toBools x) zeros)
    (fun i => by rw [inputState_zeros, mulVec_ket]; exact op_mem standardGates_mem ..) fun z => (z ∘ A.output) low = true
  rw [show outcomeProb _ _ = 1 / 3 from (prob ..).symm.trans third] at this
  exact third_notMem_dyadic (by simpa using this)

/-- No circuit of standard gates with classical advice, of any size, tosses a coin with the bias 1/3. -/
theorem not_hasQCirc_third (s : ℕ) : ¬HasQCirc standardGates .classical (fun _ : Unit => coin (1 / 3)) s := fun h => by
  classical
  letI := Fintype.ofFinite (Idx Unit)
  obtain ⟨g, ⟨A, σ, -, rfl : σ = zeros, prob⟩, e⟩ := hasQCirc_iff.1 h
  have third : (g (toBools ())).pr (· () = true) = 1 / 3 := by
    rw [e, Law.pr_map]
    refine (Law.pr_congr _ fun b => ?_).trans (pr_coin (p := 1 / 3) (by norm_num) (by norm_num))
    cases b <;> simp [toBools]
  have := outcomeProb_mem (ψ := A.circuit.op *ᵥ inputState (toBools ()) zeros)
    (fun i => by rw [inputState_zeros, mulVec_ket]; exact op_mem standardGates_mem ..) fun z => (z ∘ A.output) () = true
  rw [show outcomeProb _ _ = 1 / 3 from (prob ..).symm.trans third] at this
  exact third_notMem_dyadic (by simpa using this)

/-- One qubit of quantum advice gives a coin of any bias, with no gate. So the two kinds of advice differ. -/
theorem hasQCirc_coin (G : Set QGate) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : HasQCirc G .quantum (fun _ : Unit => coin p) 1 := by
  classical
  letI : Fintype (Idx Unit) := inferInstanceAs (Fintype Empty)
  let σ : Ket (Fin 1 → Bool) := fun z => if z 0 then (√p : ℝ) else (√(1 - p) : ℝ)
  have state : IsState σ := by
    simp [IsState, normSq, sum_oneQubit, σ, Real.sq_sqrt h₀, Real.sq_sqrt (sub_nonneg.2 h₁)]
  refine hasQCirc_iff.2 ⟨fun _ => (coin p).map toBools,
    ⟨⟨1, [], ⟨fun _ => .inr 0, fun _ _ _ => rfl⟩⟩, σ, le_rfl, state, fun x E => ?_⟩, fun _ => rfl⟩
  change _ = outcomeProb ((1 : Op _) *ᵥ sideBySide (ket x) σ) fun z => (fun v : Fin 1 → Bool => E fun _ => v 0) (z ∘ Sum.inr)
  rw [one_mulVec, outcomeProb_sideBySide_right (isState_ket x) σ fun v => E fun _ => v 0, Law.pr_map, Law.pr,
    ex_coin h₀ h₁, outcomeProb, sum_oneQubit]
  have yes : toBools true = fun _ => true := funext fun _ => by simp [toBools]
  have no : toBools false = fun _ => false := funext fun _ => by simp [toBools]
  simp [σ, yes, no, Real.sq_sqrt h₀, Real.sq_sqrt (sub_nonneg.2 h₁), add_comm]

end Shared.Quantum.Sanity.QuantumAmplitudes
