import EKEM.Machine.Probability
import EKEM.Machine.Qubits
import Shared.Probability.Bernoulli

/-! # Tests of the model

The numbers that the model assigns to results are probabilities, and one query in superposition finds the sum of two
hash values (Deutsch's algorithm). -/

noncomputable section
namespace EKEM
open Matrix Shared.Quantum Machine

theorem exists_mixture {α : Type} {p : Bool → ℝ} (nonneg : ∀ b, 0 ≤ p b) (ν : Bool → Law α) :
    ∃ μ : Law α, ∀ E, (p true + p false) * μ.pr E = p true * (ν true).pr E + p false * (ν false).pr E := by
  have sum := add_nonneg (nonneg true) (nonneg false)
  obtain zero | pos := sum.eq_or_lt
  · exact ⟨ν true, fun E => by rw [show p false = 0 by linarith [nonneg true, nonneg false]]; ring⟩
  refine ⟨(coin (p true / (p true + p false))).bind ν, fun E => ?_⟩
  rw [Law.pr_bind, ex_coin (div_nonneg (nonneg _) sum) ((div_le_one pos).2 (by linarith [nonneg false]))]
  field_simp
  ring

namespace Program
variable {A : Program Empty} {H : Hash}

theorem not_isAsk (A : Program Empty) (l : A.Line) : ¬ (A.instr l).IsAsk := by
  cases A.instr l <;> first | exact id | contradiction

theorem HaltsWithin.exists_law {price input l M t} (h : A.HaltsWithin price input l M t) (ψ) :
    ∃ (u : ℕ) (ν : Law (ℕ → Bool)), ∀ E, ∀ v ≥ u,
      A.probFrom H (fun kind => kind.elim) input E v l M () ψ = normSq ψ * ν.pr E := by
  induction h generalizing ψ with
  | @halt M => exact ⟨0, .pure fun i => M (A.output, i), fun _ _ _ => by simp [probFrom_none, Law.pr]⟩
  | @step l M _ _ ih =>
    choose u ν eq using fun b => ih ((A.instr l).outcome H M b) ((A.instr l).act H b ψ)
    let p (b) := (A.instr l).weight * normSq ((A.instr l).act H b ψ)
    have nonneg (b) : 0 ≤ p b := mul_nonneg (Instr.weight_nonneg _) (normSq_nonneg _)
    have total : normSq ψ = p true + p false := by rw [← (A.instr l).sum_normSq_act H ψ, Fintype.sum_bool, mul_add]
    obtain ⟨mixed, mix⟩ := exists_mixture nonneg ν
    refine ⟨u true + u false + 1, mixed, fun E v le => ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    rw [A.probFrom_succ (A.not_isAsk l), Fintype.sum_bool, eq true E v (by omega), eq false E v (by omega), total, mix]
    simp only [p]
    ring

/-- A program with a bound on its steps has a result: its numbers `probIn` are those of a probability distribution. -/
theorem exists_law {price T} (h : A.CostsAtMost price T) (H : Hash) (input : List Bool) :
    ∃ ν : Law (ℕ → Bool), ∀ E, A.probIn H (fun kind => kind.elim) () input E = ν.pr E := by
  obtain ⟨_, -, halts⟩ := h
  obtain ⟨u, ν, eq⟩ := (halts (padded input)).exists_law (H := H) zeros
  exact ⟨ν, fun E => by rw [A.probIn_eq (eq E), zeros, normSq_ket, one_mul]⟩

end Program

/-! ## Deutsch's algorithm -/

/-- Five gates, among them one query of a single bit, and a measurement. -/
abbrev deutsch : Program Empty where
  Line := Fin 6
  Array := Unit
  Qubit := Fin 1 ⊕ Fin 1
  instr
    | 0 => .gate ⟨.not, .inl rfl, wire₁ (.inr 0)⟩
    | 1 => .gate ⟨.hadamard, hadamard_mem_toffoliHadamard, wire₁ (.inr 0)⟩
    | 2 | 4 => .gate ⟨.hadamard, hadamard_mem_toffoliHadamard, wire₁ (.inl 0)⟩
    | 3 => .superposedHash 1 1 (.refl _)
    | 5 => .measure (.inl 0) ((), 0)
  start := some 0
  next l := if l = 5 then none else some (l + 1)
  output := ()

theorem hadamard_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι) (ψ : Ket (ι → Bool)) (z : ι → Bool) :
    (onWires (wire₁ q) QGate.hadamard.matrix *ᵥ ψ) z =
      ((√2)⁻¹ : ℝ) * (ψ (Function.update z q false) + (if z q then -1 else 1) * ψ (Function.update z q true)) := by
  have set (b : Bool) : overwrite (wire₁ q) (fun _ => b) z = Function.update z q b :=
    ((eq_overwrite_iff ..).2 ⟨fun i hi => Function.update_of_ne (fun eq => hi ⟨0, eq.symm⟩) .., by ext; simp⟩).symm
  rw [onWires_mulVec]
  cases h : z q <;> simp [mulVec, dotProduct, sum_oneQubit, set, oneQubit, mul_add, h]

/-- One query in superposition finds the sum of two values of the hash function. -/
theorem deutsch_correct (H : Hash) :
    deutsch.probIn H (fun kind => kind.elim) () [] (· 0 = (H [false] 0 ^^ H [true] 0)) = 1 := by
  have steps : deutsch.CostsAtMost (fun _ => 0) 0 := ⟨0, by simp, fun _ => by
    iterate 6 refine .step (t := 0) fun _ => ?_
    exact .halt⟩
  obtain ⟨ν, law⟩ := Program.exists_law steps H []
  rw [law, eq_comm, ← sub_eq_zero, ← Law.pr_not, ← law]
  refine deutsch.probIn_eq (t := 6) fun u le => ?_
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' le
  let had (q : Fin 1 ⊕ Fin 1) := onWires (wire₁ q) QGate.hadamard.matrix
  let query := onWires (.refl _) (xorOracle fun (x : Fin 1 → Bool) (j : Fin 1) => H (.ofFn x) j)
  let start := onWires (wire₁ (.inr 0 : Fin 1 ⊕ Fin 1)) QGate.not.matrix *ᵥ zeros
  let ψ := had (.inl 0) *ᵥ query *ᵥ had (.inl 0) *ᵥ had (.inr 0) *ᵥ start
  have cancels (z) (wrong : z (.inl 0) ≠ (H [false] 0 ^^ H [true] 0)) : ψ z = 0 := by
    have had_apply (q φ z) : (had q *ᵥ φ) z = _ := hadamard_mulVec q φ z
    have query_apply (φ z) : (query *ᵥ φ) z = φ (Function.update z (.inr 0) (z (.inr 0) ^^ H [z (.inl 0)] 0)) := by
      simp only [query, onWires_xorOracle, basisMap_mulVec (involutive_answered _ _)]
      simp [answered_single, flipIf]
    have start_apply (z) : start z = if z (.inl 0) = false ∧ z (.inr 0) = true then 1 else 0 := by
      unfold start
      rw [onWires_not, zeros, basisMap_mulVec_ket]
      simp [ket_def, funext_iff, Fin.forall_fin_one]
    simp only [ψ, had_apply, query_apply, start_apply]
    cases hx : z (.inl 0) <;> cases hy : z (.inr 0) <;> cases h₀ : H [false] 0 <;> cases h₁ : H [true] 0 <;>
      first | exact absurd (by rw [hx, h₀, h₁]; rfl) wrong | simp [hy, h₀, h₁]
  change ∑ b, deutsch.probFrom H _ _ _ u none (Instr.effect _ (padded [b]) _ (deutsch.instr 5)) ()
    (proj (· (.inl 0) = b) *ᵥ ψ) = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  refine deutsch.probFrom_none.trans ?_
  simp only [ite_eq_right_iff, normSq_eq_zero]
  refine fun wrong => funext fun z => ?_
  rw [proj_mulVec]
  refine ite_eq_right_iff.2 fun eq => cancels z ?_
  simpa [eq, Instr.effect, padded] using wrong

end EKEM
