import MALowerBound.Definitions.QMA
import MALowerBound.Background.MerlinArthur
import Shared.Quantum.Circuits.Phases
import Shared.Quantum.Circuits.Uniform

/-! # MA ⊆ QMA

The quantum verifier makes its coins with Hadamard gates, measures them and the witness, and runs the classical
verifier. A quantum witness then acts as a random classical one. -/

noncomputable section

namespace MALowerBound

open Complexity Finset Matrix Shared.Quantum

/-- The code of a Hadamard gate on each of the qubits `J`. -/
def hadamards {n : ℕ} (J : List (Fin n)) : List ((ℕ ⊕ Empty) × List ℕ) := J.map fun i => (.inl 3, [i.val])

/-- On qubits that are in the state |0⟩, Hadamard gates spread the amplitude evenly. -/
theorem hadamards_mulVec {n : ℕ} {J : List (Fin n)} (distinct : J.Nodup) {ψ : Ket (Fin n → Bool)}
    (blank : ∀ z, ψ z ≠ 0 → ∀ i ∈ J, z i = false) (z : Fin n → Bool) :
    (codeOp (Sum.elim numberedGate Empty.elim) n (hadamards J) *ᵥ ψ) z =
      (((√2)⁻¹ : ℝ) : ℂ) ^ J.length * ψ fun i => if i ∈ J then false else z i := by
  induction J generalizing ψ with
  | nil => simp [hadamards, codeOp]
  | cons i J ih =>
    have first : gateAt n QGate.hadamard [i.val] *ᵥ ψ =
        fun y => (((√2)⁻¹ : ℝ) : ℂ) * ψ (Function.update y i false) := funext fun y => by
      have zero : ψ (Function.update y i true) = 0 := not_not.1 fun ne => by simpa using blank _ ne i (by simp)
      rw [show gateAt n QGate.hadamard [i.val] = hadamardOn i from gateAt_ofFn .hadamard (wire₁ i), hadamardOn_mulVec,
        zero, mul_zero, add_zero]
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    change ((codeOp _ n (hadamards J) * gateAt n QGate.hadamard [i.val]) *ᵥ ψ) z = _
    rw [← mulVec_mulVec, first, ih distinct fun y ne j hj => ?_, List.length_cons, pow_succ, mul_assoc]
    · refine congrArg _ (congrArg _ (congrArg ψ (funext fun j => ?_)))
      by_cases eq : j = i <;> simp [eq]
    · simpa [ne_of_mem_of_not_mem hj new] using blank _ (right_ne_zero_of_mul ne) j (by simp [hj])

variable {m l : ℕ}

theorem sum_append (F : (Fin (m + l) → Bool) → ℝ) : ∑ z, F z = ∑ w, ∑ r, F (Fin.append w r) := by
  rw [← (Fin.appendEquiv m l).sum_comp, Fintype.sum_prod_type]
  rfl

/-- With Hadamard gates on the last `l` qubits, a measurement gives a sample of the first `m`, and `l` fair coins. -/
theorem outcomeProb_hadamards {ψ : Ket (Fin (m + l) → Bool)}
    (blank : ∀ z, ψ z ≠ 0 → ∀ i : Fin (m + l), m ≤ i → z i = false) (F : List Bool → List Bool → Prop) :
    outcomeProb (codeOp (Sum.elim numberedGate Empty.elim) (m + l) (hadamards (.ofFn (Fin.natAdd m (m := l)))) *ᵥ ψ)
      (fun z => F ((List.ofFn z).take m) ((List.ofFn z).drop m)) =
    ∑ w, ‖ψ (Fin.append w fun _ => false)‖ ^ 2 * coinProb l (F (.ofFn w)) := by
  classical
  rw [outcomeProb, sum_append]
  refine sum_congr rfl fun w _ => ?_
  have cleared (r : Fin l → Bool) : (fun i => if i ∈ List.ofFn (Fin.natAdd m) then false else Fin.append w r i) =
      Fin.append w fun _ => false := funext fun i => by
    induction i using Fin.addCases with
    | left i => rw [ite_eq_right (by simp [Fin.ext_iff]; omega), Fin.append_left, Fin.append_left]
    | right i => simp
  have state := hadamards_mulVec (J := .ofFn (Fin.natAdd m)) (List.nodup_ofFn.2 fun i j => by simp [Fin.ext_iff])
    fun z ne i hi => blank z ne i (by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi; simp)
  have half : ‖(((√2)⁻¹ : ℝ) : ℂ) ^ l‖ ^ 2 = (2 ^ l)⁻¹ := by
    rw [norm_pow, ← pow_mul, pow_mul', Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt zero_le_two, inv_pow]
  have parts (r : Fin l → Bool) : List.ofFn (Fin.append w r) = .ofFn w ++ .ofFn r := List.ofFn_fin_append w r
  simp only [state, cleared, parts, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, norm_mul,
    mul_pow, List.length_ofFn, half, coinProb_eq_pr, pr_unif, ← sum_filter]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The probabilities of the samples add up to one. -/
theorem sum_norm_sq_append {ψ : Ket (Fin (m + l) → Bool)} (unit : IsState ψ)
    (blank : ∀ z, ψ z ≠ 0 → ∀ i : Fin (m + l), m ≤ i → z i = false) :
    ∑ w, ‖ψ (Fin.append w fun _ => false)‖ ^ 2 = 1 := by
  rw [← unit, normSq, sum_append]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (fun _ => false) (fun r _ ne => ?_) (by simp)]
  have zero : ψ (Fin.append w r) = 0 :=
    not_not.1 fun h => ne (funext fun j => by simpa using blank _ h (j.natAdd m) (by simp))
  simp [zero]

theorem exists_ofFn_eq {w : List Bool} (h : w.length = m) : ∃ u : Fin m → Bool, List.ofFn u = w :=
  h ▸ ⟨w.get, by simp⟩

theorem MA_subset_QMA : MA ⊆ QMA := fun L hL => by
  classical
  obtain ⟨V⟩ := mem_MA_iff.1 hL
  -- Merlin's qubits hold the code of a classical witness.
  let m (x : List Bool) := 4 * V.length x + 1
  let Accepts (x w r : List Bool) := V.Accepts x ((ofPrefix _ w).getD []) r
  refine ⟨⟨fun x => m x + V.length x, fun x => hadamards (.ofFn (Fin.natAdd (m x) (m := V.length x))),
    fun x z => Accepts x (z.take (m x)) (z.drop (m x))⟩, m, ⟨?_, ?_, ?_⟩, ?_,
    fun x => ⟨fun hx => ?yes, fun hx ψ hψ => ?no⟩⟩
  case yes =>
    obtain ⟨w, short, likely⟩ := V.complete x hx
    have fits : (encode w).length ≤ m x := (codeLength_bits w).trans (by simp only [m]; omega)
    obtain ⟨u, code⟩ : ∃ u : Fin (m x) → Bool, List.ofFn u = encode w ++ .replicate (m x - (encode w).length) false :=
      exists_ofFn_eq (by simp [fits])
    have blank (z) (ne : ket (Fin.append u fun _ : Fin (V.length x) => false) z ≠ 0) (i : Fin (m x + V.length x))
        (le : m x ≤ i) : z i = false := by
      obtain rfl : z = Fin.append u fun _ => false := by simpa [ket_def] using ne
      induction i using Fin.addCases with
      | left i => exact absurd i.2 le.not_gt
      | right i => simp
    refine ⟨_, ⟨isState_ket _, blank⟩, ?_⟩
    simp only [decide_eq_true_eq]
    rw [outcomeProb_hadamards blank (Accepts x)]
    refine le_trans ?_ (single_le_sum (fun _ _ => mul_nonneg (sq_nonneg _) coinProb_nonneg) (mem_univ u))
    simpa [ket_def, code, Accepts, -List.ofFn_succ] using likely
  case no =>
    simp only [decide_eq_true_eq]
    rw [outcomeProb_hadamards hψ.2 (Accepts x)]
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (V.sound x hx _) (sq_nonneg _)).trans ?_
    rw [← sum_mul, sum_norm_sq_append hψ.1 hψ.2, one_mul]
  all_goals
    simp only [m, Accepts, hadamards, List.map_ofFn, Function.comp_def, Fin.val_natAdd]
    polytime

end MALowerBound
