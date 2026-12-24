import ShannonKEM.Quantum.Watching.WatchedRuns
/-!
# A detection belongs to some target

If one run watches several sets at once, the probability of a detection is at most the sum, over the
sets, of the probability that the first detection is of a query in that set.
-/
namespace ShannonKEM.KEM.Watching
open Classical Shared.Quantum
variable {I : QuantumInterface} {Q In Out ν : Type} [Fintype ν] {z : ℝ}

private theorem one_sub_pow_sum_le (hz : 0 ≤ z ∧ z ≤ 1) (t : Finset ν) (h : ν → ℕ) :
    1 - z ^ (∑ n ∈ t, h n) ≤ ∑ n ∈ t, (1 - z ^ h n) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_add]
    nlinarith [pow_le_one₀ (n := h a) hz.1 hz.2, pow_le_one₀ (n := ∑ n ∈ t, h n) hz.1 hz.2]

theorem detected_le_sum [Fintype Q] [DecidableEq Q] (hz : 0 ≤ z ∧ z ≤ 1) (A : ν → Bits In → Prop)
    {m : ℕ} (registers : Fin m × (In ⊕ Out) → Q) (ψ : Ket (Bits Q)) :
    detected (passing z (fun q => ∃ n, A n q) registers) ψ ≤
      ∑ n, detected (passing z (A n) registers) ψ := by
  simp only [detected]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hz2 : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 := ⟨sq_nonneg z, pow_le_one₀ hz.1 hz.2⟩
  have count : hits (fun q => ∃ n, A n q) registers y ≤ ∑ n, hits (A n) registers y :=
    (Finset.card_le_card fun i hi => by simpa using hi).trans Finset.card_biUnion_le
  have swap (h : ℕ) : (z ^ h) ^ 2 = (z ^ 2) ^ h := by rw [← pow_mul, mul_comm, pow_mul]
  simp only [passing, swap]
  linarith [pow_le_pow_of_le_one hz2.1 hz2.2 count,
    one_sub_pow_sum_le hz2 Finset.univ fun n => hits (A n) registers y]

variable (E : QuantumProgram I In Out) (O : I.Oracles) (S : I.QuerySet) (x : Bits In)

theorem caught_le_sum (hz : 0 ≤ z ∧ z ≤ 1) (A : ν → I.QuerySet) :
    caught E z O S (fun k q => ∃ n, A n k q) x ≤ ∑ n, caught E z O S (A n) x := by
  unfold caught
  generalize State.start x = s, (zeroState : Ket (Bits E.Qubit)) = ψ
  induction E.instructions generalizing s ψ with
  | nil => simp [watched]
  | cons i l ih =>
    cases i with simp only [watched, mul_one]
    | classical step =>
      by_cases h : Asks S s step
      · simp only [ite_eq_left h]
        have nonneg (n) (_ : n ∈ Finset.univ) : 0 ≤ if Asks (A n) s step then normSq ψ else 0 := by
          split_ifs; exacts [normSq_nonneg ψ, le_rfl]
        by_cases some : Asks (fun k q => ∃ n, A n k q) s step
        · obtain ⟨n, hn⟩ : ∃ n, Asks (A n) s step := by
            cases step <;> first | exact some | exact some.elim
          simpa only [ite_eq_left some, ite_eq_left hn] using Finset.single_le_sum nonneg (Finset.mem_univ n)
        · simpa only [ite_eq_right some] using Finset.sum_nonneg nonneg
      · simpa only [ite_eq_right h] using ih _ _
    | queries m registers =>
      rw [Finset.sum_add_distrib]
      exact add_le_add (detected_le_sum hz (fun n => A n I.hash) registers ψ) (ih _ _)
    | measure => rw [Finset.sum_comm]; exact Finset.sum_le_sum fun _ _ => ih _ _
    | _ => exact ih _ _

theorem caught_noQuery : caught E z O S noQuery x = 0 := by
  unfold caught
  generalize State.start x = s, (zeroState : Ket (Bits E.Qubit)) = ψ
  induction E.instructions generalizing s ψ with
  | nil => simp [watched]
  | cons i l ih => cases i <;> simp [watched, ih, noQuery, passing_empty]

end ShannonKEM.KEM.Watching
