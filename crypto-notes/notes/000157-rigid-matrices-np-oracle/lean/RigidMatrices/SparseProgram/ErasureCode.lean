import RigidMatrices.SparseProgram.Amplifier
import RigidMatrices.SparseProgram.Expander
import Shared.LinearAlgebra.Rank

/-!
# An erasure code with a circuit of linear size

The paper takes this code from Druk and Ishai. Here it is built by the recursion of Gelfand, Dobrushin and Pinsker. A
heavy message can stand for itself. For a light one, an expander gives half as many checks, not all zero, and these are
encoded recursively. Amplification restores the relative distance at each level. We build the circuit of the transposed
map from the start, since that is the one we run.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset Matrix

variable (K : Type) [Field K]

/-- A sparse matrix that halves the length, and sends no light vector to zero. -/
theorem exists_condenser [DecidableEq K] {m : Type} [Fintype m] {t : ℕ} (card : Fintype.card m ≤ 2 * 2 ^ t) :
    ∃ H : Matrix m (Fin (2 ^ t)) K, HasCircuit H (2 * 2 ^ (t + 3)) (t + 3 + 1) ∧
      ∀ x, x ≠ 0 → 1024 * hammingNorm x ≤ 2 ^ t → x ᵥ* H ≠ 0 := by
  classical
  obtain ⟨head, unique⟩ := exists_unique_neighbors card
  refine ⟨ofEdges Prod.fst head fun _ => 1, hasCircuit_ofEdges _ _ _ (by simp [pow_add]; omega),
    fun x nonzero light zero => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nonzero
  obtain ⟨e, mem, only⟩ := unique {i | x i ≠ 0} ⟨i, by simpa using hi⟩ light
  have check := congrFun zero (head e)
  rw [vecMul_ofEdges, sum_eq_single e _ (by simp)] at check
  · exact (mem_filter.1 mem).2 (by simpa using check)
  · intro e' _ ne
    by_contra! h
    simp only [one_mul, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    exact ne (only e' (by simpa using h.2) h.1)

variable {K} in
/-- Each block is zero or adds to the weight. -/
theorem card_le_zero_blocks_add [DecidableEq K] {d a : ℕ} (y : Fin d × Fin a → K) :
    d ≤ #{i | ∀ s, y (i, s) = 0} + hammingNorm y :=
  calc d = #(univ : Finset (Fin d)) := by simp
    _ ≤ #(({i | ∀ s, y (i, s) = 0} : Finset _) ∪ ({p | y p ≠ 0} : Finset _).image Prod.fst) :=
      card_le_card fun i _ => by simpa using forall_or_exists_not fun s => y (i, s) = 0
    _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

variable [Fintype K]

/-- Asymptotically good codes with circuits of linear size. -/
theorem exists_good_code [DecidableEq K] : ∃ C : ℕ, ∀ (t : ℕ) (m : Type) [Fintype m], Fintype.card m ≤ 2 ^ t →
    ∃ (n : Type) (_ : Fintype n) (P : Matrix m n K), Fintype.card m ≤ Fintype.card n ∧ Fintype.card n ≤ 17 * 2 ^ t ∧
      HasCircuit P (C * 2 ^ t) (C * t ^ 2) ∧ ∀ x, x ≠ 0 → 2 ^ t ≤ 2048 * hammingNorm (x ᵥ* P) := by
  obtain ⟨c, amplify⟩ := exists_amplifier K (17 * 2048) 16
  refine ⟨4 * 2 ^ c + 18, fun t => ?_⟩
  induction t with
  | zero =>
    intro m _ card
    classical
    refine ⟨m, inferInstance, 1, le_rfl, by omega, .one, fun x nonzero => ?_⟩
    have := hammingNorm_pos_iff.2 nonzero
    rw [vecMul_one]
    omega
  | succ t ih =>
    intro m _ card
    classical
    have pos := Nat.two_pow_pos t
    obtain ⟨H, circuitH, condenses⟩ := exists_condenser K (m := m) (t := t) (by omega)
    obtain ⟨n, _, P, long, short, circuitP, good⟩ := ih (Fin (2 ^ t)) (by simp)
    have : Nonempty n := Fintype.card_pos_iff.1 (pos.trans_le (by simpa using long))
    obtain ⟨A, circuitA, few⟩ := amplify P (fun x nonzero => by have := good x nonzero; omega)
      (2 ^ (t + 1)) (2 ^ t) (t + 1) (by rw [Fintype.card_fin]; omega) le_rfl
    refine ⟨m ⊕ Fin (2 ^ (t + 1)) × Fin 16, inferInstance, fromCols 1 (H * (P * A)), by simp, by simp; omega,
      (circuitH.mul (circuitP.mul circuitA)).fromCols_one.mono ?_ ?_, fun x nonzero => ?_⟩
    · simp only [pow_add] at card ⊢
      nlinarith
    · have := Nat.lt_two_pow_self (n := c)
      nlinarith [Nat.zero_le (2 ^ c * t)]
    have split : hammingNorm (x ᵥ* fromCols (1 : Matrix m m K) (H * (P * A))) =
        hammingNorm (x ᵥ* (1 : Matrix m m K)) + hammingNorm (x ᵥ* (H * (P * A))) := by
      simp only [hammingNorm_eq_sum, Fintype.sum_sum_type]
      rfl
    rw [split, vecMul_one, ← vecMul_vecMul]
    by_cases light : 1024 * hammingNorm x ≤ 2 ^ t
    · have zeros := few _ (condenses x nonzero light)
      have cover := card_le_zero_blocks_add (x ᵥ* H ᵥ* (P * A))
      omega
    · omega

variable {K} in
/-- Any `j` block columns of `E` have full rank: every vector is `E y` for a `y` that vanishes outside these blocks. -/
def ToleratesErasures {m d a : ℕ} (E : Matrix (Fin m) (Fin d × Fin a) K) (j : ℕ) : Prop :=
  ∀ I : Finset (Fin d), j ≤ #I → ∃ D : Matrix (Fin d × Fin a) (Fin m) K, E * D = 1 ∧ ∀ p w, p.1 ∉ I → D p w = 0

/-- **The erasure code.** It has a circuit of linear size, and any `j` blocks suffice that together are slightly longer
than the message. -/
theorem exists_erasure_code (a : ℕ) : ∃ C : ℕ, ∀ m d j t : ℕ, 0 < m → m + 4 * d < a * j → m + d ≤ 2 ^ t →
    ∃ E : Matrix (Fin m) (Fin d × Fin a) K, HasCircuit E (C * 2 ^ t) (C * (t + 1) ^ 2) ∧ ToleratesErasures E j := by
  classical
  obtain ⟨C, code⟩ := exists_good_code K
  obtain ⟨c, amplify⟩ := exists_amplifier K (17 * 2048) a
  refine ⟨C + 2 * 2 ^ c, fun m d j t pos room le => ?_⟩
  obtain ⟨n, _, P, long, short, circuitP, good⟩ := code t (Fin m) (by rw [Fintype.card_fin]; omega)
  have : Nonempty n := Fintype.card_pos_iff.1 (pos.trans_le (by simpa using long))
  obtain ⟨A, circuitA, few⟩ := amplify P (fun x nonzero => by have := good x nonzero; omega) d j t
    (by rwa [Fintype.card_fin]) (by omega)
  refine ⟨P * A, (circuitP.mul circuitA).mono (le_of_eq (by ring)) ?_, fun I large => ?_⟩
  · have := Nat.lt_two_pow_self (n := c)
    have : t ≤ 2 ^ c * t := Nat.le_mul_of_pos_left t (by omega)
    nlinarith [Nat.zero_le (2 ^ c * t ^ 2), Nat.zero_le (C * t)]
  let keep : Matrix (Fin d × Fin a) (Fin d × Fin a) K := diagonal fun p => if p.1 ∈ I then 1 else 0
  obtain ⟨D, inverse⟩ := (rank_eq_card_height_iff_exists_right_inverse (A := P * A * keep)).1 <|
    rank_eq_card_height_iff.2 fun x zero => by
      by_contra nonzero
      refine absurd (few x nonzero) (not_lt.2 (large.trans (card_le_card fun i hi => ?_)))
      refine mem_filter.2 ⟨mem_univ _, fun s => ?_⟩
      have := congrFun zero (i, s)
      rwa [← vecMul_vecMul, vecMul_diagonal, ite_eq_left hi, mul_one] at this
  exact ⟨keep * D, by rw [← Matrix.mul_assoc, inverse], fun p w out => by simp [keep, out]⟩

end RigidMatrices.SparseProgram
