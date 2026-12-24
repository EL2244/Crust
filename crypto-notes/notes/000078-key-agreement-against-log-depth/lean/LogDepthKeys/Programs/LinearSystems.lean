import LogDepthKeys.Programs.Determinant
import LogDepthKeys.Programs.Rank
import Shared.LinearAlgebra.Determinant

/-!
# Programs solve linear systems (Lemma 7.2 (b))

Let `Φ` have rank `k`. If `P Φ Q` is an invertible matrix with `k` rows, then Cramer's rule for this small system solves
`Φ v = t`. We try every `k` and a short fixed list of pairs `(P, Q)`, and keep the first candidate that is a solution.
The paper uses the same pairs to decide whether there is a solution. We find one, which is what the decoders need.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset Matrix

namespace LinearSystem

variable {X ι κ γ : Type} {S : Set (X → F2)} {k m N : ℕ}

/-- A program can pick the first good candidate from a list. -/
theorem exists_first_good (s : Finset γ) (Good : X → (κ → F2) → Prop) [∀ x v, Decidable (Good x v)]
    {v : γ → X → κ → F2} (test : ∀ c, HasProgram S N fun x => if Good x (v c x) then 1 else 0)
    (hv : ∀ c j, HasProgram S N fun x => v c x j) :
    ∃ w : X → κ → F2, (∀ j, HasProgram S (#s * (3 * N)) fun x => w x j) ∧
      ∀ x, ∀ c ∈ s, Good x (v c x) → Good x (w x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => .const 0, by simp⟩
  | insert c s hc ih =>
    obtain ⟨w, hw, good⟩ := ih
    refine ⟨fun x => if Good x (v c x) then v c x else w x, fun j => ?_, fun x c' hc' h => ?_⟩
    · refine ((((test c).mul (hv c j)).add (((test c).add_const 1).mul (hw j))).mono ?_).congr fun x => ?_
      · rw [card_insert_of_notMem hc, Nat.succ_mul #s]
        omega
      · by_cases h : Good x (v c x) <;> simp [h, CharTwo.add_self_eq_zero]
    · dsimp only
      split_ifs with first
      exacts [first, good x c' ((mem_insert.1 hc').resolve_left fun e => first (e ▸ h)) h]

variable [Fintype ι] [Fintype κ]

/-- `Q w`, where `w` solves `P Φ Q w = P t` by Cramer's rule. -/
def candidate (Φ : Matrix ι κ F2) (t : ι → F2) (P : Matrix (Fin k) ι F2) (Q : Matrix κ (Fin k) F2) : κ → F2 :=
  Q *ᵥ (P * Φ * Q).cramer (P *ᵥ t)

/-- The candidate is a solution if the pair `(P, Q)` sees the whole rank. -/
theorem mulVec_candidate {Φ : Matrix ι κ F2} {t : ι → F2} {P : Matrix (Fin k) ι F2} {Q : Matrix κ (Fin k) F2}
    (rank : Φ.rank ≤ k) (unit : IsUnit (P * Φ * Q)) (solvable : ∃ v, Φ *ᵥ v = t) : Φ *ᵥ candidate Φ t P Q = t := by
  -- The columns of `Φ Q` span those of `Φ`.
  have same : LinearMap.range (Φ * Q).mulVecLin = LinearMap.range Φ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le (range_mulVecLin_mul_le Φ Q) (rank.trans ?_)
    have := rank_mul_le_right P (Φ * Q)
    rwa [← Matrix.mul_assoc, rank_of_isUnit _ unit, Fintype.card_fin] at this
  have image : t ∈ LinearMap.range Φ.mulVecLin := LinearMap.mem_range.2 solvable
  obtain ⟨w, rfl⟩ : ∃ w, (Φ * Q) *ᵥ w = t := LinearMap.mem_range.1 (same.ge image)
  have one : (P * Φ * Q).det = 1 := F2.eq_one_of_ne_zero (isUnit_iff_det_ne_zero.1 unit)
  have solves : (P * Φ * Q).cramer (P *ᵥ (Φ * Q) *ᵥ w) = w := funext fun l => by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, cramer_apply, det_updateCol_mulVec, one, one_mul]
  rw [candidate, solves, mulVec_mulVec]

variable {Φ : X → Matrix ι κ F2} {t : X → ι → F2} (hι : Fintype.card ι < m) (hκ : Fintype.card κ < m)
  (hΦ : ∀ i j, (fun x => Φ x i j) ∈ S) (ht : ∀ i, (fun x => t x i) ∈ S)

include hι hκ hΦ ht

theorem hasProgram_candidate (hk : k < m) (P : Matrix (Fin k) ι F2) (Q : Matrix κ (Fin k) F2) (j : κ) :
    HasProgram S (m ^ 8) fun x => candidate (Φ x) (t x) P Q j := by
  have combination {a : X → ι → F2} (ha : ∀ i, (fun x => a x i) ∈ S) (l) :
      HasProgram S (m * 1) fun x => ∑ i, P l i * a x i := .sum hι.le fun i => (HasProgram.input (ha i)).const_mul _
  have entry (l a b) : HasProgram S (m * (m * 1)) fun x => (P * Φ x * Q).updateCol l (P *ᵥ t x) a b := by
    by_cases h : b = l <;> simp only [updateCol_apply, h, ite_true, ite_false]
    · exact (combination ht a).mono (Nat.le_mul_of_pos_left _ (by omega))
    · exact .sum hκ.le fun j => (combination (hΦ · j) a).mul_const (Q j b)
  exact (HasProgram.sum (s := univ) (M := m) (by simpa using hk.le) fun l =>
    (HasProgram.det hk (entry l)).const_mul (Q j l)).mono (le_of_eq (by ring))

/-- A program can test whether a candidate is a solution. -/
theorem hasProgram_test {v : X → κ → F2} (hv : ∀ j, HasProgram S N fun x => v x j) :
    HasProgram S (m * (m * (1 + N) + 1)) fun x => if Φ x *ᵥ v x = t x then 1 else 0 :=
  (HasProgram.prod hι.le fun i =>
    ((HasProgram.sum hκ.le fun j => (HasProgram.input (hΦ i j)).mul (hv j)).add (.input (ht i))).add_const 1).congr
    fun x => (F2.prod_add_add_one (Φ x *ᵥ v x) (t x)).symm

/-- A system with fewer than `m` equations and unknowns is solved by programs of size `O(m ^ 13)`. -/
theorem exists_solution : ∃ v : X → κ → F2, (∀ j, HasProgram S (144 * m ^ 13) fun x => v x j) ∧
    ∀ x, (∃ v, Φ x *ᵥ v = t x) → Φ x *ᵥ v x = t x := by
  choose g sees using exists_projections (Nat.mul_lt_mul'' hι hκ)
  have candidates (c : Fin m × Fin (16 * (m * m))) := hasProgram_candidate hι hκ hΦ ht c.1.2 (g c.1 c.2).1 (g c.1 c.2).2
  have le {a : ℕ} (h : a ≤ 10) : m ^ a ≤ m ^ 10 := Nat.pow_le_pow_right (by omega) h
  obtain ⟨v, programs, good⟩ := exists_first_good (S := S) (N := 3 * m ^ 10) univ (fun x v => Φ x *ᵥ v = t x)
    (fun c => (hasProgram_test hι hκ hΦ ht (candidates c)).mono
      (by linarith [le (a := 1) (by omega), le (a := 2) (by omega)]))
    fun c j => (candidates c j).mono ((le (by omega)).trans (by omega))
  refine ⟨v, fun j => (programs j).mono (le_of_eq ?_), fun x solvable => ?_⟩
  · simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  · obtain ⟨c, unit⟩ := sees _ (Φ x) le_rfl
    exact good x (⟨_, (rank_le_card_width (Φ x)).trans_lt hκ⟩, c) (mem_univ _) (mulVec_candidate le_rfl unit solvable)

open Classical in
/-- **Lemma 7.2 (b), as printed.** Testing that solution decides whether there is one. -/
theorem hasProgram_solvable : HasProgram S (146 * m ^ 15) fun x => if ∃ v, Φ x *ᵥ v = t x then 1 else 0 := by
  obtain ⟨v, programs, solves⟩ := exists_solution hι hκ hΦ ht
  have le {a : ℕ} (h : a ≤ 15) : m ^ a ≤ m ^ 15 := Nat.pow_le_pow_right (by omega) h
  refine ((hasProgram_test hι hκ hΦ ht programs).mono ?_).congr fun x => if_congr ⟨solves x, (⟨_, ·⟩)⟩ rfl rfl
  linarith [le (a := 1) (by omega), le (a := 2) (by omega)]

end LinearSystem

/-- **Lemma 7.2 (b).** Programs of polynomial size compute the bits of a solution of a linear system, if it has one. -/
theorem exists_solution_hasProgram : ∃ C : ℕ, ∀ (X ι κ : Type) [Fintype ι] [Fintype κ] (S : Set (X → F2)) (n : ℕ)
    (Φ : X → Matrix ι κ F2) (t : X → ι → F2), 1 ≤ n → Fintype.card ι ≤ 2 ^ n → Fintype.card κ ≤ 2 ^ n →
    (∀ i j, (fun x => Φ x i j) ∈ S) → (∀ i, (fun x => t x i) ∈ S) →
    ∃ v : X → κ → F2, (∀ j, HasProgram S (2 ^ (C * n)) fun x => v x j) ∧
      ∀ x, (∃ v, Φ x *ᵥ v = t x) → Φ x *ᵥ v x = t x := by
  refine ⟨34, fun X ι κ _ _ S n Φ t hn hι hκ hΦ ht => ?_⟩
  have lt : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right one_lt_two n.lt_succ_self
  obtain ⟨v, programs, solves⟩ := LinearSystem.exists_solution (hι.trans_lt lt) (hκ.trans_lt lt) hΦ ht
  refine ⟨v, fun j => (programs j).mono ?_, solves⟩
  calc _ ≤ 2 ^ 8 * (2 ^ (n + 1)) ^ 13 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)

end LogDepthKeys
