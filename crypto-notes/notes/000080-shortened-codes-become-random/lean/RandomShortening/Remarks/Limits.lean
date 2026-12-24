import Shared.LinearAlgebra.RankNormalForm
import Shared.Probability.Basic
import RandomShortening.Statements

/-!
# Why the theorem needs its hypotheses

Two remarks from the introduction. Sparse rows stay sparse under elimination, so some condition such as balance is needed.
And the minor cannot be more random than the choice of positions, so the starting dimension must be large.
-/

namespace RandomShortening

open Complexity Cryptography Finset Matrix

variable {ι : Type} {k₀ n k : ℕ}

/-! ## Two ones in a row -/

/-- Shortening at `i` is one step of Gaussian elimination, with any pivot `j` in that row. -/
theorem mem_code_eliminate (A : Matrix ι (Fin k₀) F2) {i : ι} {j : Fin k₀} (pivot : A i j = 1) (c : ι → F2) :
    c ∈ code (of fun i' => A i' - A i' j • A i) ↔ c ∈ code A ∧ c i = 0 := by
  have codeword (x : Str k₀) (i' : ι) :
      ((of fun i' => A i' - A i' j • A i) *ᵥ x) i' = A i' ⬝ᵥ x - A i' j * A i ⬝ᵥ x := by
    show (A i' - A i' j • A i) ⬝ᵥ x = _
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x - Pi.single j (A i ⬝ᵥ x), funext fun i' => .trans ?_ (codeword x i').symm⟩, (codeword x i).trans ?_⟩
    · show A i' ⬝ᵥ _ = _
      rw [dotProduct_sub, dotProduct_single]
    · rw [pivot, one_mul, sub_self]
  · rintro ⟨⟨x, rfl⟩, zero : A i ⬝ᵥ x = 0⟩
    exact ⟨x, funext fun i' => (codeword x i').trans (by rw [zero, mul_zero, sub_zero]; rfl)⟩

/-- Two rows with a one in common lose it when one is subtracted from the other. -/
theorem hammingNorm_sub_add_two_le {u v : Str k₀} {j : Fin k₀} (hu : u j = 1) (hv : v j = 1) :
    hammingNorm (u - v) + 2 ≤ hammingNorm u + hammingNorm v := by
  simp only [hammingNorm_eq_sum, ← sum_erase_add univ _ (mem_univ j), Pi.sub_apply, hu, hv, sub_self, one_ne_zero,
    ite_true, ite_false]
  have := sum_le_sum (s := univ.erase j) fun l _ =>
    (by decide : ∀ a b : F2, (if a - b = 0 then 0 else 1) ≤ (if a = 0 then 0 else 1) + if b = 0 then 0 else 1) (u l) (v l)
  rw [sum_add_distrib] at this
  omega

theorem exists_sparse_shortening {A : Matrix ι (Fin k₀) F2} (sparse : ∀ i, hammingNorm (A i) ≤ 2) (i : ι) :
    ∃ B : Matrix ι (Fin k₀) F2, (∀ i, hammingNorm (B i) ≤ 2) ∧ ∀ c, c ∈ code B ↔ c ∈ code A ∧ c i = 0 := by
  have bit : ∀ a : F2, a = 0 ∨ a = 1 := by decide
  by_cases pivot : ∃ j, A i j = 1
  · obtain ⟨j, pivot⟩ := pivot
    refine ⟨_, fun i' => ?_, mem_code_eliminate A pivot⟩
    show hammingNorm (A i' - A i' j • A i) ≤ 2
    rcases bit (A i' j) with h | h
    · simpa [h] using sparse i'
    · rw [h, one_smul]
      linarith [hammingNorm_sub_add_two_le h pivot, sparse i, sparse i']
  · refine ⟨A, sparse, fun c => (and_iff_left_of_imp ?_).symm⟩
    rintro ⟨x, rfl⟩
    show ∑ j, A i j * x j = 0
    exact sum_eq_zero fun j _ => mul_eq_zero_of_left ((bit _).resolve_right fun h => pivot ⟨j, h⟩) _

/-- Elimination keeps every row at two ones or fewer. -/
theorem twoOnesForever : TwoOnesForever := by
  intro ι k₀ n b A sparse J pool
  obtain ⟨B, sparse', shortened⟩ : ∃ B : Matrix ι (Fin k₀) F2,
      (∀ i, hammingNorm (B i) ≤ 2) ∧ ∀ c, c ∈ code B ↔ c ∈ code A ∧ ∀ j, c (pool j) = 0 := by
    induction b with
    | zero => exact ⟨A, sparse, by simp⟩
    | succ b ih =>
      obtain ⟨B, sparse', earlier⟩ := ih (Fin.tail pool)
      refine (exists_sparse_shortening sparse' (pool 0)).imp fun B' h => ⟨h.1, fun c => ?_⟩
      rw [h.2, earlier, Fin.forall_fin_succ, and_assoc]
      exact and_congr_right' and_comm
  have same : (code A).vanishingOn (Set.range pool) = code B :=
    Submodule.ext fun c => (and_congr_right' Set.forall_mem_range).trans (shortened c).symm
  refine ⟨B.submatrix J id, fun j => sparse' (J j), ?_⟩
  rw [minor, same]
  exact (LinearMap.range_comp B.mulVecLin _).symm

/-! ## Counting -/

variable {F : Type} [Field F] [Fintype F]

/-- A random code has at least `k (n - k)` symbols of min-entropy. -/
theorem mass_randomCode_le (U : LinearCode F (Fin n)) :
    (randomCode F n k).mass U ≤ 1 / (Fintype.card F : ℝ) ^ (k * (n - k)) := by
  classical
  rcases le_total n k with le | le
  · simpa [Nat.sub_eq_zero_of_le le] using Law.mass_le_one _ _
  rw [randomCode, Law.mass_map]
  by_cases some : ∃ B : Matrix (Fin n) (Fin k) F, code B = U
  swap
  · exact (Law.pr_eq_zero _ (not_exists.1 some)).trans_le (by positivity)
  obtain ⟨B, rfl⟩ := some
  -- Every matrix with this column space is `B` times a `k × k` matrix.
  calc _ ≤ (unif (Matrix (Fin n) (Fin k) F)).pr fun B' => ∃ Q : Matrix (Fin k) (Fin k) F, B' = B * Q :=
        Law.pr_mono _ fun B' same => (range_mulVecLin_eq_iff.1 same.symm).elim fun Q h => ⟨Q, h⟩
    _ ≤ _ := Law.pr_exists_le_card_mul_const _ fun Q : Matrix (Fin k) (Fin k) F => (pr_unif_eq (B * Q)).le
    _ = _ := by
      have card (m : ℕ) : Fintype.card (Matrix (Fin m) (Fin k) F) = Fintype.card F ^ (k * m) := by
        rw [← Fintype.card_congr (of (m := Fin m) (n := Fin k) (α := F))]
        simp [pow_mul]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [card, card, Nat.add_sub_cancel_left, Nat.mul_add, pow_add]
      push_cast
      field_simp

/-- So a minor that always belongs to one small family of codes is far from random. -/
theorem le_statDist_randomMinor [Fintype ι] [Nonempty ι] {T : Type} [Fintype T] (family : T → LinearCode F (Fin n))
    {C : LinearCode F ι} {J : Fin n → ι} {b : ℕ} (belongs : ∀ pool : Fin b → ι, ∃ t, minor C J pool = family t)
    (forbidden : Finset ι) (k : ℕ) :
    1 - Fintype.card T / (Fintype.card F : ℝ) ^ (k * (n - k)) ≤
      statDist (randomMinor C J forbidden b) (randomCode F n k) := by
  have apart := (close_statDist (randomMinor C J forbidden b) (randomCode F n k)).pr_le fun U => ∃ t, U = family t
  have sure : (randomMinor C J forbidden b).pr (fun U => ∃ t, U = family t) = 1 :=
    (Law.pr_map _ _ _).trans (Law.pr_eq_one _ belongs)
  have rare := (randomCode F n k).pr_exists_le_card_mul_const fun t => mass_randomCode_le (family t)
  rw [mul_one_div] at rare
  linarith

/-- There are no more minors than pools. -/
theorem countingBound : CountingBound := fun ι _ _ C n k b J forbidden => by
  simpa using le_statDist_randomMinor (minor C J) (fun pool : Fin b → ι => ⟨pool, rfl⟩) forbidden k

end RandomShortening
