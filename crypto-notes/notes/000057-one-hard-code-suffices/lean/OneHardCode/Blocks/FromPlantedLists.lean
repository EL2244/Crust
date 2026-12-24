import OneHardCode.Blocks.Decoding
import OneHardCode.Blocks.LowRank
import OneHardCode.Blocks.Reductions
import OneHardCode.Objects.Conditions

/-!
# The end of Step 2

Keep a few columns of each matrix in a list with a planted relation. The list is then a tall parity-check matrix in blocks, and the
relation is a syndrome, up to noise of low rank.
-/

namespace OneHardCode
open Complexity Matrix Fintype Filter

/-- At one size: keep `b` columns of each matrix, and remove the noise. -/
theorem PlantedList.hardErrors {L n w r b q rows N : ℕ} {ε₀ ε : ℝ} (h : PlantedList L n w r ε₀) (le : ε₀ ≤ ε) (low : r ≤ q)
    (columns : 3 * q ≤ b) (tall : b ≤ rows) (fewer : 7 * rows ≤ 2 ^ L) (small : 1 / 2 ^ q ≤ ε) (tiny : (N * (1 / 2 ^ q) : ℝ) ≤ 1 / 8)
    (side : 2 ^ L ≤ N) (length : n ≤ N) : HardErrors (Fin rows) (Fin n) (Fin b) (Fin q) w (removalError N ε) := by
  obtain ⟨ρ, bounds, h⟩ := h
  obtain ⟨X, one⟩ := exists_oneToOne (n := Fin b) (m := Fin (2 ^ L)) (by simp; omega)
  have narrow : Fresh ε ρ fun F (H : Fin n → Matrix (Fin (2 ^ L)) (Fin b) F2) => dot H (fun i => F.1 i • 1) + F.2 * X := by
    have whole := (pseudorandom_iff_near_unif (Law.prod_map_fst _ _)).1 (h.mono le)
    refine (whole.image (fun x => (fun i => x.1 i * X, x.2 * X)) (one.onto.comp_left.prodMap one.onto)).congr
      (each% ρ fun F _ => ?_) rfl
    refine Eq.trans (law_congr fun A => ?_) (law_comp (law_onto (f := fun (A : Fin n → Square L) i => A i * X) one.onto.comp_left) _)
    simp only [dot, codeword_def, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
  obtain ⟨ρ', spec, hard⟩ := remove_low_rank (R' := Fin rows) narrow
    (fun F hF => (rank_mul_le_left _ _).trans ((bounds F hF).2.trans low))
    (by simpa) (by simp; omega) (by simpa) small tiny (by simpa) (by simpa) (by simp; omega) (by simp; omega)
  refine ⟨_, fun _ hW => ?_, hard⟩
  obtain ⟨p, hp, rfl⟩ := Law.mem_support_map.1 hW
  refine ⟨fun i => ?_, Finset.univ.filter (p.1.1 · ≠ 0), (bounds _ (spec p hp).1).1, fun i hi => by simp_all⟩
  rcases F2.eq_zero_or_one (p.1.1 i) with e | e
  · exact .inl (by simp [e])
  · exact .inr ((spec p hp).2 i (by simpa [e] using columns))

/-- **The conclusion of Step 2** (Theorem 15.1). Block decoding is hard with some polynomial number of blocks. -/
theorem PlantedLists.blocksAreHard (h : PlantedLists) : ∃ μ, BlocksAreHard μ := by
  obtain ⟨χ, A₀, h⟩ := h
  refine ⟨4 * χ, 2, (eventually_ge_atTop 2).mono fun a ha => ⟨χ * (2 * (a + 1)), by norm_cast; nlinarith, ?_⟩⟩
  filter_upwards [eventually_ge_atTop ((A₀ + 1) * (a + 1))] with l hl
  obtain ⟨A, large, below, above⟩ : ∃ A, A₀ + 1 ≤ A ∧ A * (a + 1) ≤ l ∧ l < (a + 1) * (A + 1) :=
    ⟨l / (a + 1), (Nat.le_div_iff_mul_le a.succ_pos).2 hl, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ a.succ_pos⟩
  have pos : 0 < A := by omega
  have lower (s) : (a + 1) * s ≤ l * s / A := (Nat.le_div_iff_mul_le pos).2 (by linarith [Nat.mul_le_mul_right s below])
  have upper (s) : l * s / A ≤ 2 * (a + 1) * s :=
    Nat.div_le_of_le_mul (by linarith [Nat.mul_le_mul_right s above.le, Nat.mul_le_mul_right ((a + 1) * s) (show 1 ≤ A from pos)])
  refine ((h A (by omega) (2 * (a + 1)) (by omega)).comp (l * · / A) 1
    (.of_forall fun s => by linarith [lower s, Nat.zero_le (a * s)])).reduce (l + 2 * (a + 1) + χ * (2 * (a + 1))) removalError
    (fun n ε _ _ => by unfold removalError; negligible) ((eventually_ge_atTop (A + 3)).mono fun s hs ε scale ε₁ le h => ?_)
  have := lower s
  have top := upper s
  have := Nat.mul_div_le (l * s) A
  have := Nat.lt_mul_div_succ (l * s) pos
  have := Nat.div_le_of_le_mul top
  have two {x y} (h : x ≤ y) : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right two_pos h
  have length : 2 ^ (χ * (l * s / A)) ≤ (2 ^ s) ^ (χ * (2 * (a + 1))) := by
    rw [← pow_mul]; exact two (by linarith [Nat.mul_le_mul_left χ top])
  refine (h.hardErrors (b := (2 ^ s) ^ (l + 2)) (q := (2 ^ s) ^ (l + 1)) (rows := (2 ^ s) ^ (a + l)) le ?_
    (le_trans (by omega) (scale.lt (a := l + 1))) scale.le ?_ scale.small scale.tiny ?_ (length.trans scale.le)).mono le_rfl
    (by simpa using length) le_rfl (by simpa using scale.le) ?_ le_rfl <;> rw [← pow_mul]
  · exact two (by linarith)
  · exact le_trans (b := 2 ^ (s * (a + l) + 3)) (by rw [pow_add]; omega) (two (by linarith))
  · exact two (by linarith [Nat.zero_le (s * (χ * (2 * (a + 1))))])
  · exact two (by linarith)

end OneHardCode
