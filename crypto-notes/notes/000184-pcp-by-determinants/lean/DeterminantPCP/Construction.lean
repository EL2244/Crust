import DeterminantPCP.Arithmetization.PolyTime
import DeterminantPCP.Curve.Code
import DeterminantPCP.Minors.Coordinates
import DeterminantPCP.Verifier.System
import Shared.Complexity.Classes.Membership

/-!
# The construction

Theorem 8.2 is put together here. The curve gives a small space of matrices whose directions have rank one and mix. The circuit
becomes one identity between functions made of minors on that space, and the verifier checks the identity.
-/

noncomputable section

namespace DeterminantPCP

open Complexity

/-- The arithmetic behind the constant `5 / ℓ`. -/
theorem evading_bound {q j : ℕ} (hj : 3 ≤ j) (hq : q = 4 ^ j) : (1 / q + 4 / (2 ^ j - 1) : ℝ) ≤ 5 / 2 ^ j := by
  have large : (2 : ℝ) ^ 3 ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hj
  rw [hq, Nat.cast_pow, show ((4 : ℕ) : ℝ) = 2 * 2 by norm_num, mul_pow]
  generalize (2 : ℝ) ^ j = ℓ at large
  rw [div_add_div _ _ (by nlinarith) (by linarith), div_le_div_iff₀ (mul_pos (by nlinarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ ℓ by linarith) (show 0 ≤ ℓ * ℓ - 6 * ℓ + 1 by nlinarith)]

theorem smallSpace : SmallSpace := by
  intro F _ _ j hj hF s positive
  letI := Coded.ofFinite F
  obtain ⟨N, u, -, -, spec⟩ := ptime_squareCode F hj hF
  obtain ⟨-, short, code⟩ := spec s positive
  obtain ⟨V, H, small, diagonal, evading, rankOne⟩ := code.exists_subspace
  exact ⟨V, H, small.trans (by simpa using short), diagonal, evading.mono (evading_bound hj hF), rankOne⟩

/-- **Lemma 6.4 as an algorithm.** We find in polynomial time a space of `s × s` matrices with at most `ℓ⁵ s` coordinates off
the diagonal, and a list of directions in it that have rank one and are evading. -/
theorem exists_space {F α : Type} [Field F] [Fintype F] [Coded F] {e : α → Tree} {j : ℕ} (hj : 3 ≤ j)
    (hF : Fintype.card F = 4 ^ j) {s : α → ℕ} (hs : PTime e s) (positive : ∀ a, 1 ≤ s a) :
    ∃ (N m : α → ℕ) (B : ∀ a, Fin (s a) × Fin (s a) → Fin (m a) → F)
      (H : ∀ a, Fin (N a + 1) × F → Fin (s a) ⊕ Fin (m a) → F),
      PTime e N ∧ PTime e m ∧ PTime e B ∧ PTime e H ∧ (∀ a, m a ≤ (2 ^ j) ^ 5 * s a) ∧
      (∀ a, ∀ h ∈ (law (H a)).support, (toMatrix (B a) h).rank ≤ 1) ∧
      ∀ a, Evading F (law (H a)) (5 / 2 ^ j) := by
  obtain ⟨N, u, hN, hu, spec⟩ := ptime_squareCode F hj hF
  have hN : PTime e fun a => N (s a) := hN.polyTime.call hs
  have hu : PTime e fun a => u (s a) := hu.polyTime.call hs
  obtain ⟨m, pos, B, hm, hpos, hB, coordinates⟩ := exists_areCoordinates (e := e) (by polytime) (by polytime) hu
  refine ⟨fun a => N (s a), m, B, fun a => direction (u (s a)) (pos a), hN, hm, hB, by polytime,
    fun a => ?_, fun a h hh => ?_, fun a => ?_⟩
  · exact le_trans (by simpa using (coordinates a).card_le) (spec _ (positive a)).2.1
  · obtain ⟨ω, rfl⟩ := mem_support_law.1 hh
    exact (coordinates a).rank_direction ω
  · exact ((coordinates a).evading (spec _ (positive a)).2.2).mono (evading_bound hj hF)

/-- **Theorem 8.2.** -/
theorem algebraicPCP : AlgebraicPCP := by
  intro F _ _ _ j hj hF
  -- The wires are named by points of a cube of dimension `s`.
  obtain ⟨s, name, hs, hname, is_s, logarithmic, names⟩ :=
    exists_names (e := enc) (U := fun C : BooleanCircuit => Wire C.1 C.2.1) (by polytime)
  -- The cube lies in a space of matrices whose directions have rank one and are evading.
  obtain ⟨N, m, B, H, hN, hm, hB, hH, few, rankOne, evading⟩ := exists_space (by omega) hF hs fun C => by simp [is_s]
  -- The space has logarithmic dimension, so the verifier can write out the identity in polynomial time.
  have points : Listed enc fun C => Fin (s C) ⊕ Fin (m C) → F :=
    listed_vectors (by polytime) logarithmic (1 + (2 ^ j) ^ 5) fun C => by simpa [add_mul] using few C
  have vectors : Listed enc fun C => Fin 3 × (Fin (s C) ⊕ Fin (m C)) → F :=
    listed_vectors (by polytime) logarithmic (3 * (1 + (2 ^ j) ^ 5)) fun C => by simpa [mul_assoc, add_mul] using few C
  obtain ⟨hP, hZ⟩ := ptime_identity (by polytime) (by polytime) points
    (.finset (by polytime) (logarithmic.two_pow_of_le_mul 3 fun C => by simp [mul_comm])) hB
    (fun C => equations F C.2.2) (by apply ptime_unknown <;> polytime) (ptime_coefficient F) hname
  -- The verifier checks that the identity has a solution, which is so exactly when the circuit is satisfiable.
  obtain ⟨S, fast, size, checks⟩ := exists_system hj hF (by polytime) (by polytime) hH.listed points vectors H hH evading
    _ hP hZ fun C => identity_lowDegree (rankOne C)
  obtain ⟨k, size⟩ := size.le_poly_size
  refine ⟨S, k, fast.polyTime, fun C => ?_⟩
  obtain ⟨dimension, mixes, uniform, complete, sound⟩ := checks C
  refine ⟨⟨size C, ?_⟩, mixes, uniform, fun ⟨x, accepts⟩ => complete ?_, fun unsatisfiable => sound fun A G solved => ?_⟩
  · have wires : (C.1 + C.2.1 + 2).log2 + 1 = s C := by simp [is_s, add_assoc, add_comm 2]
    have large : 2 ≤ (2 ^ j) ^ 5 := (Nat.pow_le_pow_right two_pos (show 1 ≤ j by omega)).trans (Nat.le_self_pow (by omega) _)
    simp only [dimension, wires, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    nlinarith [few C, Nat.mul_le_mul_right (s C) large]
  · exact identity_hasLowDegreeSolution (rankOne C) (names C) (equations_solvedBy _ accepts)
  · exact unsatisfiable (satisfiable_of_solvedBy _ (solvedBy_of_identity _ (equations_injective _) (names C) solved))

end DeterminantPCP
