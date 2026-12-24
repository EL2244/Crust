import CollisionMemory.Attained.Statements
import CollisionMemory.Attained.Search
import Shared.LinearAlgebra.Logb

/-! # A table and Grover's search attain the curve for one collision -/

noncomputable section
namespace CollisionMemory
open Shared.Quantum Finset Search

/-- The two registers and a table of `s` values fit in `6 s lg N` qubits. -/
theorem Search.exists_qubits {N s : ℕ} (two_le : 2 ≤ N) (pos : 1 ≤ s) :
    ∃ S : ℕ, Fintype.card ((Fin N × Fin N) × (Fin s → Fin N)) ≤ 2 ^ S ∧ S ≤ 6 * s * Real.logb 2 N := by
  have s_real : (1 : ℝ) ≤ s := Nat.one_le_cast.2 pos
  have bits := Real.clog_two_lt_logb_add_one N
  have one_bit : 1 ≤ Real.logb 2 N := Real.one_le_logb one_lt_two (mod_cast two_le)
  refine ⟨Nat.clog 2 N * (s + 2), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
    exact le_of_eq_of_le (by ring) (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two N) _)
  · push_cast
    exact (mul_le_mul (show (Nat.clog 2 N : ℝ) ≤ 2 * Real.logb 2 N by linarith)
      (show (s : ℝ) + 2 ≤ 3 * s by linarith) (by linarith) (by linarith)).trans_eq (by ring)

theorem table_and_search : TableAndSearch := by
  refine ⟨1 / 10000, by norm_num, 6, fun N s _ two_le s_pos cube => ?_⟩
  have half := two_mul_le_of_cube_le two_le cube
  have : Nonempty (Fin s) := ⟨⟨0, s_pos⟩⟩
  obtain ⟨pos⟩ : Nonempty (Fin s ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have apart (i : Fin s) : pos i ∉ (univ.map pos)ᶜ := by simp
  obtain ⟨q, φ, few, -, search, success⟩ := exists_search (Y := Fin N) 0 pos.injective apart (by simp; omega) (by
    simp only [card_compl, card_map, card_univ, Fintype.card_fin]
    have := Nat.le_mul_of_pos_right (N - s) s_pos
    omega)
  obtain ⟨first, step, unit, unitary, final⟩ := (turns_table 0 pos).trans search
  obtain ⟨S, fits, space⟩ := exists_qubits two_le s_pos
  have table : (s : ℝ) ≤ √(N / s) := Real.le_sqrt_of_sq_le ((le_div_iff₀ (Nat.cast_pos.2 s_pos)).2 (by exact_mod_cast cube))
  simp only [Fintype.card_fin] at few final
  refine ⟨⟨Fin s → Fin N, s + q, _, unit.isState_mulVec (isState_resting 0 0), step, unitary, found pos⟩, S,
    by push_cast; linarith [Real.sqrt_nonneg (N / s)], fits, space, success.trans (Law.ex_mono _ fun f => ?_)⟩
  refine le_of_le_of_eq ?_ (congrArg (outcomeProb · fun z => IsCollision f (found pos z)) (final f))
  refine (outcomeProb_mono _ fun x hit => Hit.isCollision hit apart).trans_eq ?_
  classical
  simpa only [outcomeProb_eq, mul_ite, mul_one, mul_zero] using
    (sum_holding (φ f) f (f ∘ pos) fun z => if IsCollision f (found pos z) then 1 else 0).symm

end CollisionMemory
