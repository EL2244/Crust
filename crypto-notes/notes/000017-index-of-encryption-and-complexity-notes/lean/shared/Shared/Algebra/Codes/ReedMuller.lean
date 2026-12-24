import Shared.Algebra.Codes.ReedMullerDefs
import Shared.Algebra.Codes.Dual
import Shared.Algebra.MvPolynomial.FiniteField

/-! # Reed–Muller codes: distance and dual

The dimension is `finrank_lowDegree`. -/

open Finset

namespace LinearCode

variable {σ F : Type*} [Field F] [Fintype F] [Fintype σ] [DecidableEq σ] {d e : ℕ}

/-- The Reed–Muller code of order `a (q - 1) + b` has relative distance at least `(q - b) / q ^ (a + 1)`. -/
theorem distanceAtLeast_reedMuller [DecidableEq F] (a b : ℕ) :
    (reedMuller σ F (a * (Fintype.card F - 1) + b)).DistanceAtLeast
      ((Fintype.card F - b : ℕ) * (Fintype.card F : ℝ) ^ Fintype.card σ / (Fintype.card F : ℝ) ^ (a + 1)) := by
  intro f hf h0
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.2 Fintype.card_pos) _)]
  exact_mod_cast HasDegreeLE.sub_mul_pow_le_card_mul_pow (mem_lowDegree.1 hf) h0

/-- The binary Reed–Muller code of order `d` has relative distance at least `2 ^ (-d)`. -/
theorem distanceAtLeast_reedMuller_two (d : ℕ) : (reedMuller σ (ZMod 2) d).DistanceAtLeast (2 ^ Fintype.card σ / 2 ^ d) := by
  refine (distanceAtLeast_reedMuller (σ := σ) (F := ZMod 2) d 0).mono (lowDegreeIn_mono (by simp)) (le_of_eq ?_)
  rw [ZMod.card, pow_succ]
  push_cast
  field_simp

/-- The Reed–Muller codes of orders `d` and `e` in `n` variables are dual to each other if `d + e + 1 = (q - 1) n`. -/
theorem dual_reedMuller (h : d + e + 1 = (Fintype.card F - 1) * Fintype.card σ) :
    (reedMuller σ F d).dual = reedMuller σ F e := by
  have le : reedMuller σ F e ≤ (reedMuller σ F d).dual := fun g hg f hf =>
    HasDegreeLE.sum_eq_zero (HasDegreeLEIn.mul (mem_lowDegree.1 hf) (mem_lowDegree.1 hg)) (by omega)
  -- Complementing the exponents matches the monomials of degree at most `e` with those of degree more than `d`.
  have rev (s : σ → Fin (Fintype.card F)) : ∑ i, ((s i).rev : ℕ) + ∑ i, (s i : ℕ) = d + e + 1 := by
    rw [← sum_add_distrib, h, mul_comm, ← card_univ (α := σ), ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i _ => by have := (s i).2; rw [Fin.val_rev]; omega
  have count : #{s : σ → Fin (Fintype.card F) | ∑ i, (s i : ℕ) ≤ e} = #{s : σ → Fin (Fintype.card F) | ¬∑ i, (s i : ℕ) ≤ d} := by
    refine card_bij' (fun s _ i => (s i).rev) (fun s _ i => (s i).rev) ?_ ?_ (by simp) (by simp) <;>
    · intro s hs
      have := rev s
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      omega
  have total := card_filter_add_card_filter_not (s := univ) fun s : σ → Fin (Fintype.card F) => ∑ i, (s i : ℕ) ≤ d
  have h1 := dim_add_dim_dual (reedMuller σ F d)
  have h2 : (reedMuller σ F d).dim = _ := finrank_lowDegree
  have h3 : (reedMuller σ F e).dim = _ := finrank_lowDegree
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at total
  rw [Fintype.card_fun] at h1
  have h4 : (reedMuller σ F e).dim = (reedMuller σ F d).dual.dim := by omega
  exact (Submodule.eq_of_le_of_finrank_eq le h4).symm

/-- The binary Reed–Muller code of order `d` has dual distance at least `2 ^ (d + 1)`. -/
theorem distanceAtLeast_dual_reedMuller_two (d : ℕ) : (reedMuller σ (ZMod 2) d).dual.DistanceAtLeast (2 ^ (d + 1)) := by
  rcases le_or_gt (Fintype.card σ) d with h | h
  · have top : reedMuller σ (ZMod 2) d = ⊤ :=
      top_unique fun f _ => mem_lowDegree.2 (HasDegreeLEIn.mono (hasDegreeLE_card f) (by simpa using h))
    rw [top, dual_top]
    exact fun c hc h0 => absurd ((Submodule.mem_bot _).1 hc) h0
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt h
  rw [dual_reedMuller (e := e) (by simp [he])]
  refine (distanceAtLeast_reedMuller_two e).mono le_rfl (le_of_eq ?_)
  rw [he, eq_div_iff (by positivity)]
  ring

end LinearCode
