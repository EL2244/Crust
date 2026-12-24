import LubyRackoffSix.Middle.CountingWitnesses

/-!
# The sum of the six cases (the end of Section 6.4)

Only arithmetic is left. With `ρ = q/N ≤ 1/24` and `S ≤ N/8`, the density `z` is at most `1/12`, so all the series converge
quickly.
-/

noncomputable section
namespace LubyRackoffSix.Words
open Finset

/-- The sum of cases (a), (b), (d) and (e). Here `Γ = 1/((1 - 3z)(1 - z))`, and `W` and `C` are divided by `N`. -/
private theorem paths_le {ρ z Γ W C : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1 / 24) (z0 : ρ ≤ z) (z1 : z ≤ 1 / 12) (W0 : 0 ≤ W) (C0 : 0 ≤ C)
    (Γ0 : 0 ≤ Γ) (Γ1 : Γ ≤ 16 / 11) (series : Γ * ((1 - 3 * z) * (1 - z)) = 1) :
    2 * Γ * z ^ 2 + Γ * W + C + (Γ - 1) * (z + W + C) ≤ 36 / 5 * ρ ^ 2 + 2 * (z - ρ) + 2 * W + 3 / 2 * C := by
  have tail : Γ - 1 ≤ 4 * z * Γ := by nlinarith only [series, mul_nonneg Γ0 (sq_nonneg z)]
  have near : Γ ≤ 6 / 5 + 7 * (z - ρ) := by nlinarith only [tail, Γ0, Γ1, ρ1, z0]
  have square : z ^ 2 ≤ ρ ^ 2 + (z - ρ) / 8 := by nlinarith only [z0, z1, ρ1]
  have small : z ^ 2 ≤ 1 / 144 := by nlinarith only [ρ0, z0, z1]
  linarith [mul_le_mul_of_nonneg_right tail (ρ0.trans z0), mul_le_mul_of_nonneg_right near (sq_nonneg z),
    mul_le_mul_of_nonneg_right small (sub_nonneg.2 z0), mul_le_mul_of_nonneg_right Γ1 W0, mul_le_mul_of_nonneg_right Γ1 C0]

variable {G H ι : Type} [Fintype ι] [Group G] [Fintype G] (w : Words ι G H) {N : ℕ}

/-- **The witnesses are light.** -/
theorem sum_weight_witness_le (pos : 0 < N) (few : 24 * Fintype.card ι ≤ N) (uncrowded : crowding w.l / N ≤ 1 / 8) :
    (∑ t, ∑ j, 𝟙[w.r t ≠ w.r j] * weight N (w.witnesses t j)) / N ≤
      10 * (Fintype.card ι / N) ^ 2 + badLuck w.a w.l w.r / N := by
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 pos
  set ρ : ℝ := Fintype.card ι / N with hρ
  set S := crowding w.l / N with hS
  let z := w.density N
  let z₃ := (∑ i, classSize w.l i ^ 2) / N
  let W := relatedness w.l w.r / N
  let C := forcedCollisions w.a w.l w.r / N
  let γ side := w.gain N (allowedTypes side)
  let fork side := γ side * (2 * ((allowedTypes side).card * γ side) + ((allowedTypes side).card * γ side) ^ 2 * z₃)
  -- The inequalities (6.2).
  have ρ0 : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) N0.le
  have ρ1 : ρ ≤ 1 / 24 := (div_le_iff₀ N0).2 (by linarith [show (24 * Fintype.card ι : ℝ) ≤ N by exact_mod_cast few])
  have W0 : 0 ≤ W := div_nonneg (relatedness_nonneg _ _) N0.le
  have C0 : 0 ≤ C := div_nonneg (forcedCollisions_nonneg _ _ _) N0.le
  have z0 : ρ ≤ z :=
    div_le_div_of_nonneg_right (by simpa using sum_le_sum fun i (_ : i ∈ univ) => one_le_classSize w.l i) N0.le
  have z1 : z ≤ ρ + S / 3 := by
    have each i (_ : i ∈ univ) : classSize w.l i ≤ 1 + (classSize w.l i ^ 2 - 1) / 3 := by
      classical
      obtain ⟨k, hk⟩ : ∃ k : ℕ, classSize w.l i = k := ⟨_, sum_ind_eq_card _⟩
      obtain h | h : (k : ℝ) ≤ 1 ∨ (2 : ℝ) ≤ k := by exact_mod_cast (by omega : k ≤ 1 ∨ 2 ≤ k)
      all_goals rw [hk]; nlinarith only [h]
    refine (div_le_div_of_nonneg_right (sum_le_sum each) N0.le).trans_eq ?_
    rw [sum_add_distrib, ← sum_div, ← crowding, sum_const, card_univ, nsmul_eq_mul, hρ, hS]
    ring
  have z₃_eq : z₃ = ρ + S := by simp [z₃, hρ, hS, crowding, ← add_div]
  have sparse : 3 * w.density N < 1 := show 3 * z < 1 by linarith
  have γ0 side : 0 < γ side := gain_pos _ sparse
  have three : γ false = 1 + 3 * z * γ false := by simpa [γ, allowedTypes] using gain_eq (allowedTypes false) sparse
  have one : γ true = 1 + z * γ true := by simpa [γ, allowedTypes] using gain_eq (allowedTypes true) sparse
  have z2 : z ≤ 1 / 12 := by linarith
  have γ₃ : γ false ≤ 4 / 3 := by nlinarith only [three, z2, γ0 false]
  have γ₁ : γ true ≤ 12 / 11 := by nlinarith only [one, z2, γ0 true]
  -- The forks.
  have z₃0 : 0 ≤ z₃ := by linarith
  have z₃1 : z₃ ≤ 1 / 6 := by linarith
  have relatedFork side : ρ * fork side * W ≤ 1 / 24 * (4 / 3 * (2 * (3 * (4 / 3)) + (3 * (4 / 3)) ^ 2 * (1 / 6))) * W := by
    have : γ side ≤ 4 / 3 := by cases side <;> linarith
    have := γ0 side
    have k0 : (0 : ℝ) ≤ (allowedTypes side).card := Nat.cast_nonneg _
    have k1 : ((allowedTypes side).card : ℝ) ≤ 3 := by exact_mod_cast (allowedTypes side).card_le_univ
    simp only [fork]
    generalize ((allowedTypes side).card : ℝ) = k at k0 k1
    gcongr
  have overlapFork : γ false ^ 3 * (ρ * z₃) ≤ (4 / 3) ^ 3 * (ρ ^ 2 + S / 24) :=
    mul_le_mul (pow_le_pow_left₀ (γ0 _).le γ₃ 3) (by nlinarith only [z₃_eq, ρ0, ρ1, z0, z1]) (mul_nonneg ρ0 z₃0) (by norm_num)
  -- The paths.
  have paths := paths_le ρ0 ρ1 z0 z2 W0 C0 (mul_pos (γ0 false) (γ0 true)).le
    ((mul_le_mul γ₃ γ₁ (γ0 _).le (by norm_num)).trans (by norm_num))
    (by linear_combination γ true * (1 - z) * three + one)
  have energy := mul_le_mul_of_nonneg_left w.energy_le (a := γ false * γ true - 1) (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le
    (by nlinarith only [three, ρ0, z0, γ0 false]) (by nlinarith only [one, ρ0, z0, γ0 true])))
  calc _ ≤ (z - ρ) + (2 * (γ false * γ true) * z ^ 2 + γ false * γ true * W + C + (γ false * γ true - 1) * (z + W + C)) +
        ρ * fork false * W + ρ * fork true * W + γ false ^ 3 * (ρ * z₃) := by
        have times {x y : ℝ} (h : x ≤ y) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card ι))
        have cases := (sum_weight_witness_le_cases (w := w) (N := N)).trans <|
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
            (sum_weight_luckyPath_le sparse (Q := fun _ => .cycle) fun _ _ _ => weight_single _))
            (sum_weight_relatedPath_le sparse))
            (times (sum_weight_relatedFork_le sparse)))
            (times (sum_weight_relatedFork_le sparse)))
            ((sum_weight_sameValue_le sparse).trans (add_le_add le_rfl energy)))
            (sum_weight_luckyPath_le sparse (Q := w.overlap) fun _ _ _ => weight_single _))
            (times (sum_weight_overlapFork_le sparse))
        refine (div_le_div_of_nonneg_right cases N0.le).trans_eq ?_
        simp only [fork, γ, z, z₃, W, C, hρ, density]
        ring
    _ ≤ 10 * ρ ^ 2 + (8 * S + 5 * W + 3 / 2 * C) := by linarith [relatedFork false, relatedFork true, sq_nonneg ρ]
    _ = _ := by simp only [badLuck, hS, W, C]; ring

end LubyRackoffSix.Words
