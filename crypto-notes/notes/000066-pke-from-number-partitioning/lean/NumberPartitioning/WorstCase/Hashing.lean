import NumberPartitioning.WorstCase.Scale
import NumberPartitioning.Solver.Basic
import Shared.Complexity.Bits.Binary

/-!
# Step 2: hashing and calling the solver

The sums `b` of Step 1 need not be uniform. We multiply them all by one random `ρ`, and add to each an offset `ξ` that
supplies a little more than the missing entropy. The results are nearly uniform, so the solver finds a relation among them.
The same signs, applied to the sums themselves, give a *combined element* `y`. It is small for the seminorm of Step 1, and
`ρ y` is near zero. Very few residues are small in both ways.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Finset Complexity Cryptography

variable {κ : Type} [Fintype κ] {q ω V : ℕ}

/-- The hash `ρ b + ξ`, where the offset has `ω` bits. -/
def hashed (ρ b : ZMod q) (ξ : Str ω) : ZMod q := ρ * b + num ξ

/-- The distribution of the hash of a draw from `ν`. -/
def hashes (ν : Law (ZMod q)) (ω : ℕ) (ρ : ZMod q) : Law (ZMod q) := (ν.prod (unif (Str ω))).map fun d => hashed ρ d.1 d.2

/-- The distribution of a **combined element**: give the solver hashed draws, and apply its signs to the draws. -/
def combined (S : Solver q κ 1) (ν : Law (ZMod q)) (ω : ℕ) (ρ : ZMod q) : Law (ZMod q) :=
  ((ν.prod (unif (Str ω))).iid κ).bind fun d =>
    (S fun i => hashed ρ (d i).1 (d i).2).map fun x => combination x fun i => (d i).1

variable [Fact q.Prime] (ν : Law (ZMod q))

/-! ## For most `ρ` the hashes are nearly uniform -/

theorem pr_offset_le (y : ZMod q) : ((unif (Str ω)).pr fun ξ => (num ξ : ZMod q) = y) ≤ 1 / q + 1 / 2 ^ ω := by
  have few : #{ξ : Str ω | (num ξ : ZMod q) = y} ≤ #(range (2 ^ ω / q + 1)) := by
    refine card_le_card_of_injOn (num · / q)
      (fun ξ _ => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (num_lt ξ).le))))
      fun ξ hξ ξ' hξ' (quotient : num ξ / q = num ξ' / q) => num_injective ?_
    have remainder := congrArg ZMod.val ((mem_filter.1 (mem_coe.1 hξ)).2.trans (mem_filter.1 (mem_coe.1 hξ')).2.symm)
    rw [ZMod.val_natCast, ZMod.val_natCast] at remainder
    rw [← Nat.div_add_mod (num ξ) q, quotient, remainder, Nat.div_add_mod]
  have strings : (Fintype.card (Str ω) : ℝ) = 2 ^ ω := by simp
  rw [pr_unif, strings, div_le_iff₀ (by positivity)]
  calc _ ≤ ((2 ^ ω / q : ℕ) : ℝ) + 1 := by rw [card_range] at few; exact_mod_cast few
    _ ≤ (2 ^ ω : ℕ) / (q : ℝ) + 1 := by linarith [Nat.cast_div_le (α := ℝ) (m := 2 ^ ω) (n := q)]
    _ = _ := by rw [add_mul, one_div_mul_cancel (by positivity)]; push_cast; ring

/-- Different draws collide for one value of `ρ`, and equal draws collide only if their offsets do. -/
theorem ex_collision_hashes_le : ((unif (ZMod q)).ex fun ρ => (hashes ν ω ρ).collision) ≤ 1 / q + ν.collision / 2 ^ ω := by
  have pair (b b' : ZMod q) (ξ : Str ω) :
      ((unif (ZMod q)).ex fun ρ => (unif (Str ω)).pr fun ξ' => hashed ρ b' ξ' = hashed ρ b ξ) ≤
        1 / q + (if b' = b then 1 else 0) / 2 ^ ω := by
    split_ifs with same
    · exact Law.ex_le_const _ fun ρ => by simpa only [same, hashed, add_right_inj] using pr_offset_le (num ξ : ZMod q)
    · refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun ξ' => ?_)
      calc ((unif (ZMod q)).pr fun ρ => hashed ρ b' ξ' = hashed ρ b ξ)
          ≤ (unif (ZMod q)).pr (· = (num ξ - num ξ') / (b' - b)) :=
            Law.pr_mono _ fun ρ h => eq_div_of_mul_eq (sub_ne_zero.2 same) (by unfold hashed at h; linear_combination h)
        _ = _ := by rw [pr_unif_eq, ZMod.card, zero_div, add_zero]
  calc _ = ν.ex fun b => (unif (Str ω)).ex fun ξ => ν.ex fun b' =>
          (unif (ZMod q)).ex fun ρ => (unif (Str ω)).pr fun ξ' => hashed ρ b' ξ' = hashed ρ b ξ :=
        Law.ex_comm (unif (ZMod q)) ((ν.prod (unif (Str ω))).prod ν)
          fun ρ d => (unif (Str ω)).pr fun ξ' => hashed ρ d.2 ξ' = hashed ρ d.1.1 d.1.2
    _ ≤ ν.ex fun b => 1 / q + ν.mass b / 2 ^ ω := ν.ex_mono fun b => Law.ex_le_const _ fun ξ =>
        (ν.ex_mono fun b' => pair b b' ξ).trans (by rw [Law.ex_add, Law.ex_const, Law.ex_div_const, ← Law.pr_eq]; rfl)
    _ = _ := by rw [Law.ex_add, Law.ex_const, Law.ex_div_const]; rfl

theorem pr_hashes_far_le {η : ℝ} (hη : 0 < η) :
    ((unif (ZMod q)).pr fun ρ => ¬Close η (hashes ν ω ρ) (unif (ZMod q))) ≤ q * ν.collision / 2 ^ ω / (2 * η) ^ 2 := by
  have mean : ((unif (ZMod q)).ex fun ρ => (2 * statDist (hashes ν ω ρ) (unif (ZMod q))) ^ 2) ≤ q * ν.collision / 2 ^ ω := by
    refine (Law.ex_mono _ fun ρ => statDist_unif_sq_le_collision _).trans ?_
    have := mul_le_mul_of_nonneg_left (ex_collision_hashes_le (ω := ω) ν) q.cast_nonneg
    rw [mul_add, mul_one_div_cancel (Nat.cast_ne_zero.2 (NeZero.ne q)), ← mul_div_assoc] at this
    rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ZMod.card]
    linarith
  refine le_trans (Law.pr_mono _ fun ρ far => ?_) ((Law.pr_gt_le _ (fun _ => sq_nonneg _) (by positivity)).trans
    (div_le_div_of_nonneg_right mean (sq_nonneg (2 * η))))
  rw [← statDist_le_iff, not_le] at far
  exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero

/-! ## For most `ρ` few residues are small in two ways -/

theorem ex_card_twoWays_le (ℓ : AddGroupSeminorm (ZMod q)) (pos : 0 < V) :
    ((unif (ZMod q)).ex fun ρ => #(unitBall (twoWays ℓ ρ V))) ≤ 1 + #(unitBall ℓ) * ((2 * V + 1) / q : ℝ) := by
  have ball (ρ : ZMod q) : unitBall (twoWays ℓ ρ V) = {y ∈ unitBall ℓ | distanceToZero (ρ * y) ≤ V} := by
    ext y; simp [twoWays_le_iff pos]
  have near (y : ZMod q) :
      ((unif (ZMod q)).pr fun ρ => distanceToZero (ρ * y) ≤ V) ≤ (if y = 0 then 1 else 0) + (2 * V + 1) / q := by
    split_ifs with zero
    · exact le_add_of_le_of_nonneg (Law.pr_le_one _ _) (by positivity)
    · rw [zero_add]
      exact (pr_unif_equiv (Equiv.mulRight₀ y zero) fun z => distanceToZero z ≤ V).trans_le (pr_distanceToZero_le V)
  simp only [ball]
  rw [Law.ex_card_filter _ _ fun y ρ => distanceToZero (ρ * y) ≤ V]
  exact (sum_le_sum fun y _ => near y).trans (by simp [sum_add_distrib])

/-! ## Combined elements are small in two ways -/

theorem twoWays_combination_le {ℓ : AddGroupSeminorm (ZMod q)} {ρ : ZMod q} {ε : ℝ} {b : κ → ZMod q} {ξ : κ → Str ω}
    {x : κ → Coeff 1} (pos : 0 < V) (wide : 2 ^ ω ≤ ε * V) (small : ∀ i, ℓ (b i) ≤ ε)
    (relation : combination x (fun i => hashed ρ (b i) (ξ i)) = 0) :
    twoWays ℓ ρ V (combination x b) ≤ Fintype.card κ * ε := by
  have offsets : ρ * combination x b = -combination x fun i => (num (ξ i) : ZMod q) := by
    rw [eq_neg_iff_add_eq_zero, ← relation, combination, combination, combination, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold hashed; ring
  have offset (i : κ) : distanceToZero (num (ξ i) : ZMod q) ≤ ε * V :=
    (distanceToZero_natCast_le (num_lt (ξ i)).le).trans (by exact_mod_cast wide)
  rw [twoWays_le_iff pos, offsets, map_neg_eq_map]
  exact ⟨by simpa using seminorm_combination_le ℓ x small,
    by simpa [mul_assoc] using seminorm_combination_le distanceToZero x offset⟩

/-- A combined element is small unless the solver fails or one of the draws is large. -/
theorem pr_combined_large_le (S : Solver q κ 1) (ℓ : AddGroupSeminorm (ZMod q)) {ρ : ZMod q} {ε η : ℝ} (pos : 0 < V)
    (wide : 2 ^ ω ≤ ε * V) (close : Close η (hashes ν ω ρ) (unif (ZMod q))) :
    ((combined S ν ω ρ).pr fun y => Fintype.card κ * ε < twoWays ℓ ρ V y) ≤
      failureRate S + Fintype.card κ * (η + ν.pr fun b => ε < ℓ b) := by
  let draws := (ν.prod (unif (Str ω))).iid κ
  have fails : (draws.ex fun d => (S fun i => hashed ρ (d i).1 (d i).2).pr fun x =>
      ¬IsRelation (fun i => hashed ρ (d i).1 (d i).2) x) ≤ failureRate S + Fintype.card κ * η := by
    have := (close.iid κ).abs_ex_sub_le (φ := fun a => (S a).pr fun x => ¬IsRelation a x) (fun _ => Law.pr_nonneg _ _)
      fun _ => Law.pr_le_one _ _
    rw [← unif_fun, hashes, Law.iid, Law.pi_map] at this
    exact sub_le_iff_le_add'.1 (le_of_abs_le this)
  have large : (draws.pr fun d => ∃ i, ε < ℓ (d i).1) ≤ Fintype.card κ * ν.pr fun b => ε < ℓ b :=
    Law.pr_exists_le_card_mul_const _ fun i => le_of_eq <|
      (Law.pr_pi_apply (fun _ : κ => ν.prod (unif (Str ω))) i fun d => ε < ℓ d.1).trans
        (congrArg (fun μ : Law (ZMod q) => μ.pr fun b => ε < ℓ b) (ν.prod_map_fst (unif (Str ω))))
  rw [mul_add, ← add_assoc]
  refine le_trans ?_ (add_le_add fails large)
  rw [draws.pr_eq, ← Law.ex_add, combined, Law.pr_bind]
  refine Law.ex_mono _ fun d => ?_
  split_ifs with some
  · exact le_add_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _)
  · rw [add_zero, Law.pr_map]
    exact Law.pr_mono _ fun x big relation =>
      big.not_ge (twoWays_combination_le pos wide (fun i => not_lt.1 fun h => some ⟨i, h⟩) relation.2)

/-! ## The step -/

/-- Draws from `μ` are *confined* if, for some seminorm whose unit ball has fewer than `D ^ r` points, a draw has size at
most `1 / (r D)` except with probability `1 / (2 r)`. -/
def IsConfined (μ : Law (ZMod q)) (D r : ℕ) : Prop :=
  ∃ ℓ : AddGroupSeminorm (ZMod q), #(unitBall ℓ) < D ^ r ∧ (μ.pr fun y => 1 / (r * D) < ℓ y) ≤ 1 / (2 * r)

/-- The offsets have to cover about `D ^ 4` times the gap between the likely values of `ν`. -/
theorem exists_width {m D : ℕ} (hq : q ≤ 2 ^ m) (pos : 0 < D) (hD : D ≤ q) :
    ∃ ω ≤ 5 * m + 1, D ^ 4 * (q * ν.collision) ≤ 2 ^ ω ∧ 2 ^ ω ≤ 2 * (D ^ 4 * (q * ν.collision)) := by
  have gap : 1 ≤ q * ν.collision := by simpa using one_le_card_mul_collision ν
  obtain ⟨n, lower, upper⟩ :=
    exists_nat_pow_near (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 4) (Nat.one_le_cast.2 pos)) gap) one_lt_two
  have collision := ν.collision_le ν.mass_le_one
  have nonneg := ν.collision_nonneg
  have hq' : (q : ℝ) ≤ 2 ^ m := by exact_mod_cast hq
  have hD' : (D : ℝ) ≤ 2 ^ m := by exact_mod_cast hD.trans hq
  have bound : (2 : ℝ) ^ n ≤ 2 ^ (5 * m) :=
    calc _ ≤ ((2 : ℝ) ^ m) ^ 4 * (2 ^ m * 1) := lower.trans (by gcongr)
      _ = _ := by ring
  exact ⟨n + 1, Nat.succ_le_succ ((pow_le_pow_iff_right₀ one_lt_two).1 bound), upper.le, by rw [pow_succ]; linarith⟩

/-- **Step 2.** At a scale of slow growth, and with offsets of the right width, half of all `ρ` make the combined elements
confined. -/
theorem hashing_confines {m D r : ℕ} {S : Solver q κ 1} (slow : GrowsSlowly ν (D ^ (r - 7)) (2 * m / (D ^ 8 : ℕ)))
    (reliable : failureRate S ≤ 1 / (4 * r)) (short : Fintype.card κ ≤ D) (hm : 0 < m) (hr : 7 ≤ r) (large : 52 * m * r ≤ D)
    (hD : D ≤ q) (hq : q ≤ 2 ^ m) : ∃ ω < D, 1 / 2 ≤ (unif (ZMod q)).pr fun ρ => IsConfined (combined S ν ω ρ) D r := by
  obtain ⟨ℓ, ball, mean⟩ := slow
  have m_le : 52 * m * 7 ≤ D := (Nat.mul_le_mul_left _ hr).trans large
  have r_le : (52 * 1 * r : ℝ) ≤ D := by exact_mod_cast (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 52 hm)).trans large
  have r_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have D_pos : (0 : ℝ) < D := by linarith
  have q_pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  obtain ⟨ω, hω, wide, narrow⟩ := exists_width ν hq (by omega) hD
  have V_pos : 0 < r * D ^ 2 * 2 ^ ω := by have := Nat.cast_pos.1 D_pos; positivity
  have far : ((unif (ZMod q)).pr fun ρ => ¬Close (1 / (8 * r * D)) (hashes ν ω ρ) (unif (ZMod q))) ≤ 1 / 4 :=
    calc _ ≤ q * ν.collision / 2 ^ ω / (2 * (1 / (8 * r * D))) ^ 2 := pr_hashes_far_le ν (by positivity)
      _ = D ^ 4 * (q * ν.collision) / 2 ^ ω * (4 * r / D) ^ 2 := by field_simp; ring
      _ ≤ 1 * (1 / 2) ^ 2 := mul_le_mul ((div_le_one (by positivity)).2 wide)
          (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ D_pos).2 (by linarith)) 2) (by positivity) zero_le_one
      _ = _ := by norm_num
  have crowded : ((unif (ZMod q)).pr fun ρ => (D : ℝ) ^ r ≤ #(unitBall (twoWays ℓ ρ (r * D ^ 2 * 2 ^ ω)))) ≤ 1 / 4 := by
    refine (Law.pr_ge_le _ (fun _ => Nat.cast_nonneg _) (by positivity)).trans ((div_le_iff₀ (by positivity)).2
      ((ex_card_twoWays_le ℓ V_pos).trans ?_))
    generalize #(unitBall ℓ) = B at ball
    have V_le : (1 : ℝ) ≤ r * D ^ 2 * 2 ^ ω := by exact_mod_cast V_pos
    have one : (1 : ℝ) ≤ r * (D ^ 6 * D ^ (r - 7)) := by
      exact_mod_cast (by have := Nat.cast_pos.1 D_pos; positivity : 0 < r * (D ^ 6 * D ^ (r - 7)))
    calc _ ≤ 1 + B * (3 * (r * D ^ 2 * 2 ^ ω) / q : ℝ) := by gcongr; push_cast; linarith
      _ ≤ 1 + B * (3 * (r * D ^ 2 * (2 * (D ^ 4 * (q * ν.collision)))) / q) := by gcongr
      _ = 1 + 6 * r * D ^ 6 * (B * ν.collision) := by field_simp; ring
      _ ≤ 1 + 6 * r * D ^ 6 * (2 * D ^ (r - 7)) := by gcongr
      _ ≤ 1 / 4 * (52 * 1 * r * (D ^ 6 * D ^ (r - 7))) := by linarith
      _ ≤ 1 / 4 * (D * (D ^ 6 * D ^ (r - 7))) := by gcongr
      _ = _ := by rw [← pow_add, ← pow_succ', show 6 + (r - 7) + 1 = r by omega]
  have rarely : (ν.pr fun b => 1 / (r * D ^ 2) < ℓ b) ≤ 1 / (8 * r * D) := by
    have large' : (52 * m * r : ℝ) ≤ D := by exact_mod_cast large
    calc _ ≤ ν.pr fun b => (1 / (r * D ^ 2) : ℝ) ^ 2 < ℓ b ^ 2 :=
          ν.pr_mono fun b h => pow_lt_pow_left₀ h (by positivity) two_ne_zero
      _ ≤ 2 * m / (D ^ 8 : ℕ) / (1 / (r * D ^ 2) : ℝ) ^ 2 :=
          (ν.pr_gt_le (fun _ => sq_nonneg _) (by positivity)).trans (div_le_div_of_nonneg_right mean (sq_nonneg _))
      _ = 52 * m * r * (52 * 1 * r) ^ 2 * (16 / 52 ^ 3) / D ^ 3 / (8 * r * D) := by push_cast; field_simp; ring
      _ ≤ D * D ^ 2 * 1 / D ^ 3 / (8 * r * D) := by gcongr; norm_num
      _ = _ := by field_simp
  refine ⟨ω, by omega, ?_⟩
  suffices ((unif (ZMod q)).pr fun ρ => ¬IsConfined (combined S ν ω ρ) D r) ≤ 1 / 4 + 1 / 4 by
    rw [Law.pr_not] at this; linarith
  refine (Law.pr_le_add _ fun ρ unconfined => ?_).trans (add_le_add far crowded)
  by_contra! good
  refine unconfined ⟨twoWays ℓ ρ (r * D ^ 2 * 2 ^ ω), by exact_mod_cast good.2, ?_⟩
  have short' : (Fintype.card κ : ℝ) ≤ D := Nat.cast_le.2 short
  have threshold : Fintype.card κ * (1 / (r * D ^ 2) : ℝ) ≤ 1 / (r * D) :=
    (mul_le_mul_of_nonneg_right short' (by positivity)).trans (le_of_eq (by field_simp))
  calc _ ≤ failureRate S + Fintype.card κ * (1 / (8 * r * D) + ν.pr fun b => 1 / (r * D ^ 2) < ℓ b) :=
        (Law.pr_mono _ fun _ h => threshold.trans_lt h).trans
          (pr_combined_large_le ν S ℓ V_pos (le_of_eq (by push_cast; field_simp)) good.1)
    _ ≤ 1 / (4 * r) + D * (1 / (8 * r * D) + 1 / (8 * r * D)) := add_le_add reliable
        (mul_le_mul short' (by linarith) (add_nonneg (by positivity) (Law.pr_nonneg _ _)) D_pos.le)
    _ = _ := by field_simp; ring

end NumberPartitioning.WorstCase
