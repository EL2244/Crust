import Vrf.Math.Torus.Witness
/-! # Exact values for the definitions under Lemma 1 -/
noncomputable section
namespace Vrf.Torus
open Digest Finset

/-- The chance is the share of the points. -/
theorem chance_pin {α : Type} [Fintype α] [Nonempty α] (E : Finset α) : chance (E : Set α) = (#E : ℝ) / Fintype.card α := by
  classical
  rw [chance_eq]; simp
/-- A product, a sum of sizes, a centred residue and a cell that wraps round, in degree 2 modulo 10. -/
theorem values : dot (q := 10) ![.of ![1, 2], .of ![3, 0]] ![.of ![1, -1], (.of ![0, 2] : Poly 2 ℤ)] = .of ![3, 7] ∧
    l1 (.of ![1, -2] : Poly 2 ℤ) = 3 ∧
    (∀ y : Poly 2 (ZMod 10), Small 1 y ↔ ∀ u, y u = 9 ∨ y u = 0 ∨ y u = 1) ∧
    ∀ y : Poly 2 (ZMod 10), InCells {1} ![0, 9] ![1, 2] y ↔ y 1 = 9 ∨ y 1 = 0 := by
  refine ⟨by decide, by decide, fun y => forall_congr' fun u => ?_, fun y => ?_⟩
  · generalize y u = a; norm_cast; revert a; decide
  · simp only [InCells, mem_singleton, forall_eq]; generalize y 1 = a; revert a; decide
/-- The tail condition fails at b = 17, so 17.5 is within a half of the least factor at d = 256. -/
theorem not_factor : ¬ Factor 256 17 := fun h => by
  have h1 : Real.exp 1 ^ 34 ≤ (1024 : ℝ) ^ 5 := (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 34).trans (by norm_num)
  have h2 : Real.exp (34 / 5) ≤ 1024 := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) (by
    rw [← Real.exp_nat_mul] at h1 ⊢; exact le_of_eq_of_le (by norm_num) h1)
  have h3 : Real.exp (-(34 / 5)) < Real.exp (-6 * 17 ^ 2 / (256 : ℕ)) := Real.exp_lt_exp.2 (by norm_num)
  rw [Real.exp_neg] at h3
  have h4 := (inv_anti₀ (Real.exp_pos _) h2).trans_lt h3
  have := h.2
  push_cast at this h4; linarith
/-- The tail condition written out. -/
theorem factor_iff (d : ℕ) (b : ℝ) : Factor d b ↔ 0 ≤ b ∧ 4 * d * Real.exp (-6 * b ^ 2 / d) ≤ 1 :=
  and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
theorem chance_one {q : ℕ} [NeZero q] (E : Set (ZMod q)) :
    chance {a : Fin 1 → Poly 256 (ZMod q) | ∀ u, dot a (fun _ => 1) u ∈ E} = chance E ^ 256 := by
  have e (a : Fin 1 → Poly 256 (ZMod q)) : dot a (fun _ => 1) = a 0 := by simp [dot]
  have := chance_pi fun _ : Fin 1 => {y : Fin 256 → ZMod q | ∀ u, y u ∈ E}
  rw [chance_pi fun _ => E] at this
  simp only [Fin.forall_fin_one, prod_const, card_univ, Fintype.card_fin, pow_one, Set.mem_ofPred_eq] at this
  simp only [e]
  exact this
/-- At x = (1) and q = 1000 the chance in Lemma 1 is (201/1000)^256, against the bound 2·(235/1000)^256. For cells of 7
residues it is (7/1000)^256, which is the bound of `cells`. At x = (0) the conclusion of Lemma 1 fails. -/
theorem exact : let x : Fin 1 → Poly 256 ℤ := fun _ => 1
    chance {a : Fin 1 → Poly 256 (ZMod 1000) | Small 100 (dot a x)} = (201 / 1000) ^ 256 ∧
    chance {a : Fin 1 → Poly 256 (ZMod 1000) | InCells univ (fun _ => 998) (fun _ => 7) (dot a x)} = (7 / 1000) ^ 256 ∧
    l1 (x 0) = 1 ∧
    ¬ chance {A : Fin 1 → Fin 1 → Poly 256 (ZMod 1000) | ∀ r, Small 100 (dot (A r) 0)} ≤
      (2 * ((2 * 100 + 35 * 1) / (1000 : ℕ)) ^ 256) ^ 1 := by
  refine ⟨?_, ?_, by decide +kernel, by rw [controls.2.2.2]; exact not_le.2 controls.2.2.1⟩
  · have := chance_one (q := 1000) (univ.filter fun y : ZMod 1000 => |y.valMinAbs| ≤ 100 : Finset _)
    rw [chance_pin, show #(univ.filter fun y : ZMod 1000 => |y.valMinAbs| ≤ 100) = 201 by decide +kernel, ZMod.card] at this
    refine (congrArg _ (Set.ext fun a => ?_)).trans (this.trans (by norm_num))
    simp only [Small, Set.mem_ofPred_eq, coe_filter, mem_univ, true_and]; norm_cast
  · have := chance_one (q := 1000) (univ.filter fun y : ZMod 1000 => ∃ j : ℕ, j < 7 ∧ y = 998 + j : Finset _)
    rw [chance_pin, show #(univ.filter fun y : ZMod 1000 => ∃ j : ℕ, j < 7 ∧ y = 998 + j) = 7 by decide +kernel, ZMod.card] at this
    refine (congrArg _ (Set.ext fun a => ?_)).trans (this.trans (by norm_num))
    simp only [InCells, Set.mem_ofPred_eq, coe_filter, mem_univ, true_and, forall_true_left]
end Vrf.Torus
