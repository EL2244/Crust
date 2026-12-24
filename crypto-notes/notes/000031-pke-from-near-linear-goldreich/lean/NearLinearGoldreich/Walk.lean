import NearLinearGoldreich.Walk.FewStates
import NearLinearGoldreich.Walk.Sampling
import Foundations.Math.Sizes

/-! # Removing the noise (Section 8)

The chance of heads performs a random walk on few states (`Walk/FewStates`). It settles near 0 or 1 (`Walk/Chain`), and
none of its steps can be noticed (`Walk/Sampling`). `Walk/Notions` says what is claimed. -/
noncomputable section
namespace NearLinearGoldreich
open Pke

/-- A toss differs from its more likely outcome with probability equal to the distance from the nearer end. -/
theorem pr_heads_ne {D n : ℕ} [NeZero (2 * D)] (le : n ≤ 2 * D) :
    ((unif (Fin (2 * D))).pr fun c => heads n c ≠ if D < n then 1 else 0) = 1 / ((2 * D : ℕ) : ℝ) * (distance D n : ℕ) := by
  have inv := one_div_mul_cancel (Nat.cast_ne_zero (R := ℝ).2 (NeZero.ne (2 * D)))
  rw [Law.pr_not _ (heads n · = _), pr_heads le]
  generalize 1 / ((2 * D : ℕ) : ℝ) = x at *
  by_cases high : D < n
  · rw [ite_eq_left high, ite_eq_left rfl, show distance D n = 2 * D - n by unfold distance; omega, Nat.cast_sub le]
    linarith
  · rw [ite_eq_right high, ite_eq_right (by decide), show distance D n = n by unfold distance; omega]
    ring

/-- **Lemmas 8.1 and 8.2.** For the bias b = 1/M, a walk of 32 q/b² steps leaves errors of probability 2^-q. -/
theorem exists_walk {M q : ℕ} (hM : 0 < M) (hq : 0 < q) : Nonempty (Walk (1 / M) q (32 * q * M ^ 2)) := by
  obtain ⟨C, few⟩ := exists_chain hM (q * 2)
  replace few : Fintype.card C.State ≤ 32 * q * M ^ 2 :=
    calc _ ≤ (4 * q) * (8 * M) := few.trans (Nat.mul_le_mul (by omega) (by omega))
      _ = 32 * q * M := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero M)
  have long : 32 ≤ 32 * q * M ^ 2 := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have settles := C.ex_distance (h := 32 * q * M ^ 2) (q := q) hM (by rw [pow_mul]) (by ring)
  have pos : 0 < M * 2 ^ (q * 2) := by positivity
  generalize 32 * q * M ^ 2 = h at *
  generalize M * 2 ^ (q * 2) = D at *
  have : NeZero (2 * D) := ⟨by omega⟩
  have program (t : ℕ) (ht : t ≤ h) (φ : C.State → F2) : HasProg (fun w : V h => φ (C.run w t)) (h ^ 3) :=
    (C.hasProg_run t φ).mono (by monomial_bound long)
  have circuit (t : ℕ) (ht : t ≤ h) (φ : C.State → F2 → F2) : HasCirc (fun v : V h × F2 => φ (C.run v.1 t) v.2) (h ^ 8) := by
    refine (HasCirc.cases (f := fun y (v : V h × F2) => φ (C.run v.1 t) y) (a := Prod.snd) (IsProj.hasCirc (s := 0) (by fun_prop))
      fun y => (program t ht (φ · y)).hasCirc.comp_proj (f := Prod.fst) (by fun_prop)).mono ?_
    simp only [len_fun, len_F2, Fintype.card_fin, ZMod.card]
    have : h * 1 + 3 ≤ 2 * h := by omega
    monomial_bound long
  refine ⟨{ Coin := Fin (2 * D)
            toss := fun w => heads (C.chance (C.run w h))
            Dec := fun w => if D < C.chance (C.run w h) then 1 else 0
            program := program h le_rfl fun x => if D < C.chance x then 1 else 0
            hides := by intro _ _ _ _ _ _ _ _ _ Λ _ _ _ _ strings; exact C.all_steps hM Λ strings circuit
            settles := ?_ }⟩
  have le (x : C.State) : C.chance x ≤ 2 * D := le_trans (Nat.le_add_right ..) (C.small x).2
  simp only [pr_unif_prod, pr_heads_ne (le _), Law.ex_const_mul]
  refine (mul_le_mul_of_nonneg_left settles (by positivity)).trans_eq ?_
  rw [← mul_assoc, Nat.cast_mul, Nat.cast_two, one_div_mul_cancel (by positivity), one_mul]

end NearLinearGoldreich
