import AdviceCollisions.Amplitudes
import AdviceCollisions.Mean.Segment
import AdviceCollisions.Mean.Short
import Shared.LinearAlgebra.Logb

/-!
# Induction on the number of queries (Section 6.4)

A count of terms shows that computations with `S` queries have size at most `exp κ`, for `κ = 2 S ℓ`, on a disk of radius about
`1 / √S`. Each level of the induction joins `K` segments into one. The bound on the size stays the same, and the radius shrinks by
`K` and a logarithm.

The paper applies Bernstein's inequality once more at the end, to get a better bound on a smaller disk. We read that bound off the
Taylor coefficients of the last level.
-/

noncomputable section
namespace AdviceCollisions
open Finset CollisionMemory
variable {X Γ Kind : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] [Fintype Kind] {S K ℓ h : ℕ}

/-! ## The radii -/

/-- The inverse of the radius after `h` levels. -/
def Θ (S K ℓ h : ℕ) : ℝ := 22 * ℓ ^ 2 * K * √S * (512 * K * ℓ) ^ h

theorem Θ_succ : Θ S K ℓ (h + 1) = 512 * K * ℓ * Θ S K ℓ h := by rw [Θ, Θ, pow_succ' _ h, mul_left_comm]

theorem le_Θ (hℓ : 1 ≤ ℓ) (h : ℕ) : 22 * ℓ * K ^ (h + 1) * √S ≤ Θ S K ℓ h := by
  have ℓ_ge : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 hℓ
  calc _ = 22 * (ℓ * 1) * K * √S * (1 * K * 1) ^ h := by rw [mul_one, mul_one, one_mul]; ring
    _ ≤ _ := by rw [Θ, sq]; gcongr; norm_num

theorem sqrt_le_Θ (hK : 1 ≤ K) (hℓ : 1 ≤ ℓ) (h : ℕ) : 4 * √S ≤ Θ S K ℓ h :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (by omega : 4 ≤ 22 * ℓ) (Nat.one_le_pow (h + 1) K hK))
    (Real.sqrt_nonneg _)).trans (le_Θ hℓ h)

/-- The disk after `h` levels is already small enough for the surroundings at the next level. So the extra factor `K` in
front of `Θ` does not come back at each level. -/
theorem suitable_Θ {M : ℕ} (hS : 1 ≤ S) (hK : 1 ≤ K) (hℓ : 8 ≤ ℓ) (hM : M ≤ 2 ^ ℓ) (small : Θ S K ℓ h ≤ 2 ^ ℓ) :
    Suitable M S ℓ (K * (K ^ h * S)) (Θ S K ℓ h) := by
  have ℓ_ge : (8 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have root_ge := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hS)
  have root_le := sqrt_le_Θ (S := S) hK (by omega : 1 ≤ ℓ) h
  have one_le : 1 ≤ K * (K ^ h * S) := Nat.mul_pos hK (Nat.mul_pos (Nat.pow_pos hK) hS)
  have queries : (K * (K ^ h * S) : ℕ) * (22 * ℓ) ≤ √S * Θ S K ℓ h := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le_Θ (by omega) h) (Real.sqrt_nonneg _))
    rw [mul_left_comm √S, Real.mul_self_sqrt S.cast_nonneg]
    push_cast
    ring
  generalize K * (K ^ h * S) = d at one_le queries
  have log_le : Real.logb 2 d ≤ (ℓ + ℓ : ℕ) := (Real.logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 one_le)).2 <| by
    rw [pow_add]
    exact (le_mul_of_one_le_right d.cast_nonneg (by linarith)).trans
      (queries.trans (mul_le_mul (by linarith) small (by linarith) (by positivity)))
  rw [Nat.cast_add] at log_le
  exact ⟨hS, hℓ, hM, one_le, by linarith, small, (mul_le_mul_of_nonneg_left (by linarith) d.cast_nonneg).trans queries⟩

/-! ## The induction -/

namespace Mixture
variable (p : Mixture Γ Kind) {c : Clusters Γ} (rates : ∀ y, c.rate y ≤ 2 / Fintype.card Γ) {t : ℕ} {R : ℝ}
include rates

/-- **The base case** (Lemma 6.12). -/
theorem admissible_base (hℓ : 8 ≤ ℓ) (input : 2 * Fintype.card X * Fintype.card Γ < 2 ^ ℓ) (le_R : 4 * √S ≤ R) :
    Admissible (p.dial X c) S ℓ S R := by
  intro θ inside F _ G state
  have small : (‖θ‖ * √S) ^ 2 ≤ (1 / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left le_R (norm_nonneg θ)]) 2
  rw [mul_pow, Real.sq_sqrt S.cast_nonneg] at small
  have terms : (1 + 2 * Fintype.card X * Fintype.card Γ : ℕ) ≤ Real.exp ℓ :=
    le_trans (by exact_mod_cast (Nat.add_comm _ _).trans_le input) (two_pow_le_exp_natCast ℓ)
  calc _ ≤ (1 + 2 * Fintype.card X * Fintype.card Γ : ℕ) ^ S * Real.exp (8 * S) := by
        push_cast
        exact p.size_le_of_short rates state (by linarith)
    _ ≤ Real.exp ℓ ^ S * Real.exp (8 * S) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) terms S) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ : (8 : ℝ) ≤ ℓ) S.cast_nonneg]

/-- **Joining `K` segments** (Lemma 6.13). We add up what the segments contribute to the Taylor coefficients, and sum the series. -/
theorem join_segments (suitable : Suitable (Fintype.card X) S ℓ (K * t) R) (admissible : Admissible (p.dial X c) S ℓ t R) {θ : ℂ}
    (inside : ‖θ‖ * (512 * K * ℓ * R) ≤ 1) : (p.dial X c).SizeBound (K * t) S θ (8 + S * ℓ * (‖θ‖ * (512 * K * ℓ * R))) := by
  have coefficients (v : ℕ) (le : v ≤ K) : (p.dial X c).CoeffBound (v * t) S (v * (20 * S * ℓ * R)) (1 + v * (30 * ℓ * R)) := by
    induction v with
    | zero => simpa using Dial.CoeffBound.zero
    | succ v ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc]
      exact p.add_segment rates suitable admissible (Nat.succ_mul v t ▸ Nat.mul_le_mul_right t le) (ih (by omega))
  intro F _ G state
  by_cases zero : θ = 0
  · subst zero
    exact ((p.dial X c).size_real state.isState 0).trans_le (Real.one_le_exp (by simp))
  have θ_pos := norm_pos_iff.2 zero
  have R_pos := one_pos.trans_le suitable.one_le_R
  have ℓ_ge : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 (le_trans (by norm_num) suitable.eight_le_ℓ)
  have K_ge : (1 : ℝ) ≤ K := Nat.one_le_cast.2 (Nat.pos_of_mul_pos_right suitable.one_le_d)
  have large := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le K_ge ℓ_ge) suitable.one_le_R
  have ratio : Real.exp (2 * ‖θ‖ * (1 + K * (30 * ℓ * R))) ≤ 1 / (1 - 1 / 8) :=
    (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left large θ_pos.le])).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  refine ((coefficients K le_rfl).sizeBound (x := 2 * ‖θ‖) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left (ratio.trans_eq (by norm_num : _ = (8 / 7 : ℝ))) θ_pos.le]) F G state).trans
    (Real.exp_le_exp.2 ?_)
  have nonneg : 0 ≤ S * (‖θ‖ * (K * ℓ * R)) := by positivity
  linarith only [nonneg, mul_le_mul_of_nonneg_left ℓ_ge nonneg]

/-- **After any number of levels the bound is the same,** and only the disk has shrunk (Lemma 6.14). -/
theorem admissible_levels (hS : 1 ≤ S) (hK : 1 ≤ K) (hℓ : 8 ≤ ℓ) (input : 2 * Fintype.card X * Fintype.card Γ < 2 ^ ℓ)
    (suitable : ∀ i < h, Suitable (Fintype.card X) S ℓ (K * (K ^ i * S)) (Θ S K ℓ i)) :
    Admissible (p.dial X c) S ℓ (K ^ h * S) (Θ S K ℓ h) := by
  induction h with
  | zero =>
    rw [pow_zero, one_mul]
    exact p.admissible_base rates hℓ input (sqrt_le_Θ hK (by omega) 0)
  | succ h ih =>
    rw [Θ_succ, pow_succ', mul_assoc K]
    refine fun θ inside F _ G state => (p.join_segments rates (suitable h h.lt_succ_self)
      (ih fun i lt => suitable i (by omega)) inside F G state).trans (Real.exp_le_exp.2 ?_)
    have κ_ge : (1 * 8 : ℝ) ≤ S * ℓ := by exact_mod_cast Nat.mul_le_mul hS hℓ
    linarith only [κ_ge, mul_le_mul_of_nonneg_left inside (by positivity : (0 : ℝ) ≤ S * ℓ)]

end Mixture

/-- **The mean of an amplitude stays small on a disk,** for every mixing distribution. -/
theorem norm_mixedMean_le {c : Clusters Γ} (rates : ∀ y, c.rate y ≤ 2 / Fintype.card Γ) (p : Mixture Γ Kind) (hS : 1 ≤ S)
    (hK : 1 ≤ K) (hℓ : 8 ≤ ℓ) (hh : 1 ≤ h) (input : 4 * Fintype.card X * Fintype.card Γ ≤ 2 ^ ℓ) (small : Θ S K ℓ h ≤ 2 ^ ℓ)
    {φ : (X → Γ) → ℂ} (amplitude : IsAmplitude (K ^ h * S) (2 ^ S) φ) {θ : ℂ} (inside : ‖θ‖ * Θ S K ℓ h ≤ 1) :
    ‖mixedMean c p.size (fun m => p.weight m) (θ ^ 2) φ‖ ≤ Real.exp (8 + S * ℓ * (‖θ‖ * Θ S K ℓ h)) := by
  have sizes : Fintype.card X ≤ 2 ^ ℓ ∧ 2 * Fintype.card X * Fintype.card Γ < 2 ^ ℓ := by
    have := Nat.le_mul_of_pos_right (Fintype.card X) (Fintype.card_pos (α := Γ))
    have := Nat.two_pow_pos ℓ
    rw [mul_assoc] at input ⊢
    omega
  have suitable (i : ℕ) (le : i ≤ h) := suitable_Θ (h := i) hS hK hℓ sizes.1 <| le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (by omega : 0 < 512 * K) (by omega : 0 < ℓ)) le) (by positivity)) small
  obtain ⟨E, _, G, u, state, unit, eq⟩ := amplitude
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [Θ_succ] at inside ⊢
  rw [pow_succ', mul_assoc] at state
  rw [funext eq]
  exact (p.norm_mixedMean_le_size c unit G θ).trans (p.join_segments rates (suitable h h.le_succ)
    (p.admissible_levels rates hS hK hℓ sizes.2 fun i lt => suitable i (by omega)) inside E G state)

end AdviceCollisions
