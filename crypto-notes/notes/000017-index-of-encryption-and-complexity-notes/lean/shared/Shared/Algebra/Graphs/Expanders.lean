import Shared.Algebra.Graphs.Margulis

/-! # Explicit expanders of constant degree, of every size and every quality

On `ZMod n`, we place the Margulis graph on the first `⌊√n⌋²` points and add the rotations that carry these points over
all the others. This graph has a small constant gap, and its powers have any gap. -/

noncomputable section

open Finset Equiv

namespace Margulis
variable (n : ℕ) [NeZero n]

instance : NeZero n.sqrt := ⟨fun h => NeZero.ne n (by have := Nat.sqrt_le_add n; rw [h] at this; omega)⟩

/-- Numbers the points of the largest square that fits. -/
def square : ZMod n.sqrt × ZMod n.sqrt ↪ ZMod n where
  toFun u := (u.1.val + n.sqrt * u.2.val : ℕ)
  inj' u v h := by
    have lt (u : ZMod n.sqrt × ZMod n.sqrt) : u.1.val + n.sqrt * u.2.val < n := by
      have := Nat.mul_le_mul_left n.sqrt (show u.2.val + 1 ≤ n.sqrt from u.2.val_lt)
      have := u.1.val_lt; have := Nat.sqrt_le n
      rw [mul_add] at *; omega
    have e := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (lt _)] at e
    have h₁ : u.1 = v.1 := by simpa using congrArg (Nat.cast : ℕ → ZMod n.sqrt) e
    rw [h₁] at e
    exact Prod.ext h₁ (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (NeZero.pos n.sqrt) (Nat.add_left_cancel e)))

/-- Eleven permutations of `ZMod n`: the eight of Margulis on the square, and three rotations. -/
def cyclicFamily : (Fin 4 ⊕ Fin 4) ⊕ Fin 3 → Perm (ZMod n) :=
  Sum.elim (fun i => (family n.sqrt i).viaFintypeEmbedding (square n)) fun j => Equiv.addRight (n.sqrt * n.sqrt * j.val : ℕ)

private theorem covers : Function.Surjective fun p : Fin 3 × _ => cyclicFamily n (.inr p.1) (square n p.2) := fun v => by
  have hq := NeZero.pos n.sqrt
  have : v.val / n.sqrt / n.sqrt < 3 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hq hq)]
    have := v.val_lt; have := Nat.sqrt_le_add n; have := Nat.le_mul_self n.sqrt
    omega
  refine ⟨(⟨_, this⟩, v.val, (v.val / n.sqrt : ℕ)), ?_⟩
  show (((v.val : ZMod n.sqrt).val + n.sqrt * ((v.val / n.sqrt : ℕ) : ZMod n.sqrt).val : ℕ) : ZMod n) +
    (n.sqrt * n.sqrt * (v.val / n.sqrt / n.sqrt) : ℕ) = v
  rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast, add_assoc, mul_assoc, ← mul_add, Nat.mod_add_div, Nat.mod_add_div]
  simp

theorem isExpandingFamily_cyclicFamily : IsExpandingFamily (cyclicFamily n) (2499 / 2500) := by
  refine .of_poincare (γ := 1 / 5) (i₀ := .inr 0) (by simp [cyclicFamily]) (by simp; norm_num) fun x hx => ?_
  have restrict (f : ZMod n → ℝ) : ∑ u, f (square n u) ^ 2 ≤ ∑ v, f v ^ 2 := by
    rw [← sum_map univ (square n) (f · ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  obtain ⟨m, hm⟩ := (isExpandingFamily n.sqrt).exists_sum_sq_sub_le (by norm_num) fun u => x (square n u)
  replace hm := hm.trans (sum_le_sum (g := fun i => ∑ v, (x v - x (cyclicFamily n (.inl i) v)) ^ 2) fun i _ => by
    simpa only [cyclicFamily, Sum.elim_inl, Perm.viaFintypeEmbedding_apply_image]
      using restrict fun v => x v - x (cyclicFamily n (.inl i) v))
  have rotate (j : Fin 3) : ∑ u, (x (cyclicFamily n (.inr j) (square n u)) - m) ^ 2 ≤
      2 * ∑ v, (x v - x (cyclicFamily n (.inr j) v)) ^ 2 + 2 * ∑ u, (x (square n u) - m) ^ 2 := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (restrict _) zero_le_two) le_rfl)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun u _ => by linarith [sq_nonneg (2 * x (square n u) - m - x (cyclicFamily n (.inr j) (square n u)))]
  have cover : ∑ v, (x v - m) ^ 2 ≤ ∑ j : Fin 3, ∑ u, (x (cyclicFamily n (.inr j) (square n u)) - m) ^ 2 := by
    choose g hg using covers n
    rw [← Fintype.sum_prod_type']
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map ⟨g, fun a b e => by rw [← hg a, e, hg]⟩))
      fun _ _ _ => sq_nonneg _)
    rw [sum_map]
    exact sum_le_sum fun v _ => le_of_eq (congrArg (fun w => (x w - m) ^ 2) (hg v).symm)
  rw [Fintype.sum_sq_sub_const, hx, Fin.sum_univ_three] at cover
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  rw [show (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) = 8 by simp] at hm
  have nn (i) : 0 ≤ ∑ v, (x v - x (cyclicFamily n i v)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have : 0 ≤ ∑ u, (x (square n u) - m) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have : 0 ≤ Fintype.card (ZMod n) * m ^ 2 := by positivity
  linarith [rotate 0, rotate 1, rotate 2, nn (.inr 0), nn (.inr 1), nn (.inr 2)]

/-- The products of `k` of the eleven permutations. -/
def powerFamily (k : ℕ) (w : Fin k → (Fin 4 ⊕ Fin 4) ⊕ Fin 3) : Perm (ZMod n) :=
  (List.ofFn fun j => cyclicFamily n (w j)).prod

theorem exists_isExpandingFamily_powerFamily {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ (n : ℕ) [NeZero n], IsExpandingFamily (powerFamily n k) ε :=
  let ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (2499 / 2500 : ℝ) < 1 by norm_num)
  ⟨k, fun n _ => ((isExpandingFamily_cyclicFamily n).words k).mono (by positivity) hk.le⟩

end Margulis

/-- For every `ε > 0` there is a degree at which every finite set carries an expander with the bound `ε`. -/
theorem exists_isExpandingFamily.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ (V : Type u) [Fintype V], ∃ π : Fin d → Perm V, IsExpandingFamily π ε := by
  obtain ⟨k, hk⟩ := Margulis.exists_isExpandingFamily_powerFamily hε
  refine ⟨Fintype.card (Fin k → (Fin 4 ⊕ Fin 4) ⊕ Fin 3), Fintype.card_pos_iff.2 ⟨fun _ => .inr 0⟩, fun V _ => ?_⟩
  cases isEmpty_or_nonempty V
  · exact ⟨fun _ => 1, fun x _ => by simp⟩
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  exact ⟨_, (hk (Fintype.card V)).congr (Fintype.equivFin _).symm (Fintype.equivOfCardEq (ZMod.card _))⟩
