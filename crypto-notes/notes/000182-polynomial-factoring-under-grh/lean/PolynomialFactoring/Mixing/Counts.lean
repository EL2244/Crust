import PolynomialFactoring.Mixing.Cancellation

/-!
# The counts are independent (Steps 2 and 3 of Proposition 11.3)

Fix forty new rows and multiply them. Compare the product with the row `y` inside each old class of columns. These
counts, and the constant function, are nearly orthogonal as functions of `y`. So `D` classes of columns break a class of
rows into at least `D + 1` pieces.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω B : Type} [Fintype Ω] [Coding Ω B] {M : Coloring Ω} [M.Short 100 B] {g : Ω → Ω → ℝ} {z : B} {a : Fin 40 → Ω}
  {X Y C C' : Finset Ω}

local notation "ν" => grain Ω
local notation "K" => slack Ω

variable (g a C) in
/-- The agreements minus the disagreements, inside the columns `C`, of the row `y` with the product of the rows `a`. -/
def agreements (y : Ω) : ℝ := ∑ v ∈ C, g y v * ∏ j, g (a j) v

/-- The inner product of two counts comes from their common columns. -/
theorem Quasirandom.inner_agreements (hg : M.Quasirandom g) (four : FourAtATime g X) (sub : C ⊆ X) (sub' : C' ⊆ X)
    (hC : M.Invariant () (· ∈ C)) (hC' : M.Invariant () (· ∈ C')) (hY : M.Invariant z (· ∈ Y))
    (generic : M.rk a z = 40) :
    |∑ y ∈ Y with M.rk y (z, a) = 1, agreements g a C y * agreements g a C' y -
      ∑ y ∈ Y with M.rk y (z, a) = 1, ∑ v ∈ C ∩ C', (g y v * ∏ j, g (a j) v) ^ 2| ≤ ν ^ 112 := by
  have inside : {p ∈ C ×ˢ C' | ¬ p.1 = p.2} ⊆ X.offDiag := fun p hp =>
    have both := mem_product.1 (mem_filter.1 hp).1
    mem_offDiag.2 ⟨sub both.1, sub' both.2, (mem_filter.1 hp).2⟩
  refine le_of_eq_of_le (congrArg _ ?_) (hg.pairs_cancel four inside (by invariant) hY generic)
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  let t (v : Ω) : ℝ := g y v * ∏ j, g (a j) v
  have equal : ∑ p ∈ C ×ˢ C' with p.1 = p.2, t p.1 * t p.2 = ∑ v ∈ C ∩ C', t v ^ 2 := by
    simp only [sum_filter, sum_product, sum_ite_eq, sum_ite_mem, sq]
  have all : agreements g a C y * agreements g a C' y = ∑ p ∈ C ×ˢ C', t p.1 * t p.2 := by
    rw [sum_product]
    exact sum_mul_sum _ _ _ _
  rw [all, ← sum_filter_add_sum_filter_not _ (fun p : Ω × Ω => p.1 = p.2), equal, add_sub_cancel_left]
  exact sum_congr rfl fun p _ => by simp only [t, prod_mul_distrib]; ring

/-- The main term: if one generic row meets the class of `v` in an entry of size one, then about `n ^ 2` entries have
that size. -/
theorem Quasirandom.main_term (hg : M.Quasirandom g) {y₁ v : Ω} (hy : M.rk y₁ (z, a) = 1) (hv : M.rk v (a, y₁) = 1)
    (unit : (g y₁ v * ∏ j, g (a j) v) ^ 2 = 1) :
    size Ω ^ 2 ≤ K * ∑ y ∈ M.tp y₁ z with M.rk y (z, a) = 1, ∑ u ∈ M.tp v (), (g y u * ∏ j, g (a j) u) ^ 2 := by
  obtain ⟨v₁, same, generic⟩ := M.exists_generic v (a, y₁) z
  have entry : M.Invariant a fun p : Ω × Ω => (g p.1 p.2 * ∏ j, g (a j) p.2) ^ 2 := by invariant [hg.invariant]
  have still : (g y₁ v₁ * ∏ j, g (a j) v₁) ^ 2 = 1 :=
    (entry (a := (y₁, v)) (a' := (y₁, v₁)) (by rearrange same)).symm.trans unit
  have two : M.rk (y₁, v₁) (z, a) = 2 := by ranks
  have mem : (y₁, v₁) ∈ {y ∈ M.tp y₁ z | M.rk y (z, a) = 1} ×ˢ M.tp v () :=
    mem_product.2 ⟨mem_filter.2 ⟨M.self_mem_tp _ _, hy⟩, mem_tp.2 (by rearrange same)⟩
  have markov := (entry.mono (b := (z, a)) (by determined)).markov
    (S := {y ∈ M.tp y₁ z | M.rk y (z, a) = 1} ×ˢ M.tp v ()) (by invariant) (fun _ _ => sq_nonneg _) mem
  simpa only [still, two, one_mul, sum_product] using markov

/-- Each class that contains a common neighbor of the new rows and of `y₁` gives one more piece of the class of `y₁`. -/
theorem Quasirandom.many_pieces (hg : M.Quasirandom g) (four : FourAtATime g X) (hX : M.Invariant () (· ∈ X))
    (generic : M.rk a z = 40) {y₁ : Ω} (hy : M.rk y₁ (z, a) = 1) {N : Finset Ω}
    (hN : ∀ v ∈ N, v ∈ X ∧ M.rk v (a, y₁) = 1 ∧ (g y₁ v * ∏ j, g (a j) v) ^ 2 = 1) :
    #(N.image (M.tp · ())) < #({y ∈ M.tp y₁ z | M.rk y (z, a) = 1}.image (M.tp · a)) := by
  have pos := pow_pos M.grain_pos
  have hY := invariant_tp (M := M) y₁ z
  have inner {v v' : Ω} (hv : v ∈ N) (hv' : v' ∈ N) := hg.inner_agreements four (hX.tp_subset (hN v hv).1)
    (hX.tp_subset (hN v' hv').1) (invariant_tp v ()) (invariant_tp v' ()) hY generic
  -- There are few classes, so a diagonal entry of about `n ^ 2` dominates its row of the Gram matrix.
  have dominant {d : ℝ} (large : size Ω ^ 2 ≤ K * (d + ν ^ 112)) : (#(N.image (M.tp · ())) + 1) * ν ^ 112 < d := by
    have few : #(N.image (M.tp · ())) ≤ K := Invariant.card_image_le (M := M) (b := ()) (fun _ _ => tp_eq) N
    have sum : (#(N.image (M.tp · ())) + 2) * K < ν := by
      linarith only [mul_le_mul_of_nonneg_right few M.slack_pos.le, M.mul_slack_pow_lt_grain 1,
        M.mul_slack_pow_lt_grain 2, M.grain_pos]
    rw [size_eq] at large
    refine lt_of_mul_lt_mul_left ?_ M.slack_pos.le
    linarith only [large, mul_lt_mul_of_pos_right sum (pos 112), M.mul_grain_pow_le 113 120, pos 113]
  refine card_lt_card_pieces (agreements g a) (ν ^ 30) (pos 112).le ?const ?off ?border ?diagonal (dominant ?corner)
  case const =>
    refine forall_mem_image.2 fun v _ y y' e => ?_
    have : M.Invariant a fun y => ∑ u ∈ M.tp v (), g y u * ∏ j, g (a j) u := by invariant [hg.invariant]
    exact this (mem_tp.1 (e ▸ M.self_mem_tp y' a))
  case off =>
    refine forall_mem_image.2 fun v hv => forall_mem_image.2 fun v' hv' ne => ?_
    have apart : M.tp v () ∩ M.tp v' () = ∅ := eq_empty_of_forall_notMem fun u hu =>
      ne ((tp_eq (mem_tp.1 (mem_inter.1 hu).1)).trans (tp_eq (mem_tp.1 (mem_inter.1 hu).2)).symm)
    simpa only [apart, sum_empty, sum_const_zero, sub_zero] using inner hv hv'
  case border =>
    refine forall_mem_image.2 fun v _ => ?_
    rw [← mul_sum, abs_mul, abs_of_pos (pos 30), pow_add ν 30 82]
    exact mul_le_mul_of_nonneg_left (hg.singles_cancel (invariant_tp v ()) hY generic) (pos 30).le
  case diagonal =>
    refine forall_mem_image.2 fun v hv => dominant ?_
    refine (hg.main_term hy (hN v hv).2.1 (hN v hv).2.2).trans (mul_le_mul_of_nonneg_left ?_ M.slack_pos.le)
    have error := (_root_.abs_le.1 (inner hv hv)).1
    simp only [inter_self] at error
    linarith only [error]
  case corner =>
    have large := Invariant.pow_rk_le (M := M) (b := (z, a)) (S := {y ∈ M.tp y₁ z | M.rk y (z, a) = 1})
      (by invariant) (mem_filter.2 ⟨M.self_mem_tp _ _, hy⟩)
    rw [hy, size_eq] at large
    rw [size_eq]
    linarith only [mul_le_mul_of_nonneg_right large (pos 60).le, mul_pos M.slack_pos (pos 112)]

end PolynomialFactoring.Coloring
