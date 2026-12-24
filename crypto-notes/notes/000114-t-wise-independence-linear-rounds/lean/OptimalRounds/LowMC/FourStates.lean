import OptimalRounds.General.Patterns
import OptimalRounds.LowMC.OneSBox
import OptimalRounds.LowMC.Rounds.Keys
import Shared.Probability.Birthday

/-!
# Four states with sum zero (Section 4, and Remark 10.4)

This is where the constant `β` comes from. Affine layers keep the relation that four states have sum zero. One S-box
keeps it with probability exactly `β`, and a layer with probability `β ^ g`. A uniform permutation hardly ever does. So
the norm of one round is at least about `β ^ g`.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset Function Matrix AESIndependence

/-! ## Planes -/

section
variable {ι : Type}

/-- Three states, and the fourth that makes their sum zero. -/
def plane (v : Fin 3 → ι → ZMod 2) : Fin 4 → ι → ZMod 2 := Fin.cons (v 0 + v 1 + v 2) v

theorem sum_eq_zero_iff_plane (y : Fin 4 → ι → ZMod 2) : ∑ i, y i = 0 ↔ plane (Fin.tail y) = y := by
  conv_rhs => rhs; rw [← Fin.cons_self_tail y]
  rw [plane, Fin.cons_inj, and_iff_left rfl, Fin.sum_univ_succ, Fin.sum_univ_three, ← ZModModule.add_self (y 0),
    add_right_inj]
  rfl

theorem sum_plane (v : Fin 3 → ι → ZMod 2) : ∑ i, plane v i = 0 := (sum_eq_zero_iff_plane _).2 rfl

theorem injective_plane {v : Fin 3 → ι → ZMod 2} : Injective (plane v) ↔ Injective v := by
  refine Fin.cons_injective_iff.trans (and_iff_right_of_imp fun distinct ⟨i, same⟩ => ?_)
  have differ (j k : Fin 3) (ne : j ≠ k) : v j + v k ≠ 0 := fun zero =>
    ne (distinct (add_right_cancel (zero.trans (ZModModule.add_self _).symm)))
  match i with
  | 0 => exact differ 1 2 (by decide) (by linear_combination -same)
  | 1 => exact differ 0 2 (by decide) (by linear_combination -same)
  | 2 => exact differ 0 1 (by decide) (by linear_combination -same)

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sum_affine_plane (l : ι → ZMod 2) (c : ZMod 2) (v : Fin 3 → ι → ZMod 2) : ∑ i, (l ⬝ᵥ plane v i + c) = 0 := by
  rw [sum_add_distrib, ← dotProduct_sum, sum_plane, dotProduct_zero]
  revert c
  decide

/-- An affine layer neither destroys the relation nor creates it. -/
theorem sum_affineMap_eq_zero (M : GL ι (ZMod 2)) (u : ι → ZMod 2) (y : Fin 4 → ι → ZMod 2) :
    ∑ i, affineMap M u (y i) = 0 ↔ ∑ i, y i = 0 := by
  have linear : ∑ i, affineMap M u (y i) = affineMap M 0 (∑ i, y i) := by
    simp only [Fin.sum_univ_four, affineMap_apply, mulVec_add]
    linear_combination ZModModule.add_self u + ZModModule.add_self u
  rw [linear]
  exact (affineMap M 0).injective.eq_iff' (by simp)

/-- Four distinct states with sum zero are the same thing as three distinct states. -/
theorem pr_perm_plane {x : Fin 4 → ι → ZMod 2} (hx : Injective x) (A : (Fin 4 → ι → ZMod 2) → Prop) :
    ((unif (Perm (ι → ZMod 2))).pr fun π => ∑ i, π (x i) = 0 ∧ A (π ∘ x)) =
      p₀ (ι → ZMod 2) 4 * Fintype.card (ι → ZMod 2) ^ 3 *
        (unif (Fin 3 → ι → ZMod 2)).pr fun v => Injective v ∧ A (plane v) := by
  classical
  have count : #{y : Fin 4 → ι → ZMod 2 | (∑ i, y i = 0 ∧ A y) ∧ Injective y} =
      #{v : Fin 3 → ι → ZMod 2 | Injective v ∧ A (plane v)} := by
    refine card_bij' (fun y _ => Fin.tail y) (fun v _ => plane v) ?_ ?_ ?_ fun _ _ => rfl <;>
      simp +contextual [sum_plane, ← injective_plane, (sum_eq_zero_iff_plane _).1]
  have pos : (0 : ℝ) < Fintype.card (ι → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  rw [Law.pr_eq, pr_unif, ← count, Fintype.card_fun (α := Fin 3), Fintype.card_fin, Nat.cast_pow, mul_assoc,
    mul_div_cancel₀ _ (pow_pos pos 3).ne']
  refine (ex_perm_eq_sum hx fun y => if ∑ i, y i = 0 ∧ A y then 1 else 0).trans ?_
  simp only [uniformTuple_apply, mul_ite, mul_one, mul_zero, ← ite_and]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

end

/-! ## How often a plane survives the S-boxes -/

/-- The three products of two bits sum, over a plane, to the cross product of its two differences. -/
theorem sum_quadratic_plane (q : Word 3) (v : Fin 3 → Word 3) :
    ∑ i, quadratic₃ 0 0 q (plane v i) = q ⬝ᵥ (v 1 - v 0) ⨯₃ (v 2 - v 0) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  simp only [plane, Fin.cons_zero, Fin.cons_succ]
  simp only [quadratic₃, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Pi.add_apply, Pi.sub_apply,
    Pi.zero_apply]
  grind

theorem pr_sum_quadratic_plane {q : Word 3} (hq : q ≠ 0) :
    ((unif (Fin 3 → Word 3)).pr fun v => ∑ i, quadratic₃ 0 0 q (plane v i) = 0) = 5 / 8 := by
  let differences : (Fin 3 → Word 3) →+ Word 3 × Word 3 :=
    .mk' (fun v => (v 1 - v 0, v 2 - v 0)) fun _ _ => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)
  have onto : Surjective differences := fun d => ⟨![0, d.1, d.2], Prod.ext (sub_zero d.1) (sub_zero d.2)⟩
  have count : ∀ q ≠ 0, #{d : Word 3 × Word 3 | q ⬝ᵥ d.1 ⨯₃ d.2 = 0} = 40 := by decide +kernel
  simp only [sum_quadratic_plane]
  refine (pr_unif_comp (law_of_surjective differences onto) fun d => q ⬝ᵥ d.1 ⨯₃ d.2 = 0).trans ?_
  rw [pr_unif, count q hq]
  norm_num

open Classical in
theorem bias_of_component (π : Perm (Word 3)) (w : Word 3) :
    ((unif (Fin 3 → Word 3)).ex fun v => bitSign (∑ i, component π w (plane v i))) =
      1 / 4 + 3 / 4 * if w ∈ affineMasks π then 1 else 0 := by
  split_ifs with affine
  · obtain ⟨l, c, form⟩ := affine
    simp only [component, form, sum_affine_plane]
    norm_num
  obtain ⟨c, l, q, form⟩ := exists_quadratic₃ (component π w)
    ((Equiv.sum_comp π _).trans ((by decide +kernel : ∀ w : Word 3, ∑ y, w ⬝ᵥ y = 0) w))
  have split (x : Word 3) : component π w x = l ⬝ᵥ x + c + quadratic₃ 0 0 q x := by
    simp only [form, quadratic₃, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    ring
  have nonzero : q ≠ 0 := fun zero => affine ⟨l, c, fun x => (split x).trans (by simp [zero, quadratic₃])⟩
  have sign (e : ZMod 2) : bitSign e = 2 * (if e = 0 then 1 else 0) - 1 := by
    rcases zero_or_one e with rfl | rfl <;> norm_num
  simp only [split, sum_add_distrib (g := fun _ => quadratic₃ 0 0 q _), sum_affine_plane, zero_add, sign]
  rw [Law.ex_sub, Law.ex_const_mul, ← Law.pr_eq, pr_sum_quadratic_plane nonzero]
  norm_num

/-- Four words with sum zero still have sum zero after the S-box with probability `β`. For the S-box of LowMC, these are
the 22 pairs of differences out of 64. -/
theorem plane_survives_sbox (π : Perm (Word 3)) :
    ((unif (Fin 3 → Word 3)).pr fun v => ∑ i, π (plane v i) = 0) = passRate π := by
  classical
  have fourier (v : Fin 3 → Word 3) : (if ∑ i, π (plane v i) = 0 then 1 else 0 : ℝ) =
      (∑ w, bitSign (∑ i, component π w (plane v i))) / 8 := by
    simp only [component, ← dotProduct_sum, dotProduct_comm _ (∑ i, π (plane v i)), Cube.sum_bitSign_dotProduct]
    split_ifs <;> norm_num
  have count : #{w | w ∈ affineMasks π} = affineComponents π + 1 := by
    rw [← card_affineMasks, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Law.pr_eq, Law.ex_congr _ fourier, Law.ex_div_const, Law.ex_sum]
  simp only [bias_of_component]
  rw [sum_add_distrib, ← mul_sum, sum_boole, count, sum_const, show #(univ : Finset (Word 3)) = 8 by simp, passRate,
    nsmul_eq_mul]
  push_cast
  ring

variable (L : LowMC)

/-- The S-boxes of a layer see independent planes. -/
theorem plane_survives_layer :
    ((unif (Fin 3 → L.Block)).pr fun v => ∑ i, L.sboxLayer (plane v i) = 0) = L.β ^ L.g := by
  let atBoxes : (Fin 3 → L.Block) →+ Fin L.g → Fin 3 → Word 3 := .mk' (fun v k i j => v i (.inl (k, j))) fun _ _ => rfl
  have onto : Surjective atBoxes := fun w => ⟨fun i => Sum.elim (fun p => w p.1 i p.2) 0, rfl⟩
  have boxwise (v : Fin 3 → L.Block) :
      ∑ i, L.sboxLayer (plane v i) = 0 ↔ ∀ k, ∑ i, L.sbox (plane (atBoxes v k) i) = 0 := by
    have identity := sum_plane v
    simp only [Fin.sum_univ_four] at identity ⊢
    refine ⟨fun zero k => funext fun j => congrFun zero (.inl (k, j)), fun zero => funext ?_⟩
    rintro (⟨k, j⟩ | j)
    exacts [congrFun (zero k) j, congrFun identity (.inr j)]
  rw [Law.pr_congr _ boxwise,
    pr_unif_comp (law_of_surjective atBoxes onto) fun w => ∀ k, ∑ i, L.sbox (plane (w k) i) = 0, unif_fun, Law.iid,
    Law.pr_pi_forall _ fun _ v => ∑ i, L.sbox (plane v i) = 0, plane_survives_sbox, prod_const, card_univ,
    Fintype.card_fin]
  rfl

/-! ## The norm of one round -/

/-- Four uniform distinct states have sum zero with probability at most `2 / N`. -/
theorem p₀_mul_cube_le {V : Type} [Fintype V] (large : 16 ≤ Fintype.card V) :
    p₀ V 4 * Fintype.card V ^ 3 ≤ 2 / Fintype.card V := by
  obtain ⟨k, card⟩ := Nat.exists_eq_add_of_le' large
  have falling : (k + 16).descFactorial 4 = (k + 13) * ((k + 14) * ((k + 15) * ((k + 16) * 1))) := rfl
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [p₀, card, falling, one_div_mul_eq_div]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [pow_nonneg this 2, pow_nonneg this 3, pow_nonneg this 4]

/-- Here the pattern has probability `κ d`, and it holds both before and after with probability `κ p`. -/
theorem sub_le_of_correlation {κ d p c : ℝ} (κ_pos : 0 < κ) (κ_lt : κ < 1) (d_pos : 0 < d) (d_le : d ≤ 1) (hp : 0 ≤ p)
    (bound : |κ * p - (κ * d) ^ 2| ≤ c * (κ * d - (κ * d) ^ 2)) : p - κ ≤ c := by
  have pos := mul_pos κ_pos d_pos
  have le := mul_le_of_le_one_right κ_pos.le d_le
  generalize κ * d = ω at *
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans bound) (by nlinarith)
  refine le_of_mul_le_mul_left ?_ pos
  linarith [le_of_abs_le bound, mul_le_mul_of_nonneg_right le hp, mul_le_mul_of_nonneg_right le pos.le,
    mul_nonneg hc (sq_nonneg ω)]

/-- **Remark 10.4.** The norm of one round is at least `β ^ g - 5 / N`. -/
theorem le_norm {t : ℕ} {c : ℝ} (hn : 4 ≤ L.n) (four_le : 4 ≤ t) (few : t ≤ 2 ^ L.n)
    (shrinks : ShrinksBias (L.withSecretMatrices 1) t c) : L.β ^ L.g - 5 / 2 ^ L.n ≤ c := by
  obtain ⟨x⟩ : Nonempty (Fin t ↪ L.Block) := Embedding.nonempty_of_card_le (by rwa [card_block, Fintype.card_fin])
  have planes := pr_perm_plane (x.injective.comp (Fin.castLE_injective four_le))
  have flat := planes fun _ => True
  simp only [and_true] at flat
  -- The pattern is that the first four states have sum zero.
  have bound := pattern_le_norm shrinks x.injective (fun y => ∑ i : Fin 4, y (i.castLE four_le) = 0) L.sboxPerm
    (fun e he => by
      obtain ⟨⟨M, u⟩, rfl⟩ := mem_support_law.1 he
      exact ⟨affineMap (M 0) (u 0), affineMap (M 1) (u 1), by rw [coe_sboxPerm]; rfl,
        fun _ => sum_affineMap_eq_zero _ _ _, fun _ => sum_affineMap_eq_zero _ _ _⟩)
    flat (planes fun y => ∑ i, L.sboxPerm (y i) = 0)
  -- All but `3 / N` of the planes consist of distinct states.
  have collide := pr_not_injective_le_choose (ι := Fin 3) (α := L.Block)
  have survive := (unif (Fin 3 → L.Block)).pr_le_add (E := fun v => ∑ i, L.sboxLayer (plane v i) = 0)
    (F := fun v => Injective v ∧ ∑ i, L.sboxLayer (plane v i) = 0) (G := fun v => ¬Injective v) fun v => by tauto
  have large : 2 ^ 4 ≤ 2 ^ L.n := Nat.pow_le_pow_right two_pos hn
  have rare := p₀_mul_cube_le (L.card_block ▸ large)
  have pos : 0 < p₀ L.Block 4 := p₀_pos (by rw [card_block]; omega)
  simp only [card_block, Nat.cast_pow, Nat.cast_ofNat, coe_sboxPerm, plane_survives_layer, Fintype.card_fin,
    show Nat.choose 3 2 = 3 from rfl] at bound collide survive rare
  have distinct := (unif (Fin 3 → L.Block)).pr_not fun v => Injective v
  have small : 1 / (2 : ℝ) ^ L.n ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  simp only [div_eq_mul_inv _ ((2 : ℝ) ^ L.n)] at *
  have := sub_le_of_correlation (by positivity) (by linarith) (by linarith) (Law.pr_le_one _ _) (Law.pr_nonneg _ _)
    bound
  linarith

end OptimalRounds.LowMC
