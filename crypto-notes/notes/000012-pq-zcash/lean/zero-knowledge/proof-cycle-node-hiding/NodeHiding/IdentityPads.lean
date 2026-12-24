import NodeHiding.EqExtensionFacts
/-! The identity: the n1 to n4 pads. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

theorem ext_top (n : ℕ) (y A : ℕ → F) : ext n y A 0 = ∑ j ∈ range (2 ^ n), eqn n y j * A j := by
  simp only [ext, mul_zero, add_zero]

theorem node_inj : Set.InjOn (fun i => ι (S.ω i)) (range 64 : Finset ℕ) := fun a ha b hb e =>
  S.ω_inj a (by have := mem_range.mp ha; unfold n0; omega) b (by have := mem_range.mp hb; unfold n0; omega)
    ((algebraMap K F).injective e)

theorem lane_deg (W κ l v) : (lane S P W κ l v).natDegree ≤ 63 := by
  unfold lane
  split_ifs
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_mul_C_le _ _).trans ?_
    rw [Lg, Lagrange.natDegree_basis (node_inj S) hi, card_range]
  · rw [natDegree_C]; omega

theorem h1_deg (W c) : (h1 S P W c).natDegree ≤ 126 := by
  unfold h1
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans
    (natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans ?_)
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add (lane_deg ..) (lane_deg ..))) ((lane_deg ..).trans (by norm_num)))

theorem lane0_eval (W κ v t) : (lane S P W κ 0 v).eval t
    = ∑ i ∈ range 64, (Lg S i).eval t * app (mat P κ) (zb S W (v / 256)) i (v % 256) := by
  simp only [lane, if_true, eval_finset_sum, eval_mul, eval_C]

theorem lane_eval (W κ l v t) : (lane S P W κ (l + 1) v).eval t = lw S (ww P W) κ (l + 1) v := by
  simp only [lane, Nat.succ_ne_zero, if_false, eval_C]

theorem lane0_node (W κ v) {i : ℕ} (hi : i ∈ range 64) :
    (lane S P W κ 0 v).eval (ι (S.ω i)) = app (mat P κ) (zb S W (v / 256)) i (v % 256) := by
  rw [lane0_eval, sum_eq_single_of_mem i hi]
  · rw [Lg, Lagrange.eval_basis_self (node_inj S) hi, one_mul]
  · intro j _ hj
    rw [Lg, Lagrange.eval_basis_of_ne (v := fun i => ι (S.ω i)) hj hi, zero_mul]

variable [CharP F 2]
theorem r0_ok (e : ℕ) (b : Bool) : (1 + r0 S e + if b then 1 else 0 : F) ≠ 0 := by
  have a : ι S.x ^ 2 ^ e ≠ 0 := pow_ne_zero _ ((_root_.map_ne_zero _).mpr S.x0)
  have d : 1 + ι S.x ^ 2 ^ e ≠ 0 := by
    rw [← one_pow (M := F) (2 ^ e), ← add_pow_char_pow]
    refine pow_ne_zero _ fun h => S.x1 ((algebraMap K F).injective ?_)
    rw [map_one]; linear_combination h - two0 (F := F)
  have t := two0 (F := F)
  unfold r0
  cases b
  · intro h
    simp only [Bool.false_eq_true, if_false, add_zero] at h
    field_simp at h
    exact one_ne_zero (α := F) (by linear_combination h - (ι S.x ^ 2 ^ e) * t)
  · intro h
    simp only [if_true] at h
    field_simp at h
    exact a (by linear_combination h - (1 + ι S.x ^ 2 ^ e) * t)

theorem eq_pi (c : ℕ → Coin F) (i : ℕ) : eqn 3 (sh 3 (rr S c)) i * ϖ S i = 1 := by
  have e : eqn 3 (sh 3 (rr S c)) i = eqn 3 (sh 3 (r0 S)) i := prod_congr rfl fun k hk => by
    have := mem_range.mp hk
    simp only [sh, rr, if_pos (show 3 + k < 6 by omega)]
  rw [e, ϖ]
  exact mul_one_div_cancel (prod_ne_zero_iff.mpr fun k _ => r0_ok S _ _)

variable {S P} {x : Fin 8 → K} {W : ℕ → ℕ → K}
theorem lane2_zero (h : Sat S P x W) (c : ℕ → Coin F) : ext 20 (rr S c)
    (fun v => lw S (ww P W) 0 2 v * lw S (ww P W) 1 2 v + lw S (ww P W) 2 2 v) 0 = 0 := by
  rw [show 20 = 3 + (3 + 14) from rfl, ext_add, ext_add, ext_top]
  refine sum_eq_zero fun r hr => mul_eq_zero_of_right _ ?_
  have d := h.dot r (by simpa using hr)
  have k : ∀ i ∈ range (2 ^ 3), eqn 3 (sh 3 (rr S c)) i * ext 3 (rr S c)
      (fun v => lw S (ww P W) 0 2 v * lw S (ww P W) 1 2 v + lw S (ww P W) 2 2 v) (i + 2 ^ 3 * r)
      = (∑ a ∈ range (2 ^ 3), eqn 3 (rr S c) a) *
        (ww P W (16 + i) r * ww P W (24 + i) r + if i = 0 then ww P W 8 r else 0) := fun i hi => by
    rw [ext, sum_mul, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha := mem_range.mp ha
    have hi := mem_range.mp hi
    have e1 : (a + 2 ^ 3 * (i + 2 ^ 3 * r)) / 8 % 8 = i := by omega
    have e2 : (a + 2 ^ 3 * (i + 2 ^ 3 * r)) / 64 = r := by omega
    have p := eq_pi S c i
    simp only [lw, e1, e2, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, one_ne_zero, if_false, if_true]
    split_ifs with i0
    · subst i0
      linear_combination (eqn 3 (rr S c) a * (ww P W (16 + 0) r * ww P W (24 + 0) r + ww P W 8 r)) * p
    · linear_combination (eqn 3 (rr S c) a * (ww P W (16 + i) r * ww P W (24 + i) r)) * p
  rw [ext, sum_congr rfl k, ← mul_sum, sum_add_distrib, sum_ite_eq', if_pos (by simp),
    show range (2 ^ 3) = range 8 from rfl, d, CharTwo.add_self_eq_zero, mul_zero]

theorem h1_node (h : Sat S P x W) (c : ℕ → Coin F) {i : ℕ} (hi : i ∈ range 64) :
    (h1 S P W c).eval (ι (S.ω i)) = 0 := by
  have z := lane2_zero h c
  rw [ext_top] at z
  rw [← mul_zero (η c ^ 2), ← z, mul_sum, h1, eval_finset_sum]
  refine sum_congr rfl fun v hv => ?_
  have hv := mem_range.mp hv
  have a := h.call (v / 256) (by omega) i (mem_range.mp hi) (v % 256) (by omega)
  have b := h.mul (v / 64) (by omega)
  simp only [sum_range_succ, sum_range_zero, eval_add, eval_mul, eval_C, eval_zero, lane0_node S P W _ _ hi,
    lane_eval S P W _ 0, lane_eval S P W _ 1, zero_add]
  simp only [mat, if_true, one_ne_zero, if_false, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide]
  have l1 : ∀ κ, lw S (ww P W) κ 1 v = ww P W κ (v / 64) := fun κ => by simp only [lw, if_true]
  rw [a, l1, l1, l1, b, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
  ring

omit [CharP F 2] in
theorem skip (p : F[X]) (d : p.natDegree ≤ 126) (h : ∀ i ∈ range 64, p.eval (ι (S.ω i)) = 0) (t : F) :
    (σ6 S).eval t * ∑ i : Fin 63, (p /ₘ σ6 S).coeff i * t ^ (i : ℕ) = p.eval t := by
  have m : (σ6 S : F[X]).Monic := Lagrange.nodal_monic
  have dv : σ6 S ∣ p := by
    rw [σ6, Lagrange.nodal_eq]
    exact Finset.prod_dvd_of_coprime (fun a ha b hb n => isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne fun e => n (node_inj S ha hb e)).isUnit) fun i hi => dvd_iff_isRoot.mpr (h i hi)
  have d6 : (σ6 S : F[X]).natDegree = 64 := by rw [σ6, Lagrange.natDegree_nodal, card_range]
  generalize (σ6 S : F[X]) = q at *
  have dg : (p /ₘ q).natDegree < 63 := by rw [natDegree_divByMonic _ m]; omega
  have e := modByMonic_add_div p q
  rw [(modByMonic_eq_zero_iff_dvd m).mpr dv, zero_add] at e
  rw [Fin.sum_univ_eq_sum_range (fun i => (p /ₘ q).coeff i * t ^ i) 63, ← eval_eq_sum_range' dg, ← eval_mul, e]

theorem node_quotient_eval (h : Sat S P x W) (c : ℕ → Coin F) (t : F) :
    (σ6 S).eval t * ∑ i : Fin 63, (h1 S P W c /ₘ σ6 S).coeff i * t ^ (i : ℕ) = (h1 S P W c).eval t :=
  skip _ (h1_deg S P W c) (fun _ hi => h1_node h c hi) t

variable (S P W) in
theorem node_sum_identity (c : ℕ → Coin F) : (h1 S P W c).eval (z c) + ∑ e : Fin 20,
    ((rr S c e + y c e) * (h2 S P W c e).coeff 1 + (rr S c e + y c e ^ 2) * (h2 S P W c e).coeff 2)
      = ∑ l : Fin 3, η c ^ (l : ℕ) * (va S P W c 0 l * va S P W c 1 l + va S P W c 2 l) := by
  have r := eq_run 19 3 (rr S c) (fun l => η c ^ l) (lz S P W c 0) (lz S P W c 1) (lz S P W c 2) (y c) 20 le_rfl
  have s0 : sh 0 (rr S c) = rr S c := funext fun i => by simp only [sh, zero_add]
  have a : Se 19 3 (rr S c) (fun l => η c ^ l) (lz S P W c 0) (lz S P W c 1) (lz S P W c 2) (y c) 0
      = (h1 S P W c).eval (z c) := by
    rw [Se, h1, eval_finset_sum, s0, show 19 + 1 - 0 = 20 from rfl]
    refine sum_congr rfl fun v _ => ?_
    simp only [ext_zero, eval_mul, eval_C, eval_finset_sum, eval_add, lz]
  have b : Se 19 3 (rr S c) (fun l => η c ^ l) (lz S P W c 0) (lz S P W c 1) (lz S P W c 2) (y c) 20
      = ∑ l ∈ range 3, η c ^ l * (va S P W c 0 l * va S P W c 1 l + va S P W c 2 l) := by
    rw [Se, show 19 + 1 - 20 = 0 from rfl, pow_zero, sum_range_one, eqn, prod_range_zero, one_mul]; rfl
  have e : ∀ e, hE 19 3 (rr S c) (fun l => η c ^ l) (lz S P W c 0) (lz S P W c 1) (lz S P W c 2) (y c) e
      = h2 S P W c e := fun e => rfl
  simp only [e, a, b] at r
  rw [Fin.sum_univ_eq_sum_range (fun e => (rr S c e + y c e) * (h2 S P W c e).coeff 1
    + (rr S c e + y c e ^ 2) * (h2 S P W c e).coeff 2) 20, r,
    Fin.sum_univ_eq_sum_range (fun l => η c ^ l * (va S P W c 0 l * va S P W c 1 l + va S P W c 2 l)) 3]
end NodeHiding
