import MaskedHiding.LeafStepDefs
import MaskedHiding.LeafFoldPhases
open Finset Classical Module Polynomial
noncomputable section
namespace MaskedHiding.LeafRounds.Prog
open Top (two0)
variable {F K : Type} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K] (P : Prog F K)

theorem bit_pt (a b : Bool) : (1 + bit a + bit b : K) = if b = a then 1 else 0 := by
  cases a <;> cases b <;> simp [bit] <;> linear_combination two0 (K := K)
theorem wQ_pt (t) (d d' : Bool × Bool) : wQ (K := K) t (bit d.1, bit d.2) d' = if d' = d then 1 else 0 := by
  simp only [wQ, bit_pt, Prod.ext_iff, ite_and]; split_ifs <;> simp
theorem wQ_sum (t) (y : K × K) : ∑ d, wQ t y d = 1 := by
  simp [wQ, Fintype.sum_prod_type, bit]
  linear_combination (4 + 3 * y.1 + 3 * y.2 + 2 * y.1 * y.2) * two0 (K := K)
theorem wQ_dg (t d) : Dg (1, 1) fun y : K × K => wQ t y d := by
  have a : Dg (1, 0) fun y : K × K => 1 + y.1 + bit d.1 := by
    have := ((Dg.mono' (K := K) (1, 0) (a := 0) (b := 0) (by simp) (by simp)).cmul (1 + bit d.1)).add
      (Dg.mono' (1, 0) (a := 1) (b := 0) (by simp) (by simp))
    convert this using 2; ring
  have b : Dg (0, 1) fun y : K × K => 1 + y.2 + bit d.2 := by
    have := ((Dg.mono' (K := K) (0, 1) (a := 0) (b := 0) (by simp) (by simp)).cmul (1 + bit d.2)).add
      (Dg.mono' (0, 1) (a := 0) (b := 1) (by simp) (by simp))
    convert this using 2; ring
  exact a.mul b le_rfl le_rfl

theorem om_inj {m : ℕ} (hm : m ≤ 5) :
    Set.InjOn (fun i : Fin m => algebraMap F K (P.ω i)) (univ : Finset (Fin m)) := fun i _ j _ e =>
  Fin.ext (P.inj i (by omega) j (by omega) ((algebraMap F K).injective e))
section Reduction
variable {n : ℕ} {m : Fin n → ℕ} (hm : ∀ t, m t ≤ 4) (j : ℕ) (x : Fin n → K × K) (t : Fin n)
include hm
theorem wS_pt (d d' : Fin (m t + 1)) : P.wS m t (algebraMap F K (P.ω d), 0) d' = if d' = d then 1 else 0 := by
  unfold wS Leaf.Λ
  split_ifs with e
  · subst e; exact Lagrange.eval_basis_self (P.om_inj (by have := hm t; omega)) (mem_univ _)
  · exact Lagrange.eval_basis_of_ne (v := fun i : Fin (m t + 1) => algebraMap F K (P.ω i)) e (mem_univ _)
theorem wS_dg (d) : Dg (m t, 0) fun y => P.wS m t y d :=
  Dg.poly _ (by rw [Lagrange.natDegree_basis (P.om_inj (by have := hm t; omega)) (mem_univ _)]; simp)
theorem fS_dg (T i) : Dg (m t, 0) fun y => fold (P.wS m) (Function.update x t y) (t + 1) T i :=
  fold_dg _ _ _ _ t (P.wS_dg hm t)
theorem fP_dg (T i) : Dg (m t, 0) fun y => fold (P.wP m j) (Function.update x t y) (t + 1) T i :=
  fold_dg _ _ _ _ t fun d => by simpa only [div_eq_mul_inv, wP, wS] using (P.wS_dg hm t d).mulc _
theorem fS_pt (T i d) : fold (P.wS m) (Function.update x t ((P.phR m j).pt t d)) (t + 1) T i
    = fold (P.wS m) x t T (Function.update i t d) := by
  rw [fold_pt _ _ _ _ t _ d 1 (P.wS_pt hm t d), one_mul]
theorem fP_pt (T i d) (g : K) : (P.phR m j).aw t d *
    (fold (P.wP m j) (Function.update x t ((P.phR m j).pt t d)) (t + 1) T i * g)
    = fold (P.wP m j) x t T (Function.update i t d) * g := by
  rw [fold_pt _ _ _ _ t _ d (P.a (j + t) d)⁻¹ fun d' => by
    show P.wS m t (algebraMap F K (P.ω d), 0) d' / _ = _
    rw [P.wS_pt hm]; split_ifs with e <;> simp [e]]
  have := P.a0 (j + t) d
  simp only [phR]; field_simp
theorem ip_sum {ι : Type} [Fintype ι] (A B : ι → (∀ t, Fin (m t + 1)) → K)
    (h1 : ∀ t : Fin n, ∑ d : Fin (m t + 1), P.a (j + t) d = 1) :
    ∑ t, ∑ e : {e : Mo (2 * m t, 0) // e ≠ 0}, (P.phR m j).fac x t e.1 * cof (2 * m t, 0) ((P.phR m j).h
      (fun l x i => ∑ k, fold (P.wP m j) x l (A k) i * fold (P.wS m) x l (B k) i) x t) e.1
    = ∑ k, fold (P.wP m j) x n (A k) (fun _ => 0) * fold (P.wS m) x n (B k) (fun _ => 0)
      + ∑ i, ∑ k, A k i * B k i := by
  rw [phase_sum x (P.phR m j) _ (fun t => (2 * m t, 0)) h1
    (fun t i => .sum _ fun k _ => (P.fP_dg hm j x t _ _).mul (P.fS_dg hm x t _ _) (by simp; omega) le_rfl)
    fun t d i => by simp only [mul_sum, P.fP_pt hm, P.fS_pt hm]; simp [phR]]
  simp [phR, fold_zero]
end Reduction

variable (η : K) (l : ℕ) (c : ℕ → Ans K) (S : (Pos → K) × (Call → Lin K)) (W Wx : Call → Lin K)
def Cl (r : Fin 6 → K × K) (S : (Pos → K) × (Call → Lin K)) (m : ℕ) : K :=
  ∑ I, eqQ r I * (∑ i, S.1 i * P.low η W m I i + ipW (S.2 I) (Wx I))
def JW (r : Fin 6 → K × K) : K := ∑ y, ∑ b, (∑ I, eqQ r I * S.2 I y b) * ∑ I, eqQ r I * Wx I y b

theorem layerQ (r x : Fin 6 → K × K) : ∑ t, ∑ e : {e : Mo (2, 2) // e ≠ 0}, (phQ r).fac x t e.1 *
    cof (2, 2) ((phQ r).h (P.valQ η l S W Wx) x t) e.1
    = ∑ i, S.1 i * (P.til η l W x 0 i * P.til η l W x 1 i + P.til η l W x 2 i) + JW S Wx x
      + P.Cl η W Wx r S (l + 1) := by
  have d := fun (t : Fin 6) T i => fold_dg wQ x T i t (wQ_dg t)
  rw [phase_sum x (phQ r) _ (fun _ => (2, 2)) (fun t => wQ_sum t _)
    (fun t I => .add (.sum _ fun i _ => .cmul _ (.add ((d t _ _).mul (d t _ _) le_rfl le_rfl)
      ((d t _ _).le (by simp) (by simp)))) (.sum _ fun _ _ => .sum _ fun _ _ => (d t _ _).mul (d t _ _) le_rfl le_rfl))
    fun t k I => by simp only [valQ, phQ, fold_pt wQ x _ _ t _ k 1 (wQ_pt t k), one_mul]]
  simp only [valQ, fold_full, fold_zero]; rfl

theorem layerR (r : Fin 6 → K × K) (pad : K) (h0 : S.1 istar = 0) :
    ∑ t, ∑ e : {e : Mo (9, 0) // e ≠ 0}, (P.phR (fun _ => 3) 6).fac (xs c 6) t e.1 *
      cof (9, 0) ((P.phR (fun _ => 3) 6).h (P.valR η l S W r pad) (xs c 6) t) e.1
    = P.uu c S * ((∑ i, P.nu c i * P.til η l W r 0 i + P.nu c istar * pad) * ∑ i, P.nu c i * P.til η l W r 1 i
        + ∑ i, P.nu c i * P.til η l W r 2 i)
      + ∑ i, S.1 i * (P.til η l W r 0 i * P.til η l W r 1 i + P.til η l W r 2 i) := by
  have hm : ∀ t : Fin 6, (fun _ => 3 : Fin 6 → ℕ) t ≤ 4 := fun _ => by simp
  have d := P.fS_dg hm (xs c 6)
  rw [phase_sum (xs c 6) (P.phR (fun _ => 3) 6) _ (fun _ => (9, 0)) P.a1.1
    (fun t i => (P.fP_dg hm 6 _ t _ _).mul (d' := (6, 0)) (.add ((d t _ _).mul (d t _ _) le_rfl le_rfl)
      ((d t _ _).le (by simp) le_rfl)) le_rfl le_rfl)
    fun t k i => by simp only [valR, P.fP_pt hm, P.fS_pt hm]; simp [phR]]
  simp only [valR, fold_full, fold_zero, mul_add (∏ _, _), sum_add_distrib, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, if_true]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs with e <;> simp [phR, e, h0]

theorem ipW_add (A B V : Lin K) : ipW (fun y j => A y j + B y j) V = ipW A V + ipW B V := by
  simp [ipW, add_mul, sum_add_distrib]
theorem ipW_mul (a : K) (A V : Lin K) : ipW (fun y j => a * A y j) V = a * ipW A V := by
  simp [ipW, mul_sum, mul_assoc]
theorem ipW_div (a : K) (A V : Lin K) : ipW (fun y j => A y j / a) V = ipW A V / a := by
  simp [ipW, sum_div, div_mul_eq_mul_div]
theorem ipW_sum {ι : Type} [Fintype ι] (A : ι → Lin K) (V : Lin K) :
    ipW (fun y j => ∑ k, A k y j) V = ∑ k, ipW (A k) V := by
  simp only [ipW, sum_mul]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
theorem ipW_ite (p : Prop) [Decidable p] (A V : Lin K) :
    ipW (fun y j => if p then A y j else 0) V = if p then ipW A V else 0 := by
  split_ifs <;> simp [ipW]

theorem pull {x : Fin 8 → K} (hv : P.Valid x W) (hl : l ≤ 3)
    (hW : ∀ I y, yv y < 8 * P.na → W I y = Wx I y) (hn : l = 3 → ∀ I, eqQ (xs c 0) I ≠ 0) (a : K) :
    P.Cl η W Wx (xs c 0) (P.next η l c S a) l = ∑ k, ∑ i, P.om c S a k i * P.til η l W (xs c 0) k i
      + JW S Wx (xs c 0) + if l = 3 then ∑ w, pc c w * x w else 0 := by
  have ag : ∀ (A : Lin K) I, (∀ y, 8 * P.na ≤ yv y → A y = 0) → ipW A (Wx I) = ipW A (W I) :=
    fun A I z => sum_congr rfl fun y _ => by
      by_cases k : yv y < 8 * P.na
      · rw [hW I y k]
      · simp [z y (by omega)]
  have a1 : ∀ k i I, ipW (P.fw l k i) (Wx I) = ipW (P.fw l k i) (W I) :=
    fun k i I => ag _ I fun y z => (P.data y z).1 _ _ _
  have a2 : ∀ k I' i e I, ipW (P.gl k I' i e I) (Wx I) = ipW (P.gl k I' i e I) (W I) :=
    fun k I' i e I => ag _ I fun y z => (P.data y z).2.1 _ _ _ _ _
  have a3 : ∀ w I, ipW (P.pw w) (Wx I) = ipW (P.pw w) (W I) := fun w I => ag _ I fun y z => (P.data y z).2.2 _
  have c1 : ∀ I i', (if P.chk l i' then c 12 1 * P.nu c i' else 0) * P.low η W l I i' = 0 := fun I i' => by
    split_ifs with k <;> simp [hv.chk η l I i' hl, k]
  have jw : ∑ I, eqQ (xs c 0) I * ipW (fun y j => ∑ I', eqQ (xs c 0) I' * S.2 I' y j) (Wx I)
      = JW S Wx (xs c 0) := by
    show _ = ipW (fun y b => ∑ I, eqQ (xs c 0) I * S.2 I y b) fun y b => ∑ I, eqQ (xs c 0) I * Wx I y b
    generalize (fun y b => ∑ I, eqQ (xs c 0) I * S.2 I y b) = A
    simp only [ipW, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have sw : ∀ G : Fin 3 → Pos → Call → K, ∑ I, eqQ (xs c 0) I * ∑ k, ∑ i, P.om c S a k i * G k i I
      = ∑ k, ∑ i, P.om c S a k i * ∑ I, eqQ (xs c 0) I * G k i I := fun G => by
    simp only [mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have ft : ∀ I, ∑ i', (∑ k, ∑ i, P.om c S a k i * P.ft l k i i') * P.low η W l I i'
      = ∑ k, ∑ i, P.om c S a k i * ∑ i', P.ft l k i i' * P.low η W l I i' := fun I => by
    simp only [mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  simp only [Cl, next, add_mul, c1, add_zero, ft, ipW_add, mul_add, sum_add_distrib, jw, til, abc, form]
  simp only [ipW_ite, ipW_div, ipW_add, ipW_sum, ipW_mul, a1, a2, a3, sw]
  by_cases e : l = 3
  · simp only [if_pos e, mul_div_cancel₀ _ (hn e _), sum_add_distrib, sum_ite_eq', mem_univ, if_true, hv.pub]
    have : ∑ I, ∑ k, ∑ i, P.om c S a k i * ∑ I', eqQ (xs c 0) I' * ∑ e : Fin 3, η ^ e.val * ipW (P.gl k I' i e I) (W I)
        = ∑ k, ∑ i, P.om c S a k i * ∑ I', eqQ (xs c 0) I' * ∑ e : Fin 3, η ^ e.val * ∑ I, ipW (P.gl k I' i e I) (W I) := by
      rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [← mul_sum, sum_comm]; refine congrArg _ (sum_congr rfl fun _ _ => ?_)
      rw [← mul_sum, sum_comm]; simp only [mul_sum]
    rw [this]; ring
  · simp only [if_neg e, mul_zero, sum_const_zero]; ring

theorem layer {x : Fin 8 → K} (hv : P.Valid x W) (hl : l ≤ 3)
    (hW : ∀ I y, yv y < 8 * P.na → W I y = Wx I y) (hn : l = 3 → ∀ I, eqQ (xs c 0) I ≠ 0) (r) (pad : K)
    (h0 : S.1 istar = 0) :
    (∑ t, ∑ e : {e : Mo (2, 2) // e ≠ 0}, (phQ r).fac (xs c 0) t e.1 *
      cof (2, 2) ((phQ r).h (P.valQ η l S W Wx) (xs c 0) t) e.1)
    + (∑ t, ∑ e : {e : Mo (9, 0) // e ≠ 0}, (P.phR (fun _ => 3) 6).fac (xs c 6) t e.1 *
      cof (9, 0) ((P.phR (fun _ => 3) 6).h (P.valR η l S W (xs c 0) pad) (xs c 6) t) e.1)
    + c 12 0 * ∑ i, P.nu c i * P.til η l W (xs c 0) 0 i
    = P.Cl η W Wx (xs c 0) (P.next η l c S (∑ i, P.nu c i * P.til η l W (xs c 0) 0 i + P.nu c istar * pad)) l
      + P.Cl η W Wx r S (l + 1) + if l = 3 then ∑ w, pc c w * x w else 0 := by
  rw [layerQ, layerR _ _ _ _ _ _ _ _ h0, pull _ _ _ _ _ _ _ hv hl hW hn]
  simp only [om, Fin.sum_univ_three, mul_assoc, ← mul_sum, Matrix.cons_val]
  linear_combination (∑ i, S.1 i * (P.til η l W (xs c 0) 0 i * P.til η l W (xs c 0) 1 i
    + P.til η l W (xs c 0) 2 i) - if l = 3 then ∑ w, pc c w * x w else 0) * two0 (K := K)

theorem Qs_spec {x : Fin 8 → K} (hv : P.Valid x W) (r) (cs) (η : K) :
    ∑ I, eqQ r I * ∑ i, P.U0 cs i * P.low η W 4 I i
      = Mv η * (P.Qs r (P.U0 cs) W 0 + η * P.Qs r (P.U0 cs) W 1) := by
  have ex : ∃ q : Fin 2 → K, ∀ η, ∑ I, eqQ r I * ∑ i, P.U0 cs i * P.low η W 4 I i = Mv η * (q 0 + η * q 1) := by
    choose q hq using hv.glue
    let Ug : Fin 16 → K := fun g => if e : ∃ i, P.grp i = some g then P.U0 cs e.choose else 0
    refine ⟨fun k => ∑ I, eqQ r I * ∑ g, Ug g * q I g k, fun η => ?_⟩
    have : ∀ I, ∑ i, P.U0 cs i * P.low η W 4 I i = ∑ g, Ug g * (Mv η * (q I g 0 + η * q I g 1)) := fun I => by
      simp only [← hq, mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      cases e : P.grp i with
      | none => simp [hv.off η I i e]
      | some g =>
        have ex : ∃ i, P.grp i = some g := ⟨i, e⟩
        simp [Ug, dif_pos ex, P.U0g cs _ _ g e ex.choose_spec]
    simp only [this, mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [Qs, dif_pos ex]; exact ex.choose_spec η
end MaskedHiding.LeafRounds.Prog
