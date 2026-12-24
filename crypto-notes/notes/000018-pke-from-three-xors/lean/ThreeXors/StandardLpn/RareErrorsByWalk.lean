import ThreeXors.StandardLpn.NoisyLowRankMatrix
import ThreeXors.StandardLpn.SamplerStepsFromBias

/-! # Making the errors rare

LPN at a constant noise rate gives a pseudorandom matrix that is a matrix of low rank plus rare errors
(`rare_errors_by_walk`). Each entry is drawn by a random walk of h steps, driven by the same entry of h matrices of rank
D. So it is almost always a function of those h entries, and that raises the bound on the rank to (D + 1)^h.

The main theorem does not need this file. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.WeakPrfs.Lin NoisyParity Classical

/-- A function of h bits, each an inner product of dimension D plus a bit c t, is a sum of (D + 1)^h products. In each
product, one factor depends only on the vectors A of the column, and the other only on σ and c, which belong to the
row. -/
theorem function_of_inner_products_eq_sum {h D : ℕ} (φ : V h → F2) (A σ : Fin h → V D) (c : V h) :
    φ (fun t => c t + ∑ l, A t l * σ t l) =
      ∑ f : Fin h → Option (Fin D), (∏ t, (f t).elim 1 (A t)) *
        ∑ w : V h, φ w * ∏ t, (f t).elim (1 + w t + c t) (σ t) := by
  -- Write φ as a sum of indicators of points, each a product of h factors.
  have ind (v : V h) : φ v = ∑ w : V h, φ w * ∏ t, (1 + w t + v t) := by
    rw [Fintype.sum_eq_single v fun w ne => ?_, prod_eq_one fun t _ => (by decide : ∀ p : F2, 1 + p + p = 1) _, mul_one]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 ne
    rw [prod_eq_zero (mem_univ t) ((by decide : ∀ p q : F2, p ≠ q → 1 + p + q = 0) _ _ ht), mul_zero]
  rw [ind]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => ?_
  -- Each factor is a sum of D + 1 products. Multiply out.
  have each (t : Fin h) : 1 + w t + (c t + ∑ l, A t l * σ t l) =
      ∑ o : Option (Fin D), o.elim 1 (A t) * o.elim (1 + w t + c t) (σ t) := by
    rw [Fintype.sum_option, ← add_assoc]
    exact congrArg₂ (· + ·) (one_mul _).symm rfl
  rw [prod_congr rfl fun t _ => each t, Fintype.prod_sum, Finset.mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_mul_distrib, mul_left_comm]

/-- Let M plus noise be pseudorandom. At each entry, run the walk on h independent copies of M without noise, shifted by
sh. Then the results are pseudorandom. Indeed, a noisy copy of M makes the walk take one more step, where uniform bits
leave it as it was, and it starts out uniform. -/
theorem walk_output_pseudorandom {a b h : ℕ} {Θ S C Pos : Type} [Finite Θ] [Nonempty Θ] [Finite S] [Nonempty S]
    [Finite C] [Nonempty C] [Finite Pos] {draw : ℕ → V h → Θ → V 1} {big : ℕ → V h → F2 → Θ → V 1}
    (d0 : ∀ v, law (draw 0 v) = unif (V 1)) (loc : ∀ t v v', (∀ i : Fin h, i.1 < t → v i = v' i) → big t v = big t v')
    (fair : ∀ (t : Fin h) v, (law fun q : F2 × Θ => big t v q.1 q.2) = law (draw t v))
    (noisy : ∀ (t : Fin h) v, (law fun q : Fin (b + 1) × Θ => big t v (v t + nz a q.1) q.2) = law (draw (t + 1) v))
    {M : S → Pos → F2} (sh : C → Pos → V h) {s : ℕ} {ε : ℝ}
    (prf : Pseudorandom s ε fun (ω : S × (Pos → Fin (b + 1))) q => M ω.1 q + nz a (ω.2 q)) :
    Pseudorandom s (h * ε) fun (ω : ((Fin h → S) × C) × (Pos → Θ)) q =>
      draw h (fun t => sh ω.1.2 q t + M (ω.1.1 t) q) (ω.2 q) := by
  -- Hybrid t draws every entry after t steps of the walk. Hybrid 0 is uniform.
  let wd (w : (Fin h → S) × C) (q : Pos) : V h := fun t => sh w.2 q t + M (w.1 t) q
  let H (t : ℕ) (ω : ((Fin h → S) × C) × (Pos → Θ)) : Pos → V 1 := fun q => draw t (wd ω.1 q) (ω.2 q)
  have h0 : law (H 0) = unif _ := law_prod_const fun w => law_pi_unif (X := fun q => draw 0 (wd w q)) fun q => d0 _
  have step (n : ℕ) (hn : n < h) : law (H n) ≈[s, ε] law (H (n + 1)) := by
    -- Φ takes a full move at each entry, in a direction given by y. It costs no gates, so y may be noisy M or uniform.
    let t : Fin h := ⟨n, hn⟩
    let Φ (ξ : ((Fin h → S) × C) × (Pos → Θ)) (y : Pos → F2) : Pos → V 1 :=
      fun q => big t (wd ξ.1 q) (sh ξ.1.2 q t + y q) (ξ.2 q)
    have cΦ (ξ) : IsShift (Φ ξ) :=
      .pi fun q => (IsShift.of_F2 fun y => big t (wd ξ.1 q) (sh ξ.1.2 q t + y) (ξ.2 q)).comp (.apply q)
    let X1 (p : (((Fin h → S) × C) × (Pos → Θ)) × S × (Pos → Fin (b + 1))) := Φ p.1 fun q => M p.2.1 q + nz a (p.2.2 q)
    let Y1 (p : (((Fin h → S) × C) × (Pos → Θ)) × (Pos → F2)) := Φ p.1 p.2
    have st : law X1 ≈[s, ε] law Y1 := Indist.law_prod fun ξ => Indist.map_shift prf (cΦ ξ)
    -- With uniform y, this is hybrid n.
    let Y2 (ω : ((Fin h → S) × C) × (Pos → F2 × Θ)) : Pos → V 1 :=
      fun q => big t (wd ω.1 q) (sh ω.1.2 q t + (ω.2 q).1) (ω.2 q).2
    have e1 : law Y1 = law Y2 := law_equiv (⟨fun p => (p.1.1, fun q => (p.2 q, p.1.2 q)),
      fun ω => ((ω.1, fun q => (ω.2 q).2), fun q => (ω.2 q).1), fun _ => rfl, fun _ => rfl⟩ :
      ((((Fin h → S) × C) × (Pos → Θ)) × (Pos → F2)) ≃ (((Fin h → S) × C) × (Pos → F2 × Θ))) Y2
    have e2 : law Y2 = law (H n) := law_prod_congr fun w =>
      law_pi_congr (X := fun i (q : F2 × Θ) => big t (wd w i) (sh w.2 i t + q.1) q.2)
        (Y := fun i => draw n (wd w i)) fun i =>
        (law_comp_fst (e := fun (_ : Θ) (y : F2) => sh w.2 i t + y)
           (fun _ => law_add_left _) fun q : F2 × Θ => big t (wd w i) q.1 q.2).trans (fair t _)
    -- With copy number n of M plus noise, it is hybrid n + 1.
    let X3 (ω : ((Fin h → S) × C) × (Pos → Fin (b + 1) × Θ)) : Pos → V 1 :=
      fun q => big t (wd ω.1 q) (wd ω.1 q t + nz a (ω.2 q).1) (ω.2 q).2
    have e3 : law X3 = law (H (n + 1)) := law_prod_congr fun w =>
      law_pi_congr (X := fun i (q : Fin (b + 1) × Θ) => big t (wd w i) (wd w i t + nz a q.1) q.2)
        (Y := fun i => draw (n + 1) (wd w i))
        fun i => noisy t _
    -- The move does not otherwise depend on that copy, so the copy may be drawn afresh.
    let X2 (ω : (((Fin h → S) × S) × C) × (Pos → Fin (b + 1) × Θ)) :=
      X3 ((Function.update ω.1.1.1 t ω.1.1.2, ω.1.2), ω.2)
    have e4 : law X2 = law X3 :=
      law_comp_fst (e := fun _ (p : ((Fin h → S) × S) × C) => (Function.update p.1.1 t p.1.2, p.2))
      (fun _ => law_comp_fst (e := fun _ (p : (Fin h → S) × S) => Function.update p.1 t p.2)
        (fun _ => law_update (K := fun _ => S) t) fun p => p) X3
    have e5 : law X1 = law X2 := by
      refine Eq.trans ?_ (law_equiv (⟨fun p => (((p.1.1.1, p.2.1), p.1.1.2), fun q => (p.2.2 q, p.1.2 q)),
        fun ω => (((ω.1.1.1, ω.1.2), fun q => (ω.2 q).2), ω.1.1.2, fun q => (ω.2 q).1), fun _ => rfl, fun _ => rfl⟩ :
        ((((Fin h → S) × C) × (Pos → Θ)) × S × (Pos → Fin (b + 1))) ≃
          ((((Fin h → S) × S) × C) × (Pos → Fin (b + 1) × Θ))) X2)
      refine law_congr fun p => funext fun q => ?_
      show big t (wd p.1.1 q) (sh p.1.1.2 q t + (M p.2.1 q + nz a (p.2.2 q))) (p.1.2 q) =
        big t (wd (Function.update p.1.1.1 t p.2.1, p.1.1.2) q)
        (wd (Function.update p.1.1.1 t p.2.1, p.1.1.2) q t + nz a (p.2.2 q)) (p.1.2 q)
      have f1 : big t (wd p.1.1 q) = big t (wd (Function.update p.1.1.1 t p.2.1, p.1.1.2) q) := loc _ _ _ fun r hr =>
        congrArg (fun w => sh p.1.1.2 q r + M w q)
          (Function.update_of_ne (fun e => by rw [e] at hr; exact lt_irrefl _ hr) _ _).symm
      have f2 : wd (Function.update p.1.1.1 t p.2.1, p.1.1.2) q t = sh p.1.1.2 q t + M p.2.1 q :=
        congrArg (fun w => sh p.1.1.2 q t + M w q) (Function.update_self ..)
      rw [f1, f2, add_assoc]
    rw [e5, e4, e3, e1, e2] at st
    exact st.symm
  -- Chain the h hybrids.
  have all : law (H 0) ≈[s, h * ε] law (H h) := Indist.chain (H := fun n => law (H n)) step
  rw [h0] at all
  exact all.symm

/-- The results of the walk are pseudorandom, and by `function_of_inner_products_eq_sum` their likely values form a
matrix of low rank. A random shift for each row makes the h bits uniform, so the errors within a column are rare and
independent. -/
theorem rare_errors_by_walk : AnyRateGivesLowRankPlusSparse := by
  refine ⟨64, fun n x ζ h η D a b L L' hD x1 ab hh hη le lpn => ?_⟩
  -- Run the walk on h matrices of LPN without their noise, with a random shift for each row.
  obtain ⟨Θ, _, _, draw, big, φ, d0, loc, fair, noisy, err⟩ := walk_exists_for_one_bit ab hh
  have prf := walk_output_pseudorandom d0 loc fair noisy (fun (c : V n × V n → V h) (q : (V n × V n) × V n) => c q.1)
      (lpn.matrix (L := L) hD (by omega))
  let wd (F : Fin h → LowRankFactors n D) (c : V h) (q : (V n × V n) × V n) : V h := fun t => c t + (F t).entry q
  -- An error is a difference between the result and its likely value φ.
  let N (v : V h) (θ : Θ) : F2 := draw h v θ 0 + φ v 0
  have asc := law_bijective
    (Equiv.prodAssoc (Fin h → LowRankFactors n D) (V n × V n → V h) ((V n × V n) × V n → Θ)).symm.bijective
  refine ⟨(Fin h → LowRankFactors n D) × (V n × V n → V h) × ((V n × V n) × V n → Θ), inferInstance, inferInstance,
    Fin h → Option (Fin D), inferInstance,
    fun ω f ξ => ∏ t, (f t).elim 1 ((ω.1 t).1 ξ),
    fun ω f r => ∑ w : V h, φ w 0 * ∏ t, (f t).elim (1 + w t + ω.2.1 r t) ((ω.1 t).2 r),
    fun ω r ξ => N (wd ω.1 (ω.2.1 r) (r, ξ)) (ω.2.2 (r, ξ)), ?_, ?_, fun ξ Y => ?_⟩
  -- The rank is at most (D + 1)^h.
  · rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_comm, pow_mul]
    have := Nat.two_pow_pos x
    exact Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
  -- The products and the errors add up to the results of the walk, which are pseudorandom.
  · have a1 := ((prf.uncurry.restrict (Prod.mk_left_injective (0 : Fin 1))).comp_key asc).mono le_rfl (δ := lv L) (by
      rw [← mul_assoc]
      refine NoisyTools.mul_err_le (x := η + 2 * n) ?_ (by omega)
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hη) (by positivity))
    refine (congrArg _ (funext fun ω => funext fun q => ?_)).mp a1
    have ex := function_of_inner_products_eq_sum (fun w => φ w 0) (fun t => (ω.1 t).1 q.2) (fun t => (ω.1 t).2 q.1)
      (ω.2.1 q.1)
    beta_reduce at ex ⊢
    rw [← ex]
    exact (by decide : ∀ p r : F2, p = r + (p + r)) _ _
  -- Fix the matrices. With a uniform shift, each entry is an error with probability at most 2^-ζ.
  refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun F => ?_)
  have one (r : V n × V n) : ((unif (V h × Θ)).pr fun k => N (wd F k.1 (r, ξ)) k.2 = 1) ≤ 1 / 2 ^ ζ := by
    have mv := law_comp_fst (e := fun (_ : Θ) (c : V h) => c + fun t => (F t).entry (r, ξ))
      (fun _ => law_add_right _) fun p : V h × Θ => p
    rw [← law_id, ← mv, pr_law] at err
    refine le_trans (Law.pr_mono _ fun k w e => ?_) err
    have e' : draw h (wd F k.1 (r, ξ)) k.2 0 = φ (wd F k.1 (r, ξ)) 0 := congrFun e 0
    exact (by decide : ∀ p r : F2, p + r = 1 → p ≠ r) _ _ w e'
  -- Within a column, the shifts and the coins are independent.
  have col : (law fun (p : (V n × V n → V h) × ((V n × V n) × V n → Θ)) r => (p.1 r, p.2 (r, ξ))) = unif _ :=
    (law_comp_snd (e := fun _ (θ : (V n × V n) × V n → Θ) r => θ (r, ξ))
       (fun _ => law_restrict (Prod.mk_left_injective ξ))
      fun (p : (V n × V n → V h) × (V n × V n → Θ)) r => (p.1 r, p.2 r)).trans
      (law_pi_pair_unif (X := fun _ k => k) fun _ => law_id)
  have := pr_all_independent_le_two_pow one Y
  rw [← col, pr_law] at this
  exact this

end Pke.GeneralProof
