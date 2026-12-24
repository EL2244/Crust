import MaskedHiding.LeafLayers
open Finset Classical Module Polynomial
noncomputable section
namespace MaskedHiding.LeafRounds.Prog
open Top (two0)
variable {F K : Type} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K] (P : Prog F K)
variable [IsScalarTower (ZMod 2) F K] (s h : ℕ → Ans K) (u f : P.Tb)

theorem hY : ∀ t, mY t ≤ 4 := by decide

theorem sum_fx (p : Fin P.k) (g : Fin 2 → Y → K) :
    ∑ u, ∑ y, g u y * P.fx f u p y = ∑ r : Rw P.na, f r p • g r.1.1 r.1.2 := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_subtype_add_sum_subtype fun r : Fin 2 × Y =>
    yv r.2 < 8 * P.na ∨ (r.1 = 0 ∧ yv r.2 < 8 * P.na + 4), sum_eq_zero (s := (univ : Finset {r : Fin 2 × Y // ¬ _})),
    add_zero]
  · exact sum_congr (by congr) fun r _ => by rw [fx, dif_pos r.2, Algebra.smul_def, mul_comm]
  · intro r _; rw [fx, dif_neg r.2, mul_zero]

def sv (b : Fin 16) : K := ∑ r : Rw P.na, ∑ p : Fin P.k, P.b.repr (f r p) b • P.wt s r.1.1 r.1.2 p

theorem s_eq (hf : ∀ r p, p.val < 32 → f r p = 0) (b) :
    fold (P.wS mY) (xs s 13) 4 (fun y => ∑ I, eqQ (xs s 0) I * P.bits f I y b) (fun _ => 0) = P.sv s f b := by
  simp only [fold_full, bits, mul_sum, sv]
  rw [← Fintype.sum_prod_type', sum_comm]; refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (r.1.2, callOf r.1.1 p)]
  · unfold wt; split_ifs with a k
    · simp [hf r p k]
    · rw [Algebra.smul_def]; ring
    all_goals simp at a
  · intro q _ n; rw [if_neg fun e => n (Prod.ext e.1.symm e.2.symm)]; simp
  · simp

theorem switch (e : ℕ) : ∑ b, algebraMap F K (P.b b) * P.sv s f b ^ 2 ^ e
    = ∑ p : Fin P.k, ∑ r : Rw P.na, f r p • P.wt s r.1.1 r.1.2 p ^ 2 ^ e := by
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  simp only [sv, sum_pow_char_pow, _root_.smul_pow, ZMod.pow_card_pow, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin P.k)))]; refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [← P.b.sum_repr (f r p), sum_smul]
  exact sum_congr rfl fun b _ => by rw [smul_assoc, mul_smul_comm, Algebra.smul_def (P.b b)]

theorem frob_eq : (frob s fun e => ∑ b, algebraMap F K (P.b b) * P.sv s f b ^ e)
    = ∑ y, ∑ k : Fin 2 × Fin P.k, P.w6 s k.1 k.2 y * P.fx f k.1 k.2 y := by
  rw [sum_comm, Fintype.sum_prod_type_right]
  simp only [sum_fx, frob, switch, w6, smul_sum, mul_sum, mul_smul_comm]
  rw [← Fintype.sum_prod_type', sum_comm]; refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun r _ => Fintype.sum_prod_type _

theorem sum_one (g : Fin 2 → K) : ∑ i : ∀ _ : Fin 1, Fin (1 + 1), g (i 0) = ∑ u, g u :=
  Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun _ => rfl

theorem step6 : (∑ t, ∑ e : {e : Mo (2 * mY t, 0) // e ≠ 0}, (P.phR mY 18).fac (xs s 18) t e.1 *
      cof (2 * mY t, 0) ((P.phR mY 18).h (P.val6 s f) (xs s 18) t) e.1)
    + (∑ t : Fin 1, ∑ e : {e : Mo (2, 0) // e ≠ 0}, (P.phR (fun _ => 1) 22).fac (xs s 22) t e.1 *
      cof (2, 0) ((P.phR (fun _ => 1) 22).h (P.val7 s f) (xs s 22) t) e.1)
    + (frob s fun e => ∑ b, algebraMap F K (P.b b) * P.sv s f b ^ e)
    = ∑ p : Fin P.k, P.al s p * ∑ r, f r p • P.ga s r := by
  have a := P.ip_sum hY 18 (xs s 18) (fun k : Fin 2 × Fin P.k => P.w6 s k.1 k.2) (fun k => P.fx f k.1 k.2) P.a1.2.2.1
  have b := P.ip_sum (m := fun _ : Fin 1 => 1) (fun _ => by simp) 22 (xs s 22) (fun (p : Fin P.k) i => P.w7 s p (i 0))
    (fun p i => fold (P.wS mY) (xs s 18) 4 (P.fx f (i 0) p) fun _ => 0) P.a1.2.2.2
  have v6 : P.val6 s f = fun l x i => ∑ k : Fin 2 × Fin P.k,
      fold (P.wP mY 18) x l (P.w6 s k.1 k.2) i * fold (P.wS mY) x l (P.fx f k.1 k.2) i := by
    funext l x i; rw [Fintype.sum_prod_type]; rfl
  rw [sum_one fun u => ∑ p : Fin P.k, P.w7 s p u * fold (P.wS mY) (xs s 18) 4 (P.fx f u p) fun _ => 0,
    ← Fintype.sum_prod_type' fun (u : Fin 2) (p : Fin P.k) =>
      P.w7 s p u * fold (P.wS mY) (xs s 18) 4 (P.fx f u p) fun _ => 0] at b
  have c : ∀ p : Fin P.k, fold (P.wP (fun _ : Fin 1 => 1) 22) (xs s 22) 1 (fun i => P.w7 s p (i 0)) (fun _ => 0) *
      fold (P.wS fun _ : Fin 1 => 1) (xs s 22) 1 (fun i => fold (P.wS mY) (xs s 18) 4 (P.fx f (i 0) p) fun _ => 0)
        (fun _ => 0) = P.al s p * ∑ r, f r p • P.ga s r := fun p => by
    rw [fold_full, fold_full]
    simp only [Fin.prod_univ_one]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact sum_one fun u => P.Λ 2 u (s 22 0) / P.a 22 u * P.w7 s p u
    · refine (sum_one fun u => P.Λ 2 u (s 22 0) * fold (P.wS mY) (xs s 18) 4 (P.fx f u p) fun _ => 0).trans ?_
      refine Eq.trans ?_ (P.sum_fx f p fun u y => (∏ t, P.wS mY t (xs s 18 t) (y t)) * P.Λ 2 u (s 22 0))
      simp only [fold_full, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [c] at b
  rw [v6, a, frob_eq]
  erw [b]
  unfold w7
  linear_combination (∑ y, ∑ k : Fin 2 × Fin P.k, P.w6 s k.1 k.2 y * P.fx f k.1 k.2 y
    + ∑ k : Fin 2 × Fin P.k, fold (P.wP mY 18) (xs s 18) 4 (P.w6 s k.1 k.2) (fun _ => 0) *
      fold (P.wS mY) (xs s 18) 4 (P.fx f k.1 k.2) fun _ => 0) * two0 (K := K)

theorem st_idle (a n) : (P.st h a n).1 istar = 0 := by
  cases n with
  | zero => exact P.idle.1 _
  | succ n => simp [st, next, P.idle.2.1, P.idle.2.2]

theorem total {x : Fin 8 → K} (hv : P.Valid x (P.wit u)) (hf : ∀ r p, p.val < 32 → f r p = 0)
    (hW : ∀ I y, yv y < 8 * P.na → P.wit u I y = P.bits f I y) (hn : ∀ I, eqQ (xs (P.lc h 0) 0) I ≠ 0)
    (id : Fin 4 → K) (π : Wi → K) :
    P.vv h x ((P.sv (P.lc h 3) f, fun n => P.tA h (P.wit u) n + P.nu (P.lc h n) istar * id n),
      fun i => P.tv h u f id i + π i)
    = ∑ p : Fin P.k, P.al (P.lc h 3) p * ∑ r, f r p • P.ga (P.lc h 3) r
      + (∑ i, P.fac h (.inl i) * π i + ∑ n, P.fac h (.inr n) * id n) := by
  set a : Fin 4 → K := fun n => P.tA h (P.wit u) n + P.nu (P.lc h n) istar * id n with ha
  let Cn : ℕ → K := fun n => P.Cl (P.eta h) (P.wit u) (P.bits f) (P.rr h n) (P.st h a n) (4 - n)
  have L := fun n : Fin 4 => P.layer (P.eta h) (3 - n) (P.lc h n) (P.st h a n) _ _ hv (by omega) hW
    (fun e => by rwa [show n.val = 0 by omega]) (P.rr h n) (id n) (P.st_idle h a n)
  have L' : ∀ n : Fin 4, _ = Cn (n + 1) + Cn n + if n = 0 then ∑ w, pc (P.lc h 0) w * x w else 0 := fun n => by
    refine (L n).trans ?_
    fin_cases n <;> rfl
  have S := sum_congr rfl fun n (_ : n ∈ univ) => L' n
  rw [sum_add_distrib (f := fun n : Fin 4 => Cn (n + 1) + Cn n),
    Fin.sum_univ_eq_sum_range (fun n => Cn (n + 1) + Cn n), tele, sum_ite_eq', if_pos (mem_univ _),
    sum_add_distrib, sum_add_distrib] at S
  have c0 : Cn 0 = _ := (sum_congr rfl fun I _ => by simp [ipW, st]).trans
    (P.Qs_spec _ hv (P.rr h 0) (fun i => h i) (P.eta h))
  have c4 : Cn 4 = ∑ y, ∑ b, (P.st h a 4).2 call0 y b * ∑ I, eqQ (xs (P.lc h 3) 0) I * P.bits f I y b := by
    have : ∀ I, (P.st h a 4).2 I = (P.st h a 4).2 call0 := fun I => by
      funext y j; rw [st]; simp [next]
    simp only [Cn, Cl, this, low, Nat.sub_self, Pi.zero_apply, mul_zero, sum_const_zero, zero_add, rr]
    generalize (P.st h a 4).2 call0 = A
    simp only [ipW, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have s5 := P.ip_sum hY 13 (xs (P.lc h 3) 13) (fun b y => (P.st h a 4).2 call0 y b)
    (fun b y => ∑ I, eqQ (xs (P.lc h 3) 0) I * P.bits f I y b) P.a1.2.1
  simp only [P.s_eq _ f hf] at s5
  have s6 := P.step6 (P.lc h 3) f
  let G : Rd → K := fun ρ => ∑ e : {e : Mo (dg ρ) // e ≠ 0}, P.facR h ρ e.1 * cof (dg ρ) (P.poly h u f id ρ) e.1
  have w : ∑ i, P.fac h (.inl i) * P.tv h u f id i = Cn 0 + (∑ n, ∑ t, G (.inl (n, t))
      + (∑ n, ∑ t, G (.inr (.inl (n, t))) + (∑ t, G (.inr (.inr (.inl t)))
      + (∑ t, G (.inr (.inr (.inr (.inl t)))) + ∑ t, G (.inr (.inr (.inr (.inr t)))))))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, c0]
    congr 1
    simp only [Fin.sum_univ_two, fac, tv]; simp; ring
  have e : ∑ n : Fin 4, P.lc h n 12 0 * a n = ∑ n : Fin 4, P.lc h n 12 0 * P.tA h (P.wit u) n
      + ∑ n, P.fac h (.inr n) * id n := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun n _ => by simp only [ha, fac]; ring
  simp only [vv, mul_add, sum_add_distrib, e, w]
  rw [← c4] at s5
  have key : ∀ q r v5 v6 v7 t c0 c4 X Js Fr A Lm Li : K, q + r + t = c4 + c0 + X → v5 = Js + c4 →
      v6 + v7 + Fr = A → c0 + (q + (r + (v5 + (v6 + v7)))) + Lm + (t + Li) + X + Js + Fr = A + (Lm + Li) := by
    intro q r v5 v6 v7 t c0 c4 X Js Fr A Lm Li a b c
    linear_combination a + b + c + (c0 + c4 + X + Js) * two0 (K := K)
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ S s5 s6
end MaskedHiding.LeafRounds.Prog
