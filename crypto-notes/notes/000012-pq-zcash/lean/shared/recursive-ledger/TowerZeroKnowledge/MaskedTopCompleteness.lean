import TowerZeroKnowledge.TaggedProvers
/-! The honest words of the masked top, phase by phase; each phase keeps true claims true and residuals zero (perfect completeness). -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Msg Cell β : Type} [Field K] [Fintype K] [CharP K 2] (s : Src K Cell)
abbrev QT (K Cell α : Type) := PT (Tg K) Cell α
noncomputable def qI (k N j : ℕ) (U S : ℕ → K) : QT K Cell (List K) := rT (s.ch 1) 2 2 (2 * ·) k N (fun m rs => ip (m + j) (folds rs U) (folds rs S)) fun _ => []
noncomputable def qtree (kt kp : ℕ → ℕ) (F : ℕ → K) : ℕ → List K → QT K Cell (List K)
  | 0, x => .ret x
  | k + 1, x => (rT (s.ch 1) 2 2 (· + 1) (kt k) x.length (eqv x (fun f : ℕ → K => f 0 * f 1) fun b y => pt F k (x.length + 1) (y + 2 ^ x.length * b)) fun _ => []).bind fun r =>
      .send (pdw (kp k) 2 (fun b => mle r fun y => pt F k (x.length + 1) (y + 2 ^ x.length * b)) ++ []) <| chal (s.ch 0) fun y => qtree kt kp F k (r ++ [y])
namespace Sys
variable (Y : Sys K) (ni : ℕ) (fi : ℕ → ℕ × ℕ × ℕ) (nJ : ℕ) (W : T2 K)
noncomputable def qfront (k l : ℕ) (x : List K) : QT K Cell (Mid K) :=
  (rT (s.ch 1) 2 2 (· + 1) k (ni + 13) (eqv x (fun f : ℕ → K => f 0 * f 1 + f 2) fun j => fT ni fi (Y.form nJ W l j (Y.low nJ W l))) fun _ => []).bind fun a =>
  .send (pdw (k + 2 * (ni + 13)) 3 (fun j => mle a (fT ni fi (Y.form nJ W l j (Y.low nJ W l)))) ++ []) <| chal (s.ch 2) fun al => let p := a.drop ni
  .ret ⟨0, a.take ni, tp (Y.w l) al p, fun x => tp (Y.t l) al p x + al ^ 3 * if Y.out x then eqT p x else 0, 0⟩
noncomputable def qslot (k l : ℕ) (a : Mid K) : QT K Cell (Claim K) := (qI s k (Y.ns l) 11 a.U (pf fi a.r (Y.wv nJ W l))).bind fun b =>
  .ret ⟨0, folds b a.U, push (range (2 ^ Y.ns l) ×ˢ range (2 ^ ni)) (fun x => eqT b x.1 * eqT a.r x.2) fun x => Y.pl l (fi x.2).1 (fi x.2).2.1 (fi x.2).2.2 x.1⟩
noncomputable def qlayers (kl : ℕ → ℕ) : ℕ → List K → QT K Cell (ℕ → Claim K)
  | 0, x => (Y.qfront s ni fi nJ W (kl 0) 0 x).bind fun a => (Y.qslot s ni fi nJ W (kl 0 + 2 * ni + 29) 0 a).bind fun c => .ret fun _ => c
  | l + 1, x => let k := kl (l + 1) + 2 * ni + 29
      (Y.qfront s ni fi nJ W (kl (l + 1)) (l + 1) x).bind fun a => .send (pdw k 1 (fun _ => ip (13 + 0) a.UW (pf fi a.r (Y.low nJ W (l + 1)))) ++ []) <|
      (qI s (k + 1) 13 0 a.UW (pf fi a.r (Y.low nJ W (l + 1)))).bind fun q => .send (pdw (k + 27) 1 (fun _ => mle q (pf fi a.r (Y.low nJ W (l + 1)))) ++ []) <|
      (Y.qslot s ni fi nJ W (k + 28) (l + 1) a).bind fun c => (qlayers kl l (a.r ++ q)).bind fun o => .ret fun j => if j = l + 1 then c else o j
end Sys
namespace Slot
variable (P : Slot K) (x : T3 K) (nJ : ℕ) (W : T2 K) (T0 : List K → Prop)
noncomputable def qtail (k : ℕ) (om : ℕ → K) (rp : List K) (κ : ℕ → K) : QT K Cell ((Cl2 K × List K) × List K × List K) := let g := P.val (P.fenv x nJ W rp)
  (rT (s.ch 2) 3 3 ([0, 2, 3].getD · 0) k P.n (fun m rs => ∑ y ∈ range (2 ^ m), (folds rs om y * (folds rs (g 0) y * folds rs (g 1) y + folds rs (g 2) y) + folds rs κ y * folds rs (g 3) y)) fun _ => []).bind fun r =>
  check (T0 r) <| .send (clw 2 (fun i => mle r (g i)) ++ pdw (k + 3 * P.n - 2 + 2) 2 fun i => mle r (g (2 + i))) <| chal (s.chv 1 2) fun t =>
  (rT (s.ch 1) 2 2 (2 * ·) (k + 3 * P.n + 2) P.no (fun n rs => ∑ u ∈ range (2 ^ 11), ip (n + 0) (folds rs fun b => ∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * mle r fun p => P.F k p b u)
    (folds rs fun b => P.fenv x nJ W rp b u)) fun _ => []).bind fun c =>
  .ret ((⟨0, fun u => mle c fun b => ∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * mle r fun p => P.F k p b u,
    push (range (2 ^ P.no) ×ˢ range (2 ^ P.ln)) (fun y => eqT c y.1 * eqT rp y.2) fun y => P.pl y.2 y.1, fun u => mle c fun b => mle rp fun j => x j b u⟩, c), r, rp)
noncomputable def qpost (w0 w1 o0 o1 κ : ℕ → K) (b : K) : QT K Cell ((Cl2 K × List K) × List K × List K) :=
  (rT (s.ch 2) 3 3 ([0, 2, 3].getD · 0) 4 P.ln (fun k rs => ∑ j ∈ range (2 ^ k), (folds rs w0 j * (P.Rg o0 (fun k p => folds rs (fun j => P.val (P.env x nJ W j) k p) j) +
    ip P.n κ fun p => folds rs (fun j => P.val (P.env x nJ W j) 3 p) j) + b * (folds rs w1 j * P.Rg o1 fun k p => folds rs (fun j => P.val (P.env x nJ W j) k p) j))) fun _ => []).bind fun r =>
  P.qtail s x nJ W T0 (4 + 3 * P.ln) (fun p => mle r w0 * o0 p + b * mle r w1 * o1 p) r fun p => mle r w0 * κ p
end Slot
/-- the 32 clear words for symbol weights X -/
def sW (nJ : ℕ) (X : ℕ → K) (B : ℕ → ℕ → K) (c : ℕ) : K := ip (6 + nJ) X (B · c)
noncomputable def qbatch (t : Split K) (k np nJ : ℕ) (P : ℕ → Pair K) (B : ℕ → ℕ → K) : QT K Cell ((ℕ → K) × (ℕ → K)) := let S := fun k => Sf nJ (fun J u => B (t.ug u + 64 * J) (t.uc u)) (P k).w
  chal (s.ch 3) fun mu => (rT (s.ch 1) 2 2 (2 * ·) k 11 (fun n rs => ∑ k ∈ range np, mu ^ (P k).c * ip (n + 0) (folds rs (P k).U) (folds rs fun u => S k u + (P k).pb u)) fun _ => []).bind fun r =>
  .send (pdw (k + 22) np (fun i => mle r (S i)) ++ []) <| chal (s.ch 3) fun nu => let X := fun i => (∑ k ∈ range np, nu ^ k * (P k).w (i / 64)) * eqT (t.xg r) (i % 64)
  .send (clw 32 (sW nJ X B)) <| chal (s.chv 0 32) fun sg => .ret (fun i => ∑ j, sg j * X i ^ 2 ^ (j : ℕ), X)
variable {s} {enc : List K → Msg} {dK : Msg → ℕ → K} (hd : ∀ m, dK (enc m) = (m.getD · 0)) {n : ℕ} {sw : ℕ → ℕ} {sp : ℕ → ℕ → ℕ} {d : ℕ → K} {nJ : ℕ} {W : T2 K}
include hd
theorem qI_fq {k N j U S} {v : AV K n} (e : v.1 d = ip (N + j) U S) : Fq enc (ap (pa n sw d)) (fun a b => b.1 = a ∧ 0 + a.length = N ∧ b.2.1 d = ip (0 + j) (folds a U) (folds a S))
    (qI s k N j U S) (mq dK s sw k N v) := mq_fq hd (fun m rs => ip (m + j) (folds rs U) (folds rs S)) (ip_T j U S) k N e
theorem qtree_fr {kt kp} (F : ℕ → K) : ∀ k x (v : AV K n), (∀ j < k, err n sw sp d (kp j + 0) (kp j + 1) = 0) → v.1 d = mle x (pt F k x.length) →
    FR enc sw d (fun b a => a.1 = b ∧ b.length = x.length + k ∧ a.2.1 d = mle b F) (qtree s kt kp F k x) (mptree dK s sw sp kt kp k x v)
  | 0, _, _, _, e => .ret ⟨rfl, rfl, e⟩
  | k + 1, x, v, h, e => by
    refine Fq.bind (eq_fq hd (fun f hf => (hf _).mul (hf _)) _ _ rfl (by rw [e, mle_eq]; simp [eqv, ip, pt])) ?_
    rintro _ ⟨r, w⟩ ⟨rfl, l, z⟩
    replace l : r.length = x.length := by simpa using l
    refine TaggedProvers.sendP hd fun m c => FR.resid (by rw [add_v, mul_v, h k k.lt_succ_self, c 0 (by omega), c 1 (by omega), z, eqv_end _ _ l, add_zero, CharTwo.add_self_eq_zero]) (.chal fun y => ?_)
    have u : ∀ b, folds r (pt F k (x.length + 1)) b = mle r fun y => pt F k (x.length + 1) (y + 2 ^ x.length * b) := fun b => by rw [folds_eq, mle_eq, l]; rfl
    have := qtree_fr (kt := kt) F k (r ++ [y]) (M sw (kp k) (dK m) 0 + y • (M sw (kp k) (dK m) 0 + M sw (kp k) (dK m) 1)) (fun j l => h j (by omega)) (by
      simp only [add_v, smul_v, M_v, c 0 (by omega), c 1 (by omega), mle.eq_1 (r ++ [y]), folds_snoc, List.length_append, l, List.length_singleton, fold, u, CharTwo.sub_eq_add]; ring)
    simpa only [List.length_append, l, List.length_singleton, add_assoc, add_comm 1 k] using this
namespace Sys
variable {Y : Sys K} {ni fi}
theorem qfront_fr {k l x} {v : AV K n} (lc : x.length = ni + 13) (h : err n sw sp d (k + 2 * (ni + 13) + 0) (k + 2 * (ni + 13) + 1) = 0) (e : v.1 d = mle x (fT ni fi (Y.low nJ W (l + 1))))
    (z : ∀ y < 2 ^ (ni + 13), fT ni fi (Y.outs (Y.low nJ W l)) y = 0) : FR enc sw d (fun b a => a.1 = b ∧ b.r.length = ni ∧
      a.2.1 d = ip (Y.ns l + 11) b.U (pf fi b.r (Y.wv nJ W l)) + ip 13 b.UW (pf fi b.r (Y.low nJ W l))) (Y.qfront s ni fi nJ W k l x) (Y.mfront dK s sw sp ni fi k l x v) := by
  refine (eq_fq hd (fun f hf => ((hf _).mul (hf _)).add ((hf _).le (by norm_num))) _ _ lc (by rw [e, mle_eq, lc]; rfl)).bind ?_
  rintro _ ⟨a, w⟩ ⟨rfl, l', y⟩
  replace l' : a.length = ni + 13 := by simpa using l'
  refine TaggedProvers.sendP hd fun m c => FR.resid (by
    rw [add_v, add_v, mul_v, M_v, h, c 0 (by omega), c 1 (by omega), c 2 (by omega), y, eqv_end _ _ (l'.trans lc.symm), add_zero, CharTwo.add_self_eq_zero]) (.chal fun al => FR.ret ⟨rfl, by simp [l'], ?_⟩)
  have t : ∀ T, mle a (fT ni fi T) = ∑ x ∈ range (2 ^ 13), eqT (a.drop ni) x * pf fi (a.take ni) T x := fun T => by
    have := fT_mle (fi := fi) (ni := ni) (a := a.take ni) (a.drop ni) (by simp [l']) T
    rwa [List.take_append_drop, mle_eq (a.drop ni), show (a.drop ni).length = 13 by simp [l']] at this
  have o : ∀ r T x, pf fi r (Y.outs T) x = (if Y.out x then 1 else 0) * pf fi r T x := fun r T x => by simp only [pf, outs, ← mle_cmul, ite_mul, one_mul, zero_mul]
  have f : ∀ r k T x, pf fi r (Y.form nJ W l k T) x = ip (Y.ns l + 11) (Y.w l k x) (pf fi r (Y.wv nJ W l)) + ip 13 (Y.t l k x) (pf fi r T) + ip 7 (Y.c l k x) (pf fi r (Y.ct l)) :=
    fun r k T x => by simp only [pf, form, ip, mle, mle_add, folds_sum]
  have u : ∀ (A B S : ℕ → K), ip 13 (fun x => A x + al ^ 3 * if Y.out x then B x else 0) S = ip 13 A S + al ^ 3 * ∑ x ∈ range (2 ^ 13), B x * ((if Y.out x then 1 else 0) * S x) := fun A B S => by
    simp only [ip, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by split_ifs <;> ring
  have z0 : mle a (fT ni fi (Y.outs (Y.low nJ W l))) = 0 := by rw [mle_eq, ip, l']; exact sum_eq_zero fun y m => by rw [z y (mem_range.mp m), mul_zero]
  simp only [t, o] at z0
  simp only [add_v, smul_v, M_v, c_v, c 0 (by omega), c 1 (by omega), c 2 (by omega)]
  simp only [u, z0, ip_tp, t, f, mul_add, sum_add_distrib, mul_left_comm _ al, ← mul_sum]
  generalize range (2 ^ 13) = R, pf fi (a.take ni) (Y.ct l) = Z at *
  linear_combination (∑ x ∈ R, eqT (a.drop ni) x * ip 7 (Y.c l 2 x) Z + al * ∑ x ∈ R, eqT (a.drop ni) x * ip 7 (Y.c l 0 x) Z + al ^ 2 * ∑ x ∈ R, eqT (a.drop ni) x * ip 7 (Y.c l 1 x) Z) * two0 (K := K)
theorem qslot_fr {k l} {a : Mid K} {v : AV K n} (r : a.r.length = ni) (e : v.1 d = ip (Y.ns l + 11) a.U (pf fi a.r (Y.wv nJ W l))) :
    FR enc sw d (fun b c => c.1 = b ∧ c.2.1 d = ip 11 b.U (Sf nJ W b.w)) (Y.qslot s ni fi nJ W k l a) (Y.mslot dK s sw ni fi k l a v) := by
  refine Fq.bind (qI_fq hd e) ?_
  rintro _ ⟨b, w⟩ ⟨rfl, x, y⟩
  refine FR.ret ⟨rfl, y.trans ?_⟩
  rw [zero_add] at x; congr 1; funext u
  simp only [Sf_push, sum_product, folds_eq b, x, pf, mle_eq, ip, r, mul_sum, wv]
  refine sum_congr rfl fun t ht => sum_congr rfl fun d _ => ?_
  have := mem_range.mp ht
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]; ring
theorem qlayers_fr {kl} (h : ∀ l, err n sw sp d (kl l + 2 * (ni + 13) + 0) (kl l + 2 * (ni + 13) + 1) = 0) : ∀ l x (v : AV K n), x.length = ni + 13 → v.1 d = mle x (fT ni fi (Y.low nJ W (l + 1))) →
    (∀ j ≤ l, ∀ y < 2 ^ (ni + 13), fT ni fi (Y.outs (Y.low nJ W j)) y = 0) →
    FR enc sw d (fun b c => ∀ j, (c j).1 = b j ∧ (c j).2.1 d = ip 11 (b j).U (Sf nJ W (b j).w)) (Y.qlayers s ni fi nJ W kl l x) (Y.mlayers dK s sw sp ni fi kl l x v)
  | 0, x, v, lc, e, z => (qfront_fr hd lc (h 0) e (z 0 le_rfl)).bind (by
      rintro _ ⟨a, w⟩ ⟨rfl, r, y⟩; exact (qslot_fr hd r (by simpa [low, ip, pf, mle_eq] using y)).bind fun _ _ u => .ret fun _ => u)
  | l + 1, x, v, lc, e, z => (by
      rw [qlayers, mlayers]
      refine FR.bind (qfront_fr hd lc (h _) e (z _ le_rfl)) ?_
      rintro _ ⟨a, w⟩ ⟨rfl, r, y⟩
      refine TaggedProvers.sendP hd fun m c => ?_
      refine Fq.bind (qI_fq hd (c 0 one_pos)) ?_
      rintro _ ⟨q, w'⟩ ⟨rfl, lq, u⟩
      refine TaggedProvers.sendP hd fun b c' => FR.resid (by rw [add_v, smul_v, M_v, c' 0 one_pos, u]; simp [ip, mle, CharTwo.add_self_eq_zero]) ((qslot_fr hd r (by
        rw [add_v, M_v, c 0 one_pos, y, add_assoc, CharTwo.add_self_eq_zero, add_zero])).bind fun _ _ g => (qlayers_fr h l _ _ (by simp at lq r ⊢; omega) (by rw [M_v, c' 0 one_pos, fT_mle _ r])
          fun j m => z j (by omega)).bind fun _ _ g' => .ret fun j => by split_ifs; exacts [g, g' j]))
end Sys
namespace Slot
variable {P : Slot K} {x T0}
theorem qtail_fr {k om rp κ} {v : AV K n} (hl : rp.length = P.ln) (h : v.1 d = P.Rg om (P.val (P.fenv x nJ W rp)) + ip P.n κ (P.val (P.fenv x nJ W rp) 3)) :
    FR enc sw d (fun b a => a.1 = b.1 ∧ a.2.1 d = ip 11 b.1.1.U fun u => Sf nJ W b.1.1.w u + b.1.1.pb u) (P.qtail s x nJ W T0 k om rp κ) (P.mtailG dK s sw x k om rp κ v) := by
  unfold qtail mtailG
  generalize hρ : P.fenv x nJ W rp = ρ at h
  refine (cub_fq hd _ (fun m rs => ⟨?_, ?_⟩) _ _ (by simpa only [folds_nil, sum_add_distrib, Rg, ip] using h)).bind ?_
  · simp only [folds_snoc]
    exact Deg.sum _ fun y _ => ((fold_deg _ y).mul (((fold_deg _ y).mul (fold_deg _ y)).add ((fold_deg _ y).le (by norm_num)))).add (((fold_deg _ y).mul (fold_deg _ y)).le (by norm_num))
  · simp only [folds_snoc, fold_zero, fold_one]; rw [sum_pow, sum_add_distrib]
  rintro _ ⟨r, w⟩ ⟨rfl, -, y⟩
  dsimp only at y
  refine .test fun _ => .send ?_
  generalize hm : enc _ = m
  have c : ∀ i < 4, (if i < 2 then AV.c (dK m i) else M sw (k + 3 * P.n - 2) (dK m) i : AV K n).1 d = mle r (P.val ρ i) := fun i l => by
    interval_cases i <;> simp [← hm, hd, pm, pdw, clw, ap, pa, List.range_succ, add_assoc, CharTwo.add_self_eq_zero]
  refine FR.resid (by
    have c0 : dK m 0 = _ := c 0 (by omega); have c1 : dK m 1 = _ := c 1 (by omega)
    simp only [add_v, smul_v, c_v, c 2 (by omega), c 3 (by omega), c0, c1, y]; simp [mle, CharTwo.add_self_eq_zero]) (.chal fun t => Fq.bind (mq_fq hd _
      (fun m rs => ⟨Deg.sum _ fun u _ => (ip_T 0 _ _ m rs).1, by simp only [(ip_T 0 _ _ m rs).2, sum_add_distrib]⟩) _ _ ?_) ?_)
  · have : ∀ k, mle r (P.val ρ k) = ∑ y ∈ range (2 ^ 11) ×ˢ range (2 ^ P.no), ρ y.2 y.1 * mle r fun p => P.F k p y.2 y.1 := fun k => by simp only [mle, ← folds_sum, ← val_eq]
    rw [sum_v, sum_congr rfl fun i l => by rw [smul_v, c i (mem_range.mp l)], eq_comm]
    simp only [this, sum_product, folds_nil, ip, mul_sum, sum_mul, add_zero]
    rw [sum_comm (s := range (2 ^ 2))]; refine sum_congr rfl fun u _ => ?_
    rw [sum_comm (s := range (2 ^ 2))]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rintro _ ⟨e, w'⟩ ⟨rfl, z, y'⟩
  refine FR.ret ⟨rfl, y'.trans (Eq.symm ?_)⟩
  rw [zero_add] at z
  simp only [ip, add_zero, pow_zero, sum_range_one]
  refine sum_congr rfl fun u _ => congrArg _ ?_
  simp only [← hρ, fenv, env, Sf_push, sum_product, mle_eq, folds_eq, ip, z, hl, mul_sum, ← sum_add_distrib, mul_zero, add_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem qpost_fr {w0 w1 o0 o1 κ b} {v : AV K n} (h : v.1 d = ∑ j ∈ range (2 ^ P.ln), (w0 j * (P.Rg o0 (P.val (P.env x nJ W j)) + ip P.n κ (P.val (P.env x nJ W j) 3)) + b * (w1 j * P.Rg o1 (P.val (P.env x nJ W j))))) :
    FR enc sw d (fun b a => a.1 = b.1 ∧ a.2.1 d = ip 11 b.1.1.U fun u => Sf nJ W b.1.1.w u + b.1.1.pb u) (P.qpost s x nJ W T0 w0 w1 o0 o1 κ b) (P.mpost dK s sw x w0 w1 o0 o1 κ b v) := by
  have dg : ∀ (o : ℕ → K) (F : ℕ → ℕ → ℕ → K) j, Deg 2 fun r => P.Rg o fun k p => fold r (F k p) j := fun o F j => Deg.sum _ fun _ _ => Deg.cmul _ (((fold_deg _ _).mul (fold_deg _ _)).add ((fold_deg _ _).le (by norm_num)))
  refine (cub_fq hd _ (fun m rs => ⟨?_, ?_⟩) _ _ h).bind ?_
  · simp only [folds_snoc]
    exact Deg.sum _ fun y _ => ((fold_deg _ y).mul ((dg _ _ _).add (Deg.sum _ fun _ _ => Deg.cmul _ ((fold_deg _ _).le (by norm_num))))).add (Deg.cmul _ ((fold_deg _ y).mul (dg _ _ _)))
  · simp only [folds_snoc, fold_zero, fold_one]; rw [sum_pow, sum_add_distrib]
  rintro _ ⟨r, w⟩ ⟨rfl, l, y⟩
  refine qtail_fr hd (by simpa using l) (y.trans (Eq.symm ?_))
  simp only [pow_zero, sum_range_one, Rg, ← val_mle, mle, ip, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
end Slot
theorem qbatch_fr {t : Split K} {TF k np} {CL : ℕ → AV K n} {P : ℕ → Pair K} (hP : ∀ i, (P i).c = i) {B : ℕ → ℕ → K} (hB : ∀ i c, Bit (B i c)) {f : ℕ → K} (hf : ∀ i, f i = ∑ c ∈ range 32, TF c * B i c)
    (h : ∀ c < np, (CL c).1 d = ip 11 (P c).U fun u => Sf nJ (fun J u => B (t.ug u + 64 * J) (t.uc u)) (P c).w u + (P c).pb u) :
    FR enc sw d (fun b a => a.1 = b.1 ∧ a.2 = ip (6 + nJ) b.1 f) (qbatch s t k np nJ P B) (mbatch dK s sw t TF k np CL P) := by
  refine .chal fun mu => Fq.bind (mq_fq hd _ (fun m rs => ⟨Deg.sum _ fun u _ => (ip_T 0 _ _ m rs).1.cmul _, by simp only [(ip_T 0 _ _ m rs).2, mul_add, sum_add_distrib]⟩) _ _
    (by rw [sum_v]; exact sum_congr rfl fun c l => by rw [smul_v, h c (mem_range.mp l), hP]; rfl)) ?_
  rintro _ ⟨r, w⟩ ⟨rfl, l, y⟩
  refine TaggedProvers.sendP hd fun a c => FR.resid ?_ (.chal fun nu => .send ?_)
  · rw [add_v, sum_v, y, sum_congr rfl (s₁ := range np) (f := fun i => Subtype.val (_ : AV K n) d) fun i l => by rw [smul_v, smul_v, add_v, M_v, c_v, c i (mem_range.mp l)]]
    simp [ip, mle_add, mle, CharTwo.add_self_eq_zero]
  generalize hX : (fun i => (∑ k ∈ range np, nu ^ k * (P k).w (i / 64)) * eqT (t.xg r) (i % 64)) = X
  generalize hm : enc (List.map _ _) = m
  have e : ∀ c ∈ range 32, dK m c = sW nJ X B c := fun c l => by simp [← hm, hd, clw, ap, List.getD, mem_range.mp l]
  refine FR.resid ?_ (.chal fun sg => FR.ret ⟨by simp only [← hX], ?_⟩)
  · rw [add_v, sum_v, c_v, CharTwo.add_eq_zero, sum_congr rfl fun i l => by rw [smul_v, M_v, c i (mem_range.mp l)], sum_congr (s₁ := range 32) rfl fun c l => by rw [e c l]]
    have := t.eq r (by simpa using l) fun g c => ∑ J ∈ range (2 ^ nJ), (∑ k ∈ range np, nu ^ k * (P k).w J) * B (g + 64 * J) c
    refine Eq.trans ?_ (this.trans (sum_congr rfl fun c _ => congrArg _ ?_))
    · simp only [mle, ← folds_sum]; congr; funext u
      simp only [Sf, mul_sum, sum_mul, mul_assoc]; rw [sum_comm]
    · rw [sW, ip, pow_add, sum_split, sum_comm]
      refine sum_congr rfl fun g l => ?_
      have := mem_range.mp l
      rw [mul_sum]; refine sum_congr rfl fun J _ => ?_
      rw [← hX]; beta_reduce; rw [show (g + 2 ^ 6 * J) / 64 = J by omega, show (g + 2 ^ 6 * J) % 64 = g by omega]; ring
  · simp only [ip, sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun c l => by rw [e c l]]
    simp only [mul_assoc, ← mul_sum]; congr 1
    simp only [sW, ip, fr_sum, mul_pow, (hB _ _).pow, hf, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end TowerProofs
