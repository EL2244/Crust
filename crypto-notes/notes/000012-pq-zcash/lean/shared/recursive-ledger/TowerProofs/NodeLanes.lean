import TowerProofs.GlueRows
import TowerProofs.JaggedGateArgument
/-! The lanes of the node: programs in slot form, leaf lane (accumulator over E, then the rows), bridge, plain lane.
The verifier here evaluates every table exactly; in a circuit these values are the deferred claims that the parent's klane proves. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K E Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] [Field E] [Fintype E] [CharP E 2] (dK : Msg → ℕ → K) (dE : Msg → ℕ → E)
abbrev T2 (K : Type) := ℕ → ℕ → K
/-- Clients j < 2^ln, slots p < 2^n, blocks c < 2^no, all in round order. F k p, k = 0..3, are the forms a, b, c, d of slot p;
the used slots with one value of rw make a row. -/
structure Slot (K : Type) where
  (ln n no : ℕ)
  F : ℕ → ℕ → T2 K
  rw : ℕ → ℕ
  us : ℕ → Bool
  pl : ℕ → ℕ → Option ℕ
structure Cl2 (K : Type) where
  v : K
  (U w pb : ℕ → K)
def Cl2.False (nJ : ℕ) (W : T2 K) (c : Cl2 K) : Prop := c.v ≠ ip 11 c.U fun u => Sf nJ W c.w u + c.pb u
theorem ip_push {ι : Type} (I : Finset ι) (co : ι → K) (pl : ι → ℕ) {n} (h : ∀ x ∈ I, pl x < 2 ^ n) (d : ℕ → K) :
    ip n (push I co fun x => some (pl x)) d = ∑ x ∈ I, co x * d (pl x) :=
  (Sf_push I co _ n (fun J _ => d J) 0).trans (sum_congr rfl fun x m => by simp [rd, h x m])
namespace Slot
variable (P : Slot K) (s : Src K Cell) (x : T3 K) (nJ : ℕ) (W : T2 K)
def ev (F ρ : T2 K) : K := ∑ y ∈ range (2 ^ 11) ×ˢ range (2 ^ P.no), F y.2 y.1 * ρ y.2 y.1
/-- what client j reads: committed bits and public words -/
def env (j : ℕ) : T2 K := fun c u => rd nJ W (P.pl j c) u + x j c u
def fenv (rp : List K) : T2 K := fun c u => mle rp fun j => P.env x nJ W j c u
def val (ρ : T2 K) (k p : ℕ) : K := P.ev (P.F k p) ρ
/-- the row of slot q -/
def err (g : ℕ → ℕ → K) (q : ℕ) : K := ∑ p ∈ range (2 ^ P.n), if P.us p ∧ P.rw p = P.rw q then g 0 p * g 1 p + g 2 p else 0
def om (ν : List K) (p : ℕ) : K := ∑ q ∈ range (2 ^ P.n), if P.us p ∧ P.rw p = P.rw q then eqT ν q else 0
def R (ν : List K) (g : ℕ → ℕ → K) : K := ∑ p ∈ range (2 ^ P.n), P.om ν p * (g 0 p * g 1 p + g 2 p)
theorem R_eq (ν g) : P.R ν g = ∑ q ∈ range (2 ^ P.n), eqT ν q * P.err g q := by
  simp only [R, om, err, sum_mul, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp
theorem R_deg (ν) (f : ℕ × ℕ → K → K) (h : ∀ m, Deg 1 (f m)) : Deg 2 fun x => P.R ν fun k p => f (k, p) x :=
  Deg.sum _ fun _ _ => Deg.cmul _ (((h _).mul (h _)).add ((h _).le (by norm_num)))
theorem val_mle (rp k p) : mle rp (fun j => P.val (P.env x nJ W j) k p) = P.val (P.fenv x nJ W rp) k p := by
  simp only [val, ev, fenv, mle, folds_sum]
theorem val_eq (ρ k p) : P.val ρ k p = ∑ y ∈ range (2 ^ 11) ×ˢ range (2 ^ P.no), ρ y.2 y.1 * P.F k p y.2 y.1 := by simp only [val, ev, mul_comm]
attribute [irreducible] val
noncomputable def tail (ν rp : List K) (κ : ℕ → K) (v : K) : IP Msg Cell (Cl2 K) :=
  (rounds (s.ch 2) 48 (fun _ v m r => cub v (dK m) r) P.n [] v).bind fun r => send 64 fun m =>
  check (r.2 = mle r.1 (P.om ν) * (dK m 0 * dK m 1 + dK m 2) + mle r.1 κ * dK m 3) <| chal (s.chv 1 2) fun t =>
  (qrounds dK (s.ch 1) P.no (∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * dK m k)).bind fun c =>
  .ret ⟨c.2, fun u => mle c.1 fun b => ∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * mle r.1 fun p => P.F k p b u,
    push (range (2 ^ P.no) ×ˢ range (2 ^ P.ln)) (fun y => eqT c.1 y.1 * eqT rp y.2) fun y => P.pl y.2 y.1,
    fun u => mle c.1 fun b => mle rp fun j => x j b u⟩
/-- a lane with no claims -/
noncomputable def plain (cg : Cell → Option ((Fin P.n → K) × (Fin P.ln → K))) : IP Msg Cell (Cl2 K) :=
  chal cg fun c => (rounds (s.ch 1) 32 (fun rs v m r => v + (List.ofFn c.2).getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1)) P.ln [] 0).bind fun r =>
    P.tail dK s x (List.ofFn c.1) r.1 0 r.2
/-- ACC over E, then the rows; coordinate k of export i is the d-form of slot xs i k -/
noncomputable def leaf (se : ESrc E Cell) (B : Bridge K E) (A : Acc E) (xs : ℕ → ℕ → ℕ) (cg : Cell → Option ((Fin P.n → K) × (Fin P.ln → K))) :
    IP Msg Cell (Cl2 K × List E × E) :=
  (A.run dE se P.ln fun _ => 1).bind fun o => chal (s.ch 1) fun lam => chal cg fun c =>
  (rounds (s.ch 1) 64 (fun rs v m r => (v.1 + (List.ofFn c.2).getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1), quad v.2 (dK m 2) (dK m 3) r))
    P.ln [] (0, B.psi lam o.FB)).bind fun r => send 48 fun y =>
  check (r.2.2 = ∑ k ∈ range 3, mle r.1 (fun j => B.psi lam (eqT o.rp j * B.Y ^ k)) * dK y k) <| chal (s.chv 0 3) fun t =>
  (P.tail dK s x (List.ofFn c.1) r.1 (push (range A.nx ×ˢ range 3) (fun z => ∑ j : Fin 3, t j * B.co j (o.CO z.1 * B.Y ^ z.2)) fun z => some (xs z.1 z.2))
    (r.2.1 + ∑ j, t j * dK y j)).bind fun g => .ret (g, o.a, o.T)
variable [Fintype Cell] {ε : ℝ} {s} (hs : s.OK ε)
include hs
theorem tail_safe {ν rp κ v} (hl : rp.length = P.ln) (h : v ≠ P.R ν (P.val (P.fenv x nJ W rp)) + ip P.n κ (P.val (P.fenv x nJ W rp) 3)) :
    Safe ε (Cl2.False nJ W) (P.tail dK s x ν rp κ v) := by
  generalize hρ : P.fenv x nJ W rp = ρ at h
  refine (safe_rounds (hs.d 2 (a := (3 : ℕ))) (fun k rs v => v ≠ ∑ y ∈ range (2 ^ k), (folds rs (P.om ν) y *
    (folds rs (P.val ρ 0) y * folds rs (P.val ρ 1) y + folds rs (P.val ρ 2) y) + folds rs κ y * folds rs (P.val ρ 3) y)) (fun k rs v m i => ?_) P.n [] _
    (by simpa only [folds_nil, sum_add_distrib, R, ip] using h)).bind fun r w m => safe_check fun c1 => ?_
  · simp only [folds_snoc, not_not]
    refine Deg.pr ((Deg.const _).add (Deg.id.mul ((Deg.const _).add (Deg.id.mul (Deg.lin _ _)))))
      (Deg.sum _ fun y _ => ((fold_deg _ y).mul (((fold_deg _ y).mul (fold_deg _ y)).add ((fold_deg _ y).le (by norm_num)))).add
        (((fold_deg _ y).mul (fold_deg _ y)).le (by norm_num))) fun e => i ?_
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp only [fold_zero, fold_one, cub] at e0 e1
    rw [sum_pow, sum_add_distrib, ← e0, ← e1]
    linear_combination -(dK m 0 + dK m 1 + dK m 2) * two0 (K := K)
  refine safe_chal (hs.v 1 (by norm_num) (by norm_num)) _ (eq_nz (n := 2) (f := fun k => dK m k - mle r.1 (P.val ρ k)) ?_) fun t n => ?_
  · by_contra n; push Not at n
    simp only [sub_eq_zero] at n
    exact w.1 (by rw [c1, n 0 (by norm_num), n 1 (by norm_num), n 2 (by norm_num), n 3 (by norm_num)]; simp [mle])
  refine (qrounds_safe dK (hs.d 1) (fun n rs => ∑ u ∈ range (2 ^ 11), ip n (folds rs fun b => ∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * mle r.1 fun p => P.F k p b u)
    (folds rs fun b => ρ b u)) (fun n rs => Deg.sum _ fun u _ => by simpa using ip_deg _ _ _)
    (fun n rs => by simp only [folds_snoc, ip_succ n, sum_add_distrib]) fun e => n ?_).bind fun c z e => z.1 (e.trans ?_)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine e.trans ?_
    have : ∀ k, mle r.1 (P.val ρ k) = ∑ y ∈ range (2 ^ 11) ×ˢ range (2 ^ P.no), ρ y.2 y.1 * mle r.1 fun p => P.F k p y.2 y.1 := fun k => by
      simp only [mle, ← folds_sum, ← val_eq]
    simp only [this, sum_product, folds_nil, ip, mul_sum, sum_mul]
    rw [sum_comm (s := range (2 ^ 2))]; refine sum_congr rfl fun u _ => ?_
    rw [sum_comm (s := range (2 ^ 2))]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [ip, pow_zero, sum_range_one]
    refine sum_congr rfl fun u _ => congrArg _ ?_
    simp only [← hρ, fenv, env, Sf_push, sum_product, mle_eq, folds_eq, ip, z.2, hl, mul_sum, ← sum_add_distrib, mul_zero, add_zero]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
omit hs in
theorem row_pr (h : ∃ j < 2 ^ P.ln, ∃ q < 2 ^ P.n, P.err (P.val (P.env x nJ W j)) q ≠ 0) : (pr fun c : (Fin P.n → K) × (Fin P.ln → K) =>
    0 = eqv (List.ofFn c.2) (fun g : ℕ × ℕ → K => P.R (List.ofFn c.1) fun k p => g (k, p)) (fun m j => P.val (P.env x nJ W j) m.1 m.2) P.ln []) ≤ (P.n + P.ln) / Fintype.card K := by
  obtain ⟨j0, hj, h⟩ := h
  rw [add_div]
  refine (pr_prod2 (by positivity) fun ν n => ?_).trans (add_le_add (eq_nz h) le_rfl)
  exact (pr_mono fun _ e => by simpa only [eqv, List.length_nil, List.drop_zero, folds_nil] using e.symm).trans (eq_nz (f := fun j => P.R (List.ofFn ν) (P.val (P.env x nJ W j))) ⟨j0, hj, by rwa [R_eq]⟩)
omit hs in
theorem row_step {c ν : List K} {t n rs v} (a b : K) (i : n + 1 + rs.length = c.length ∧ v ≠ eqv c (fun g : ℕ × ℕ → K => P.R ν fun k p => g (k, p)) t (n + 1) rs) :
    (pr fun r => ¬ (n + (rs ++ [r]).length = c.length ∧ v + c.getD rs.length 0 * (a + b) + r * (a + r * b) ≠
      eqv c (fun g : ℕ × ℕ → K => P.R ν fun k p => g (k, p)) t n (rs ++ [r]))) ≤ (2 : ℕ) / Fintype.card K := by
  refine le_trans (pr_mono fun z e => ?_) (eq_step (d := 2) (h := fun r => v + c.getD rs.length 0 * (a + b) + r * (a + r * b))
    (P.R_deg ν) (by omega) ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))) ?_ i.2)
  · by_contra n; exact e ⟨by simp; omega, n⟩
  · linear_combination (c.getD rs.length 0 * (a + b)) * two0 (K := K)
theorem plain_safe {cg} (hg : Draw ε ((P.n + P.ln) / Fintype.card K) cg) (h : ∃ j < 2 ^ P.ln, ∃ q < 2 ^ P.n, P.err (P.val (P.env x nJ W j)) q ≠ 0) :
    Safe ε (Cl2.False nJ W) (P.plain dK s x cg) := by
  refine safe_chal hg _ (P.row_pr x nJ W h) fun c n => (safe_rounds (hs.d 1) (fun n rs v => n + rs.length = (List.ofFn c.2).length ∧ v ≠
    eqv (List.ofFn c.2) (fun g : ℕ × ℕ → K => P.R (List.ofFn c.1) fun k p => g (k, p)) (fun m j => P.val (P.env x nJ W j) m.1 m.2) n rs)
    (fun n rs v m i => P.row_step _ _ i) P.ln [] _ ⟨by simp, n⟩).bind fun r w => P.tail_safe dK x nJ W hs (by simpa using w.2) ?_
  have := w.1.2; rw [eqv_end _ _ (by simpa using w.1.1)] at this
  simpa [val_mle, ip] using this
variable {se : ESrc E Cell} {B : Bridge K E} {A : Acc E} {xs : ℕ → ℕ → ℕ} (hx : ∀ i < A.nx, ∀ k < 3, xs i k < 2 ^ P.n)
include hx
theorem leaf_end {o : AccOut E} {ν rp v} {y : ℕ → K} (hl : rp.length = P.ln) (h : v ≠ P.R ν (P.val (P.fenv x nJ W rp)) ∨ ∃ k < 3, y k ≠
    ∑ z ∈ range A.nx ×ˢ range 3, B.co k (o.CO z.1 * B.Y ^ z.2) * P.val (P.fenv x nJ W rp) 3 (xs z.1 z.2)) :
    Safe ε (fun g => g.1.False nJ W) (chal (s.chv 0 3) fun t => (P.tail dK s x ν rp (push (range A.nx ×ˢ range 3)
      (fun z => ∑ j : Fin 3, t j * B.co j (o.CO z.1 * B.Y ^ z.2)) fun z => some (xs z.1 z.2)) (v + ∑ j, t j * y j)).bind fun g => .ret (g, o.a, o.T)) := by
  refine safe_chal (hs.v 0 (by norm_num) (by norm_num)) _ (aff_pr 3 _ _ (h.imp sub_ne_zero.mpr fun ⟨k, a, b⟩ => ⟨k, a, sub_ne_zero.mpr b⟩)) fun t n =>
    (P.tail_safe dK x nJ W hs hl fun e => n ?_).bind fun _ a => a
  rw [ip_push _ _ _ fun z m => hx _ (mem_range.mp (mem_product.mp m).1) _ (mem_range.mp (mem_product.mp m).2)] at e
  simp only [sum_mul, mul_assoc] at e
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm]; linear_combination e
theorem leaf_row {cg} (hg : Draw ε ((P.n + P.ln) / Fintype.card K) cg) (h : ∃ j < 2 ^ P.ln, ∃ q < 2 ^ P.n, P.err (P.val (P.env x nJ W j)) q ≠ 0) :
    Safe ε (fun g => g.1.False nJ W) (P.leaf dK dE s x se B A xs cg) := by
  refine (safe_true hs.1 _ fun _ => trivial).bind fun o _ => safe_chal0 hs.1 fun lam => safe_chal hg _ (P.row_pr x nJ W h) fun c n =>
    (safe_rounds (hs.d 1 (a := (2 : ℕ))) (fun n rs v => n + rs.length = (List.ofFn c.2).length ∧ v.1 ≠
    eqv (List.ofFn c.2) (fun g : ℕ × ℕ → K => P.R (List.ofFn c.1) fun k p => g (k, p)) (fun m j => P.val (P.env x nJ W j) m.1 m.2) n rs) (fun n rs v m i => ?_) P.ln [] _ ⟨by simp, n⟩).bind
    fun r w y => safe_check fun _ => P.leaf_end dK x nJ W hs hx (by simpa using w.2) (.inl ?_)
  · dsimp only; exact P.row_step _ _ i
  have := w.1.2; rw [eqv_end _ _ (by simpa using w.1.1)] at this
  simpa [val_mle] using this
theorem leaf_acc {cg} (hA : A.OK) (h1 : Draw ε (64 / Fintype.card E) se.c1) (hl : P.ln ≤ 32) (hv : Draw ε (64 / Fintype.card E) (se.cv P.ln))
    {X : ℕ → ℕ → E} {u : ℕ → ℕ → ℕ → E} {M : ℕ → E} (hX : ∀ j < 2 ^ P.ln, ∀ i < A.nx, ∀ k < 3, B.co k (X j i) = P.val (P.env x nJ W j) 3 (xs i k))
    (hT : ∀ j < 2 ^ P.ln, A.Tens 1 (X j) (u j)) (h : ∃ j < 2 ^ P.ln, ∃ p < A.np, X j (A.vi p) ≠ ip A.nr M (u j p)) :
    Safe ε (fun g => g.2.2 = mle g.2.1 M → g.1.False nJ W) (P.leaf dK dE s x se B A xs cg) := by
  refine (Acc.run_safe dE hs.1 hA h1 hl hv hT h).bind fun o w => ?_
  by_cases eT : o.T = mle o.a M
  swap
  · exact safe_chal0 hs.1 fun _ => safe_chal0 hs.1 fun _ => (safe_true hs.1 _ fun _ => trivial).bind fun _ _ _ =>
      safe_check fun _ => safe_chal0 hs.1 fun _ => (safe_true hs.1 _ fun _ => trivial).bind fun _ _ z => absurd z eT
  obtain ⟨w1, w2⟩ := w eT
  have : ∃ j < 3, B.co j o.FB ≠ B.co j (mle o.rp fun c => ∑ i ∈ range A.nx, o.CO i * X c i) := by
    by_contra n; push Not at n
    exact w2 (sub_eq_zero.mp (B.inj _ fun j hj => by rw [map_sub, n j hj, sub_self]))
  refine safe_chal (hs.d 1) _ (pow_ne this (m := 2) (by norm_num)) fun lam n => safe_chal0 hs.1 fun c => ?_
  refine (safe_rounds (hs.d 1 (a := 2)) (fun n rs v => v.2 ≠ ∑ k ∈ range 3, ip n (folds rs fun j => B.psi lam (eqT o.rp j * B.Y ^ k))
    (folds rs fun j => ∑ z ∈ range A.nx ×ˢ range 3, B.co k (o.CO z.1 * B.Y ^ z.2) * P.val (P.env x nJ W j) 3 (xs z.1 z.2))) (fun n rs v m i => ?_) P.ln [] _
    fun e => n (Eq.trans e ?_)).bind fun r z y => safe_check fun c1 => (P.leaf_end dK x nJ W hs hx (by simpa using z.2) (.inr ?_)).mono fun _ a _ => a
  · simp only [folds_snoc, not_not]
    exact quad_pr (Deg.sum _ fun k _ => ip_deg _ _ _) (by simpa only [ip_succ n, sum_add_distrib] using i) _ _
  · simp only [folds_nil, ip, mle_eq, w1, map_sum _ _ (range (2 ^ P.ln)), Bridge.psi, mul_sum (range (2 ^ P.ln)), sum_mul]
    rw [sum_comm, sum_comm (s := range 3) (t := range (2 ^ P.ln))]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [B.mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc, map_sum, sum_product]; congr 2
    refine sum_congr rfl fun a ha => ?_
    rw [B.mul (o.CO a) (X j a)]
    exact sum_congr rfl fun b hb => by rw [hX j (mem_range.mp hj) a (mem_range.mp ha) b (mem_range.mp hb)]
  · simp only [← val_mle, mle, ← folds_sum]
    exact ex_ne (a := dK y) (F := fun k t => mle r.1 (fun j => B.psi lam (eqT o.rp j * B.Y ^ k)) * t) (by rw [← c1]; simpa only [ip, mle, pow_zero, sum_range_one] using z.1)
end Slot
/-- the bridge: values of E-matrices at E-points become values of K-tables TE at one K-point; pe l y j = place of coordinate j of entry y -/
noncomputable def bridge (s : Src K Cell) (B : Bridge K E) (cb : Cell → Option (K × K)) (nl nb : ℕ) (TE : T2 K) (pe : ℕ → ℕ → ℕ → ℕ) (d : ℕ → List E × E) : IP Msg Cell Unit :=
  chal cb fun c => (qrounds dK (s.ch 1) nb (∑ l ∈ range nl, c.2 ^ l * B.psi c.1 (d l).2)).bind fun r =>
  check (r.2 = ∑ l ∈ range nl, c.2 ^ l * (mle r.1 (push (range (2 ^ (d l).1.length) ×ˢ range 3) (fun z => B.psi c.1 (eqT (d l).1 z.1 * B.Y ^ z.2))
    fun z => some (pe l z.1 z.2)) * mle r.1 (TE l))) (.ret ())
theorem bridge_safe [Fintype Cell] {ε} {s : Src K Cell} (hs : s.OK ε) (B : Bridge K E) {cb} (hc : Draw ε (4 / Fintype.card K) cb) {nl nb TE pe} (hn : nl ≤ 3)
    {d : ℕ → List E × E} {M : ℕ → ℕ → E} (hp : ∀ l < nl, ∀ y < 2 ^ (d l).1.length, ∀ j < 3, pe l y j < 2 ^ nb ∧ TE l (pe l y j) = B.co j (M l y)) :
    Safe ε (fun _ => ∀ l < nl, (d l).2 = mle (d l).1 (M l)) (bridge dK s B cb nl nb TE pe d) := by
  by_cases e : ∀ l < nl, (d l).2 = mle (d l).1 (M l)
  · exact safe_true hs.1 _ fun _ => e
  push Not at e
  obtain ⟨l, hl, e⟩ := e
  have : ∃ j < 3, B.co j (d l).2 ≠ B.co j (mle (d l).1 (M l)) := by
    by_contra n; push Not at n
    exact e (sub_eq_zero.mp (B.inj _ fun j hj => by rw [map_sub, n j hj, sub_self]))
  refine safe_chal hc (fun c => ∑ l ∈ range nl, c.2 ^ l * B.psi c.1 (d l).2 = ∑ l ∈ range nl, c.2 ^ l * B.psi c.1 (mle (d l).1 (M l))) ?_ fun c n => ?_
  · refine (pr_prod2 (δ := 2 / Fintype.card K) (by positivity) fun lam n => ?_).trans ((add_le_add (pow_ne this (m := 2) (by norm_num)) le_rfl).trans (le_of_eq (by ring)))
    exact pow_ne (a := fun l => B.psi lam (d l).2) (b := fun l => B.psi lam (mle (d l).1 (M l))) ⟨l, hl, n⟩ (by exact_mod_cast hn)
  refine (qrounds_safe dK (hs.d 1) (fun n rs => ∑ l ∈ range nl, c.2 ^ l * ip n (folds rs (push (range (2 ^ (d l).1.length) ×ˢ range 3)
    (fun z => B.psi c.1 (eqT (d l).1 z.1 * B.Y ^ z.2)) fun z => some (pe l z.1 z.2))) (folds rs (TE l)))
    (fun n rs => Deg.sum _ fun k _ => Deg.cmul _ (by simpa using ip_deg _ _ _))
    (fun n rs => by simp only [folds_snoc, ip_succ n, mul_add, sum_add_distrib]) fun e => n (e.trans ?_)).bind fun r y => safe_check fun c1 =>
    absurd (by simpa only [ip, mle, pow_zero, sum_range_one] using c1) y.1
  refine sum_congr rfl fun l hl => congrArg _ ?_
  have hp := hp l (mem_range.mp hl)
  rw [folds_nil, folds_nil, ip_push _ _ _ fun z m => (hp _ (mem_range.mp (mem_product.mp m).1) _ (mem_range.mp (mem_product.mp m).2)).1]
  simp only [sum_product, mle_eq, ip, Bridge.psi, map_sum _ _ (range (2 ^ _)), mul_sum (range (2 ^ _)), sum_mul]
  rw [sum_comm (s := range 3) (t := range (2 ^ _))]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [B.mul, mul_sum]
  exact sum_congr rfl fun k hk => by rw [(hp y (mem_range.mp hy) k (mem_range.mp hk)).2, mul_assoc]
#print axioms Slot.leaf_row
#print axioms Slot.leaf_acc
#print axioms Slot.plain_safe
#print axioms bridge_safe
end TowerProofs
