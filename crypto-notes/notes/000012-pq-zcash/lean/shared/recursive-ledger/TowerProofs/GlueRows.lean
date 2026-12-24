import TowerProofs.AccumulatedMatrixClaims
import TowerProofs.LayeredGateArgument
/-! Glue rows of depth one over the clients, with the bridge from Acc. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K E Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] [Field E] [Fintype E] [CharP E 2] (dK : Msg → ℕ → K) (dE : Msg → ℕ → E)
/-- a linear form on a client: parts 0, 1 = committed bits (block c, bit u) of call tiles and hint quarters, part 2 = public values -/
def ev (F ρ : T3 K) : K := ∑ x ∈ range 3 ×ˢ range (2 ^ 11) ×ˢ range (2 ^ 11), F x.1 x.2.1 x.2.2 * ρ x.1 x.2.1 x.2.2
def part (a : ℕ) (F ρ : T3 K) : K := ∑ u ∈ range (2 ^ 11), ip 11 (fun c => F a c u) fun c => ρ a c u
theorem ev_part (F ρ : T3 K) : ev F ρ = part 0 F ρ + part 1 F ρ + part 2 F ρ := by
  rw [ev, sum_product, sum_range_succ, sum_range_succ, sum_range_one]; simp only [sum_product_right, part, ip]
theorem ev_sum {ι : Type} (s : Finset ι) (c : ι → K) (F : ι → T3 K) (ρ) : ev (fun a b u => ∑ k ∈ s, c k * F k a b u) ρ = ∑ k ∈ s, c k * ev (F k) ρ := by
  simp only [ev, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
theorem ev_add (F G : T3 K) (ρ) : ev (fun a b u => F a b u + G a b u) ρ = ev F ρ + ev G ρ := by simp only [ev, add_mul, sum_add_distrib]
theorem ev_mul (c : K) (F : T3 K) (ρ) : ev (fun a b u => c * F a b u) ρ = c * ev F ρ := by simp only [ev, mul_sum, mul_assoc]
theorem ev_mle (rs) (F : T3 K) (ρ : ℕ → T3 K) : mle rs (fun j => ev F (ρ j)) = ev F fun a c u => mle rs fun j => ρ j a c u := folds_sum _ _ _ _ _
/-- E as three coordinates in K -/
structure Bridge (K E : Type) [Field K] [Field E] where
  Y : E
  co : ℕ → E →+ K
  inj : ∀ a, (∀ j < 3, co j a = 0) → a = 0
  mul : ∀ a b j, co j (a * b) = ∑ k ∈ range 3, co j (a * Y ^ k) * co k b
def Bridge.psi (B : Bridge K E) (lam : K) (a : E) : K := ∑ j ∈ range 3, lam ^ j * B.co j a
/-- One lane. Clients j < 2^ln, rows r < 2^nu and left factors e < 2^14 are in round order. -/
structure Lane (K E : Type) where
  (ln nu : ℕ)
  A : Acc E
  (lin la : ℕ → T3 K)
  (lb ex : ℕ → ℕ → T3 K)
  pl : ℕ → ℕ → ℕ → Option ℕ
/-- the statement of a lane: live bits and public values -/
structure Stm (K : Type) where
  lv : ℕ → Bool
  pub : T3 K
structure GlOut (K E : Type) where
  v : K
  (U w : ℕ → ℕ → K)
  a : List E
  T : E
namespace Lane
variable (L : Lane K E) (s : Src K Cell) (se : ESrc E Cell) (B : Bridge K E) (x : Stm K) (nJ : ℕ) (W : ℕ → ℕ → K)
/-- what client j reads; a dead client reads 0 -/
def env (j : ℕ) : T3 K := fun a c u => if x.lv j then (if a < 2 then rd nJ W (L.pl a j c) u else x.pub j c u) else 0
def row (r : ℕ) (ρ : T3 K) : K := ev (L.lin r) ρ + ∑ e ∈ range (2 ^ 14), ev (L.la e) ρ * ev (L.lb e r) ρ
def cmb (ν : List K) (F : ℕ → T3 K) : T3 K := fun a c u => ∑ r ∈ range (2 ^ L.nu), eqT ν r * F r a c u
def G (CO : ℕ → E) (j : ℕ) : T3 K := fun a c u => ∑ i ∈ range L.A.nx, 1 * ∑ k ∈ range 3, B.co j (CO i * B.Y ^ k) * L.ex i k a c u
def Fm (ν xs : List K) (y : K) (th : Fin 4 → K) (CO : ℕ → E) : T3 K := fun a c u =>
  xs.prod * L.cmb ν L.lin a c u + y * hb xs (fun e => L.cmb ν (L.lb e) a c u) 0 +
    ∑ j, th j * if (j : ℕ) = 0 then ha xs (fun e => L.la e a c u) 0 else L.G B CO (j - 1) a c u
noncomputable def fin (o : AccOut E) (ν rp xs : List K) (v : K) (y : ℕ → K) : IP Msg Cell (GlOut K E) :=
  chal (s.chv 0 4) fun th => let F := L.Fm B ν xs (y 0) th o.CO
  (qrounds dK (s.ch 1) 11 (v + ∑ j, th j * y j + part 2 F fun _ c u => mle rp fun j => if x.lv j then x.pub j c u else 0)).bind fun r =>
  .ret ⟨r.2, fun a u => mle r.1 fun c => F a c u, fun a => push (range (2 ^ 11) ×ˢ range (2 ^ L.ln)) (fun p => eqT r.1 p.1 * eqT rp p.2)
    fun p => if x.lv p.2 then L.pl a p.2 p.1 else none, o.a, o.T⟩
noncomputable def glue (cg : Cell → Option ((Fin L.nu → K) × (Fin L.ln → K))) : IP Msg Cell (GlOut K E) :=
  (L.A.run dE se L.ln fun j => if x.lv j then 1 else 0).bind fun o => chal (s.ch 1) fun lam => chal cg fun c =>
  (rounds (s.ch 1) 64 (fun rs v m r => (v.1 + (List.ofFn c.2).getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1), quad v.2 (dK m 2) (dK m 3) r))
    L.ln [] (0, B.psi lam o.FB)).bind fun r =>
  (rounds (s.ch 1) 32 (fun _ v m r => dK m 0 + r * (v + r * dK m 1)) 14 [] r.2.1).bind fun h => send 64 fun y =>
  check (r.2.2 = ∑ k ∈ range 3, mle r.1 (fun j => B.psi lam (eqT o.rp j * B.Y ^ k)) * dK y (k + 1)) <|
  L.fin dK s B x o (List.ofFn c.1) r.1 h.1 h.2 (dK y)
def _root_.TowerProofs.GlOut.False (o : GlOut K E) : Prop := o.v ≠ ip 11 (o.U 0) (Sf nJ W (o.w 0)) + ip 11 (o.U 1) (Sf nJ W (o.w 1))
variable [Fintype Cell] {ε : ℝ} {s se} (hs : s.OK ε)
include hs
theorem fin_safe {o ν rp xs v y} (hl : rp.length = L.ln) (ρ : T3 K) (hρ : ρ = fun a c u => mle rp fun j => L.env x nJ W j a c u)
    (h : v ≠ ha xs (fun e => ev (L.la e) ρ) 0 * hb xs (fun e => ev (L.cmb ν (L.lb e)) ρ) 0 + xs.prod * ev (L.cmb ν L.lin) ρ ∨
      ∃ k < 3, y (k + 1) ≠ ev (L.G B o.CO k) ρ) :
    Safe ε (fun g => g.False nJ W) (L.fin dK s B x o ν rp xs v y) := by
  have ea : ha xs (fun e => ev (L.la e) ρ) 0 = ev (fun a c u => ha xs (fun e => L.la e a c u) 0) ρ := h_sum (fun _ => 1) id _ _ _ _ _
  have eb : hb xs (fun e => ev (L.cmb ν (L.lb e)) ρ) 0 = ev (fun a c u => hb xs (fun e => L.cmb ν (L.lb e) a c u) 0) ρ := h_sum id (fun _ => 1) _ _ _ _ _
  rw [ea, eb] at h
  refine safe_chal (hs.v 0 (by norm_num) (by norm_num)) _ (aff_pr 4 (v - (xs.prod * ev (L.cmb ν L.lin) ρ + y 0 * ev (fun a c u => hb xs (fun e => L.cmb ν (L.lb e) a c u) 0) ρ))
    (fun j => y j - ev (fun a c u => if j = 0 then ha xs (fun e => L.la e a c u) 0 else L.G B o.CO (j - 1) a c u) ρ) ?_) fun th n => ?_
  · by_contra z; push Not at z
    rcases h with h | ⟨k, hk, h⟩
    · have := z.2 0 (by norm_num)
      simp only [if_true, sub_eq_zero] at this
      exact h (by rw [← this]; linear_combination z.1)
    · exact h (by simpa [sub_eq_zero] using z.2 (k + 1) (by omega))
  have eF : ev (L.Fm B ν xs (y 0) th o.CO) ρ = xs.prod * ev (L.cmb ν L.lin) ρ + y 0 * ev (fun a c u => hb xs (fun e => L.cmb ν (L.lb e) a c u) 0) ρ +
      ∑ j : Fin 4, th j * ev (fun a c u => if (j : ℕ) = 0 then ha xs (fun e => L.la e a c u) 0 else L.G B o.CO (j - 1) a c u) ρ := by
    rw [← ev_mul, ← ev_mul, ← ev_sum, ← ev_add, ← ev_add]; rfl
  show Safe ε _ (IP.bind _ _)
  generalize L.Fm B ν xs (y 0) th o.CO = F at *
  refine (qrounds_safe dK (hs.d 1) (fun n rs => ∑ u ∈ range (2 ^ 11), (ip n (folds rs fun c => F 0 c u) (folds rs fun c => ρ 0 c u) + ip n (folds rs fun c => F 1 c u) (folds rs fun c => ρ 1 c u)))
    (fun n rs => Deg.sum _ fun u _ => by simpa using (ip_deg _ _ _).add (ip_deg _ _ _))
    (fun n rs => by simp only [folds_snoc, ip_succ n, sum_add_distrib]; ring) fun e => n ?_).bind fun r z e => z.1 (e.trans ?_)
  · have : (part 2 F fun _ c u => mle rp fun j => if x.lv j then x.pub j c u else 0) = part 2 F ρ := by subst hρ; rfl
    rw [this, sum_add_distrib] at e; rw [ev_part] at eF
    simp only [mul_sub, sum_sub_distrib]
    simp only [part, folds_nil] at e eF
    linear_combination e + eF - (∑ u ∈ range (2 ^ 11), ip 11 (fun c => F 2 c u) fun c => ρ 2 c u) * two0 (K := K)
  · have : ∀ a < 2, ∀ u, Sf nJ W (push (range (2 ^ 11) ×ˢ range (2 ^ L.ln)) (fun p => eqT r.1 p.1 * eqT rp p.2) fun p => if x.lv p.2 then L.pl a p.2 p.1 else none) u
        = mle r.1 fun c => ρ a c u := fun a ha u => by
      simp only [hρ, Sf_push, sum_product, mle_eq, ip, z.2, hl, mul_sum, env, ha, if_true]
      exact sum_congr rfl fun c _ => sum_congr rfl fun j _ => by split_ifs <;> simp [rd, mul_assoc]
    simp only [ip, this 0 (by norm_num), this 1 (by norm_num), pow_zero, sum_range_one, sum_add_distrib, mle]
omit hs in
theorem ev_G {CO j} {X : ℕ → E} {ρ} (h : ∀ i < L.A.nx, ∀ k < 3, B.co k (X i) = ev (L.ex i k) ρ) : ev (L.G B CO j) ρ = B.co j (∑ i ∈ range L.A.nx, CO i * X i) := by
  unfold G; rw [ev_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [ev_sum, one_mul, B.mul]
  exact sum_congr rfl fun k hk => by rw [h i (mem_range.mp hi) k (mem_range.mp hk)]
/-- glue rows, first reason: a false row -/
theorem glue_row {cg} (hg : Draw ε ((L.nu + L.ln) / Fintype.card K) cg) (h : ∃ j < 2 ^ L.ln, ∃ r < 2 ^ L.nu, L.row r (L.env x nJ W j) ≠ 0) :
    Safe ε (fun g => g.False nJ W) (L.glue dK dE s se B x cg) := by
  obtain ⟨j0, hj, h⟩ := h
  refine (safe_true hs.1 _ fun _ => trivial).bind fun o _ => safe_chal0 hs.1 fun lam => safe_chal hg
    (fun c => ∑ j ∈ range (2 ^ L.ln), eqT (List.ofFn c.2) j * ∑ r ∈ range (2 ^ L.nu), eqT (List.ofFn c.1) r * L.row r (L.env x nJ W j) = 0) ?_ fun c n => ?_
  · rw [add_div]
    refine (pr_prod2 (by positivity) fun ν n => ?_).trans (add_le_add (eq_nz' h) le_rfl)
    exact eq_nz' (f := fun j => ∑ r ∈ range (2 ^ L.nu), eqT (List.ofFn ν) r * L.row r (L.env x nJ W j)) ⟨j0, hj, n⟩
  set ν := List.ofFn c.1
  refine (safe_rounds (hs.d 1 (a := (2 : ℕ))) (fun n rs v => n + rs.length = L.ln ∧ v.1 ≠ eqv (List.ofFn c.2)
    (fun g : T3 K → K => g (L.cmb ν L.lin) + ∑ e ∈ range (2 ^ 14), g (L.la e) * g (L.cmb ν (L.lb e))) (fun F j => ev F (L.env x nJ W j)) n rs)
    (fun n rs v m i => ?_) L.ln [] _ ⟨rfl, fun e => n (Eq.symm (Eq.trans e ?_))⟩).bind fun r w => ?_
  · refine le_trans (pr_mono fun z e => ?_) (eq_step (d := 2) (h := fun r => v.1 + (List.ofFn c.2).getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1))
      (fun f hf => ((hf _).le (by norm_num)).add (Deg.sum _ fun e _ => (hf _).mul (hf _))) (by simp; omega) ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))) ?_ i.2)
    · by_contra n; exact e ⟨by simp; omega, n⟩
    · linear_combination ((List.ofFn c.2).getD rs.length 0 * (dK m 0 + dK m 1)) * two0 (K := K)
  · refine sum_congr rfl fun j _ => congrArg _ ?_
    unfold cmb
    simp only [folds_nil, ev_sum, row, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm (s := range (2 ^ 14))]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have w2 : r.1.length = L.ln := by simpa using w.2
  have w1 := w.1.2
  rw [eqv_end _ _ (by simpa using w2)] at w1
  simp only [ev_mle] at w1
  generalize hρ : (fun a c u => mle r.1 fun j => L.env x nJ W j a c u) = ρ at w1
  refine (safe_rounds (hs.d 1 (a := 2)) (fun n xs v => v ≠ ip n (ha xs fun e => ev (L.la e) ρ) (hb xs fun e => ev (L.cmb ν (L.lb e)) ρ) + xs.prod * ev (L.cmb ν L.lin) ρ)
    (fun n xs v m i => ?_) 14 [] _ fun e => w1 (by simpa only [List.prod_nil, one_mul, add_comm, ip, ha, hb, List.foldl_nil] using e)).bind fun h z y => safe_check fun _ =>
    fin_safe dK L B x nJ W hs w2 ρ hρ.symm (.inl (by simpa [ip] using z.1))
  simp only [ha, hb, List.foldl_append, List.foldl_cons, List.foldl_nil, List.prod_append, List.prod_singleton] at i ⊢
  generalize List.foldl (fun f x => hf 1 x f) _ xs = a at *
  generalize List.foldl (fun f x => hf x 1 f) _ xs = b at *
  refine le_trans (pr_mono fun z e => ?_) (pow_ne (n := 3) (a := fun i => [dK m 0, v, dK m 1].getD i 0) (b := fun i => [∑ i ∈ range (2 ^ n), a (2 * i) * b (2 * i + 1),
    ip (n + 1) a b + xs.prod * ev (L.cmb ν L.lin) ρ, ∑ i ∈ range (2 ^ n), a (2 * i + 1) * b (2 * i)].getD i 0) (m := 2) ⟨1, by norm_num, i⟩ (by norm_num))
  have : ip n (hf 1 z a) (hf z 1 b) = ∑ i ∈ range (2 ^ n), a (2 * i) * b (2 * i + 1) + z * ip (n + 1) a b + z ^ 2 * ∑ i ∈ range (2 ^ n), a (2 * i + 1) * b (2 * i) := by
    simp only [ip, sum_pow, hf, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [not_not, this] at e
  simp only [sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero]
  linear_combination e
/-- glue rows, second reason: a false matrix value, the deferred value being true -/
theorem glue_acc {cg} (hA : L.A.OK) (h1 : Draw ε (64 / Fintype.card E) se.c1) (hl : L.ln ≤ 32) (hv : Draw ε (64 / Fintype.card E) (se.cv L.ln))
    {X : ℕ → ℕ → E} {u : ℕ → ℕ → ℕ → E} {M : ℕ → E} (hX : ∀ j < 2 ^ L.ln, ∀ i < L.A.nx, ∀ k < 3, B.co k (X j i) = ev (L.ex i k) (L.env x nJ W j))
    (hT : ∀ j < 2 ^ L.ln, L.A.Tens (if x.lv j then 1 else 0) (X j) (u j)) (h : ∃ j < 2 ^ L.ln, ∃ p < L.A.np, X j (L.A.vi p) ≠ ip L.A.nr M (u j p)) :
    Safe ε (fun g => g.T = mle g.a M → g.False nJ W) (L.glue dK dE s se B x cg) := by
  refine (Acc.run_safe dE hs.1 hA h1 hl hv hT h).bind fun o w => ?_
  by_cases eT : o.T = mle o.a M
  swap
  · exact safe_chal0 hs.1 fun _ => safe_chal0 hs.1 fun _ => (safe_true hs.1 _ fun _ => trivial).bind fun _ _ => (safe_true hs.1 _ fun _ => trivial).bind fun _ _ _ =>
      safe_check fun _ => safe_chal0 hs.1 fun _ => (safe_true hs.1 _ fun _ => trivial).bind fun _ _ z => absurd z eT
  obtain ⟨w1, w2⟩ := w eT
  have : ∃ j < 3, B.co j o.FB ≠ B.co j (mle o.rp fun c => ∑ i ∈ range L.A.nx, o.CO i * X c i) := by
    by_contra n; push Not at n
    exact w2 (sub_eq_zero.mp (B.inj _ fun j hj => by rw [map_sub, n j hj, sub_self]))
  refine safe_chal (hs.d 1) _ (pow_ne this (m := 2) (by norm_num)) fun lam n => safe_chal0 hs.1 fun c => ?_
  refine (safe_rounds (hs.d 1 (a := 2)) (fun n rs v => v.2 ≠ ∑ k ∈ range 3, ip n (folds rs fun j => B.psi lam (eqT o.rp j * B.Y ^ k))
    (folds rs fun j => ev (L.G B o.CO k) (L.env x nJ W j))) (fun n rs v m i => ?_) L.ln [] _ fun e => n (Eq.trans e ?_)).bind fun r z =>
    (safe_true hs.1 _ fun _ => trivial).bind fun h _ y => safe_check fun c1 => (fin_safe dK L B x nJ W hs (by simpa using z.2) _ rfl (.inr ?_)).mono fun _ a _ => a
  · simp only [folds_snoc, not_not]
    exact quad_pr (Deg.sum _ fun k _ => ip_deg _ _ _) (by simpa only [ip_succ n, sum_add_distrib] using i) _ _
  · simp only [folds_nil, ip, mle_eq, w1, map_sum _ _ (range (2 ^ L.ln)), Bridge.psi, mul_sum (range (2 ^ L.ln)), sum_mul]
    rw [sum_comm, sum_comm (s := range 3) (t := range (2 ^ L.ln))]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [B.mul, mul_sum]
    exact sum_congr rfl fun k _ => by rw [ev_G L B (hX j (mem_range.mp hj)), mul_assoc]
  · simp only [← ev_mle]
    exact ex_ne (a := fun k => dK y (k + 1)) (F := fun k t => mle r.1 (fun j => B.psi lam (eqT o.rp j * B.Y ^ k)) * t) (by rw [← c1]; simpa [ip, mle] using z.1)
end Lane
#print axioms Lane.glue_row
#print axioms Lane.glue_acc
end TowerProofs
